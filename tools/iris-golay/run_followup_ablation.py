"""Part 1 (within-relation binder_dag shuffle) & Part 2 (node-aligned vs BPE 4096-ID ablation).

Operates strictly read-only on original inputs; writes all new artifacts to
tools/iris-golay/ (and scratch_node_aligned/).
"""

from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import statistics
import time

import golay_struct_lib as lib

OUT_DIR = Path(__file__).resolve().parent
SCRATCH_DIR = OUT_DIR / "scratch_node_aligned"
SCRATCH_DIR.mkdir(parents=True, exist_ok=True)

SEEDS = [1214, 1215, 1216, 1217, 1218]
REL_NAMES = [
    "app_dag",
    "app_expanded",
    "binder_dag",
    "binder_expanded",
    "type_proof_root",
    "decl_prereq",
    "adjacency",
]


# ---------------------------------------------------------------------------
# Helpers for paired differences & summaries
# ---------------------------------------------------------------------------

def paired_diff_summary(scores_a, scores_b):
    """Compute paired per-seed differences (a - b) across matched seeds."""
    if not scores_a or not scores_b or scores_a[0] is None or scores_b[0] is None:
        return None
    out = {}
    for mode in ("weighted", "unique"):
        cnt = scores_a[0][mode]["count"]
        d_mean = [a[mode]["mean"] - b[mode]["mean"] for a, b in zip(scores_a, scores_b)]
        d_oct = [a[mode]["octad"] - b[mode]["octad"] for a, b in zip(scores_a, scores_b)]
        out[mode] = {
            "count": cnt,
            "delta_mean_a_minus_b": {
                "avg": statistics.mean(d_mean),
                "std": statistics.stdev(d_mean) if len(d_mean) > 1 else 0.0,
                "min": min(d_mean),
                "max": max(d_mean),
                "per_seed": d_mean,
                "a_better_count": sum(1 for x in d_mean if x < 0),  # lower mean is better
            },
            "delta_octad_a_minus_b": {
                "avg": statistics.mean(d_oct),
                "std": statistics.stdev(d_oct) if len(d_oct) > 1 else 0.0,
                "min": min(d_oct),
                "max": max(d_oct),
                "per_seed": d_oct,
                "a_better_count": sum(1 for x in d_oct if x > 0),  # higher octad is better
            },
        }
    return out


def summarize_scores(seed_scores):
    if not seed_scores or seed_scores[0] is None:
        return None
    out = {}
    for mode in ("weighted", "unique"):
        cnt = seed_scores[0][mode]["count"]
        means = [r[mode]["mean"] for r in seed_scores]
        octs = [r[mode]["octad"] for r in seed_scores]
        out[mode] = {
            "count": cnt,
            "mean": {
                "avg": statistics.mean(means),
                "std": statistics.stdev(means) if len(means) > 1 else 0.0,
                "min": min(means),
                "max": max(means),
                "per_seed": means,
            },
            "octad": {
                "avg": statistics.mean(octs),
                "std": statistics.stdev(octs) if len(octs) > 1 else 0.0,
                "min": min(octs),
                "max": max(octs),
                "per_seed": octs,
            },
        }
    return out


# ---------------------------------------------------------------------------
# Node-aligned chunking & scratch 4096-ID byte-level BPE (trained on Wilson only)
# ---------------------------------------------------------------------------

def partition_ldag_into_node_chunks(mod_data):
    """Partition raw_bytes into exact non-overlapping chunks where every ExprVectorV2 node is isolated."""
    raw = mod_data["raw_bytes"]
    boundaries = {0, len(raw)}
    for r in mod_data["records"]:
        rs, re = r["byte_span"]
        ms, me = r["meta_span"]
        boundaries.update([rs, re, ms, me])
        for slot in ("type_dag", "value_dag"):
            if r[slot] is None:
                continue
            nodes, _ = r[slot]
            for nd in nodes:
                ns, ne = nd["node_span"]
                boundaries.add(ns)
                boundaries.add(ne)
    pts = sorted(boundaries)
    chunks = [raw[pts[i] : pts[i + 1]] for i in range(len(pts) - 1)]
    assert b"".join(chunks) == raw
    return chunks


def train_node_aligned_bpe(chunks, vocab_size=4096):
    """Train exact byte-level BPE (256 base bytes + merges up to vocab_size) strictly within chunks."""
    assert vocab_size >= 256
    chunk_counts = Counter(chunks)
    # Represent each unique chunk as a tuple of token IDs
    words = [list(c) for c in chunk_counts.keys()]
    freqs = list(chunk_counts.values())

    # Initial pair counts and inverted index: pair -> set of word indices
    pair_counts = Counter()
    pair_to_words = defaultdict(set)
    for wi, (w, f) in enumerate(zip(words, freqs)):
        for i in range(len(w) - 1):
            p = (w[i], w[i + 1])
            pair_counts[p] += f
            pair_to_words[p].add(wi)

    id_to_bytes = {i: bytes([i]) for i in range(256)}
    merges = []  # list of (a, b, new_id)

    for new_id in range(256, vocab_size):
        # Pick highest-frequency pair (deterministic tie-break by pair tuple)
        # Prune zero/negative entries lazily
        best_pair = None
        best_cnt = 0
        for p, cnt in pair_counts.items():
            if cnt > best_cnt or (cnt == best_cnt and cnt > 0 and (best_pair is None or p < best_pair)):
                best_cnt = cnt
                best_pair = p
        if best_pair is None or best_cnt < 2:
            # No more pairs with freq >= 2; fill remaining if any (shouldn't happen on 280KB)
            break
        a, b = best_pair
        merges.append((a, b, new_id))
        id_to_bytes[new_id] = id_to_bytes[a] + id_to_bytes[b]

        affected = list(pair_to_words.pop(best_pair, ()))
        pair_counts.pop(best_pair, None)

        for wi in affected:
            w = words[wi]
            f = freqs[wi]
            # Subtract old pairs for this word
            for i in range(len(w) - 1):
                p = (w[i], w[i + 1])
                if p != best_pair:
                    pair_counts[p] -= f
                    if pair_counts[p] <= 0:
                        pair_counts.pop(p, None)
                        pair_to_words.pop(p, None)
            # Merge left-to-right
            nw = []
            i = 0
            L = len(w)
            while i < L:
                if i + 1 < L and w[i] == a and w[i + 1] == b:
                    nw.append(new_id)
                    i += 2
                else:
                    nw.append(w[i])
                    i += 1
            words[wi] = nw
            # Add new pairs for this word
            for i in range(len(nw) - 1):
                p = (nw[i], nw[i + 1])
                pair_counts[p] += f
                pair_to_words[p].add(wi)

    return merges, id_to_bytes


def encode_chunks_with_bpe(chunks, merges):
    """Apply learned BPE merges strictly within each chunk (cached by unique chunk)."""
    rank = {(a, b): (idx, nid) for idx, (a, b, nid) in enumerate(merges)}
    cache = {}

    def encode_one(c):
        if c in cache:
            return cache[c]
        w = list(c)
        while len(w) >= 2:
            best_r = None
            best_pair = None
            best_nid = None
            for i in range(len(w) - 1):
                p = (w[i], w[i + 1])
                info = rank.get(p)
                if info is not None:
                    r, nid = info
                    if best_r is None or r < best_r:
                        best_r = r
                        best_pair = p
                        best_nid = nid
            if best_pair is None:
                break
            a, b = best_pair
            nw = []
            i = 0
            L = len(w)
            while i < L:
                if i + 1 < L and w[i] == a and w[i + 1] == b:
                    nw.append(best_nid)
                    i += 2
                else:
                    nw.append(w[i])
                    i += 1
            w = nw
        res = tuple(w)
        cache[c] = res
        return res

    tids = []
    for c in chunks:
        tids.extend(encode_one(c))
    return tids


def build_mod_data_from_tids(orig_mod, tids, id_to_bytes):
    """Build a mod_data dict using the exact same parsed DAG records + new node-aligned token stream."""
    raw_bytes = b"".join(id_to_bytes[t] for t in tids)
    assert raw_bytes == orig_mod["raw_bytes"], f"Lossless round-trip failed on {orig_mod['name']}!"
    tok_spans = []
    byte_to_tok = []
    cur = 0
    for tpos, tid in enumerate(tids):
        blen = len(id_to_bytes[tid])
        tok_spans.append((tpos, tid, cur, cur + blen))
        byte_to_tok.extend([tpos] * blen)
        cur += blen
    assert cur == len(raw_bytes)
    return {
        "name": orig_mod["name"],
        "tids": tids,
        "raw_tok_archive": lib.pack_ids(tids, 12),
        "raw_bytes": raw_bytes,
        "tok_spans": tok_spans,
        "byte_to_tok": byte_to_tok,
        "records": orig_mod["records"],
    }


def run_suite(mods, golay, label, save_primary_map_path=None):
    """Run full 5-seed frozen transfer evaluation including within-binder shuffle."""
    mod_rels = {}
    mod_dir = {}
    mod_diag = {}
    for m in lib.MODULES:
        rels, dlists, diag = lib.extract_relations(mods[m])
        mod_rels[m] = rels
        mod_dir[m] = dlists
        mod_diag[m] = diag

    w_rels = mod_rels["WilsonMechanism"]
    w_dir = mod_dir["WilsonMechanism"]

    # Fixed non-binder structural edges
    w_non_binder = Counter()
    for rname in ("app_dag", "type_proof_root", "decl_prereq"):
        w_non_binder.update(w_rels[rname])

    w_struct_dag = Counter(w_non_binder)
    w_struct_dag.update(w_rels["binder_dag"])

    w_struct_directed = (
        w_dir["app_dag"]
        + w_dir["binder_dag"]
        + w_dir["type_proof_root"]
        + w_dir["decl_prereq"]
    )
    w_struct_endpoints = {u for e in w_struct_dag for u in e}
    w_all_seen_pairs = set(w_struct_dag.keys()) | set(w_rels["adjacency"].keys())

    # Fit all families with 5 matched seeds
    maps = {
        "original": [list(range(lib.N_VOCAB))],
        "wilson_struct_dag": [],
        "wilson_within_binder_shuffled": [],
        "wilson_struct_shuffled": [],
        "wilson_app_dag": [],
        "wilson_adj": [],
    }
    within_binder_self_loops = []
    pooled_self_loops = []

    for seed in SEEDS:
        maps["wilson_struct_dag"].append(lib.fit_golay_map(w_struct_dag, golay["weights"], seed))
        maps["wilson_app_dag"].append(lib.fit_golay_map(w_rels["app_dag"], golay["weights"], seed))
        maps["wilson_adj"].append(lib.fit_golay_map(w_rels["adjacency"], golay["weights"], seed))

        # Within-relation binder_dag shuffle holding app_dag + type_proof_root + decl_prereq fixed
        shuf_binder, b_self = lib.shuffle_edges_preserving_marginals(w_dir["binder_dag"], seed + 20000)
        within_binder_self_loops.append(b_self)
        w_within = Counter(w_non_binder)
        w_within.update(shuf_binder)
        maps["wilson_within_binder_shuffled"].append(lib.fit_golay_map(w_within, golay["weights"], seed))

        # Pooled structural shuffle
        shuf_all, p_self = lib.shuffle_edges_preserving_marginals(w_struct_directed, seed + 10000)
        pooled_self_loops.append(p_self)
        maps["wilson_struct_shuffled"].append(lib.fit_golay_map(shuf_all, golay["weights"], seed))

    if save_primary_map_path is not None:
        save_primary_map_path.write_text(json.dumps(maps["wilson_struct_dag"][0]), encoding="utf-8")

    # Verify invertibility & 3-bit corruption recovery under primary map (seed 1214)
    primary_map = maps["wilson_struct_dag"][0]
    inv_primary = {a: i for i, a in enumerate(primary_map)}
    triples = list(golay["errors"](3))
    codec_ver = {}
    for m in lib.MODULES:
        tids = mods[m]["tids"]
        out = [
            inv_primary[golay["recover"](golay["encode"](primary_map[t]) ^ triples[i % len(triples)])]
            for i, t in enumerate(tids)
        ]
        exact_ids = out == tids
        repacked = lib.pack_ids(out, 12)
        exact_arch = repacked == mods[m]["raw_tok_archive"]
        w4_rej = golay["recover"](golay["encode"](primary_map[tids[0]]) ^ next(golay["errors"](4))) is None
        assert exact_ids and exact_arch and w4_rej
        codec_ver[m] = {
            "tokens": len(tids),
            "three_bit_flips": len(tids) * 3,
            "exact_ids": exact_ids,
            "exact_archive": exact_arch,
            "sample_weight4_rejected": w4_rej,
        }

    # Evaluate across all modules, relations, splits + paired differences
    evaluation = {}
    for m in lib.MODULES:
        evaluation[m] = {}
        for rname in REL_NAMES:
            edges = mod_rels[m][rname]
            splits = {
                "all": edges,
                "unseen_struct": {k: v for k, v in edges.items() if k not in w_struct_dag},
                "unseen_all_wilson": {k: v for k, v in edges.items() if k not in w_all_seen_pairs},
                "unseen_both_endpoints_seen": {
                    k: v
                    for k, v in edges.items()
                    if (k not in w_all_seen_pairs)
                    and (k[0] in w_struct_endpoints and k[1] in w_struct_endpoints)
                },
                "unseen_at_least_one_endpoint_unseen": {
                    k: v
                    for k, v in edges.items()
                    if (k not in w_all_seen_pairs)
                    and (k[0] not in w_struct_endpoints or k[1] not in w_struct_endpoints)
                },
            }
            evaluation[m][rname] = {}
            for sname, sub_edges in splits.items():
                if not sub_edges:
                    evaluation[m][rname][sname] = None
                    continue
                raw_scores = {
                    fname: [lib.score_edges(sub_edges, perm, golay) for perm in flist]
                    for fname, flist in maps.items()
                }
                evaluation[m][rname][sname] = {
                    "families": {fname: summarize_scores(sc) for fname, sc in raw_scores.items()},
                    "paired_true_minus_within_binder_shuf": paired_diff_summary(
                        raw_scores["wilson_struct_dag"], raw_scores["wilson_within_binder_shuffled"]
                    ),
                    "paired_true_minus_pooled_shuf": paired_diff_summary(
                        raw_scores["wilson_struct_dag"], raw_scores["wilson_struct_shuffled"]
                    ),
                }

    print(
        f"[{label}] struct_dag={len(w_struct_dag)}u/{sum(w_struct_dag.values())}w, "
        f"endpoints={len(w_struct_endpoints)}, within_binder_self_loops={within_binder_self_loops}, "
        f"pooled_self_loops={pooled_self_loops}"
    )
    return {
        "label": label,
        "training_summary": {
            "struct_dag_unique": len(w_struct_dag),
            "struct_dag_weighted": sum(w_struct_dag.values()),
            "struct_dag_endpoints": len(w_struct_endpoints),
            "within_binder_self_loops_per_seed": within_binder_self_loops,
            "pooled_self_loops_per_seed": pooled_self_loops,
        },
        "diagnostics": mod_diag,
        "codec_verification": codec_ver,
        "evaluation": evaluation,
    }


def main():
    t0 = time.time()
    golay = lib.build_golay()
    _, _, orig_id_to_bytes = lib.load_vocab()
    orig_mods = {m: lib.load_module(m, orig_id_to_bytes) for m in lib.MODULES}

    # --- PART 1: Installed BPE + within-relation binder_dag shuffle ---
    print("=== Running Part 1: Installed BPE + within-relation binder_dag shuffle ===")
    part1 = run_suite(orig_mods, golay, "installed_bpe")
    print(f"Part 1 done in {time.time() - t0:.1f}s")

    # --- PART 2: Scratch node-aligned 4096-ID BPE trained on WilsonMechanism only ---
    t1 = time.time()
    print("=== Running Part 2: Training scratch node-aligned 4096-ID BPE on WilsonMechanism ===")
    w_chunks = partition_ldag_into_node_chunks(orig_mods["WilsonMechanism"])
    merges, na_id_to_bytes = train_node_aligned_bpe(w_chunks, vocab_size=lib.N_VOCAB)
    assert len(na_id_to_bytes) == lib.N_VOCAB, f"Got {len(na_id_to_bytes)} tokens"
    print(f"Trained {len(merges)} node-aligned merges (vocab={len(na_id_to_bytes)}) in {time.time() - t1:.1f}s")

    # Save scratch tokenizer metadata
    (SCRATCH_DIR / "node_aligned_merges.json").write_text(
        json.dumps({"vocab_size": len(na_id_to_bytes), "merges": merges}), encoding="utf-8"
    )

    # Encode all 3 modules strictly within node boundaries & verify exact lossless round-trip
    na_mods = {}
    for m in lib.MODULES:
        chunks = partition_ldag_into_node_chunks(orig_mods[m])
        tids = encode_chunks_with_bpe(chunks, merges)
        na_mods[m] = build_mod_data_from_tids(orig_mods[m], tids, na_id_to_bytes)
        print(
            f"  {m}: orig_tokens={len(orig_mods[m]['tids'])} -> node_aligned_tokens={len(tids)} "
            f"(+{len(tids) - len(orig_mods[m]['tids'])}, {(len(tids)/len(orig_mods[m]['tids'])-1)*100:+.1f}%)"
        )

    part2 = run_suite(
        na_mods,
        golay,
        "node_aligned_bpe",
        save_primary_map_path=SCRATCH_DIR / "golay-map-node-aligned.json",
    )

    out = {
        "experiment": "IRIS_GOLAY_STRUCTURE_20261214_FOLLOWUP",
        "seeds": SEEDS,
        "part1_installed_bpe": part1,
        "part2_node_aligned_bpe": part2,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    (OUT_DIR / "followup_results.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"All done in {out['elapsed_seconds']}s. Wrote followup_results.json.")


if __name__ == "__main__":
    main()
