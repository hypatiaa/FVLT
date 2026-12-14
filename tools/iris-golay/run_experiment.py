"""Run the frozen Lean-structure Golay vocabulary experiment and write results.json + golay-map-structural.json."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import statistics
import time

import golay_struct_lib as lib

OUT_DIR = Path(__file__).resolve().parent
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


def summarize_seed_scores(seed_results):
    """Aggregate list of score_edges() dicts across matched seeds."""
    valid = [r for r in seed_results if r is not None]
    if not valid:
        return None
    out = {}
    for mode in ("weighted", "unique"):
        cnt = valid[0][mode]["count"]
        means = [r[mode]["mean"] for r in valid]
        octs = [r[mode]["octad"] for r in valid]
        mogs = [r[mode]["mog_mean_active_cols"] for r in valid]
        heav = [r[mode]["mog_mean_heavy_cols"] for r in valid]
        oct4 = [r[mode]["mog_octad_le4_cols_frac"] for r in valid if r[mode]["mog_octad_le4_cols_frac"] is not None]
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
            "mog_mean_active_cols": {
                "avg": statistics.mean(mogs),
                "std": statistics.stdev(mogs) if len(mogs) > 1 else 0.0,
            },
            "mog_mean_heavy_cols": {
                "avg": statistics.mean(heav),
                "std": statistics.stdev(heav) if len(heav) > 1 else 0.0,
            },
            "mog_octad_le4_cols_frac": (
                {
                    "avg": statistics.mean(oct4),
                    "std": statistics.stdev(oct4) if len(oct4) > 1 else 0.0,
                }
                if oct4
                else None
            ),
        }
    return out


def extract_traces(wilson_data):
    """Extract first Wilson app (and first non-self app), first forallE/lam binder+bvar, first letE+bvar, and a shared-bvar multi-binder trace."""
    raw_bytes = wilson_data["raw_bytes"]
    tok_spans = wilson_data["tok_spans"]
    byte_to_tok = wilson_data["byte_to_tok"]
    recs = wilson_data["records"]

    def tok_info(b0, b1):
        tpos = byte_to_tok[b0]
        _, tid, ts, te = tok_spans[tpos]
        return {
            "tok_pos": tpos,
            "tid": tid,
            "tok_byte_span": [ts, te],
            "tok_len": te - ts,
            "offset_in_tok": b0 - ts,
            "tok_bytes_hex": raw_bytes[ts:te].hex(),
            "crosses_before": ts < b0,
            "crosses_after": te > b1,
        }

    traces = {}
    for r in recs:
        for slot in ("type_dag", "value_dag"):
            if r[slot] is None:
                continue
            nodes, _ = r[slot]
            for nd in nodes:
                if nd["tag"] == 5:
                    fn_nd = nodes[nd["fn"]]
                    arg_nd = nodes[nd["arg"]]
                    fn_tok = tok_info(*fn_nd["tag_span"])
                    arg_tok = tok_info(*arg_nd["tag_span"])
                    entry = {
                        "decl_idx": r["decl_idx"],
                        "decl_name": r["name_str"],
                        "decl_kind": r["meta"]["kind"],
                        "slot": slot,
                        "app_node_id": nd["id"],
                        "app_tag_span": list(nd["tag_span"]),
                        "app_node_span": list(nd["node_span"]),
                        "app_rep_tok": tok_info(*nd["tag_span"]),
                        "fn_node_id": fn_nd["id"],
                        "fn_tag_name": fn_nd["tag_name"],
                        "fn_detail": fn_nd.get("name", fn_nd.get("bvar_idx", fn_nd.get("binder_name", ""))),
                        "fn_tag_span": list(fn_nd["tag_span"]),
                        "fn_node_span": list(fn_nd["node_span"]),
                        "fn_rep_tok": fn_tok,
                        "arg_node_id": arg_nd["id"],
                        "arg_tag_name": arg_nd["tag_name"],
                        "arg_detail": arg_nd.get("name", arg_nd.get("bvar_idx", arg_nd.get("binder_name", ""))),
                        "arg_tag_span": list(arg_nd["tag_span"]),
                        "arg_node_span": list(arg_nd["node_span"]),
                        "arg_rep_tok": arg_tok,
                        "same_tok_id": fn_tok["tid"] == arg_tok["tid"],
                        "same_tok_pos": fn_tok["tok_pos"] == arg_tok["tok_pos"],
                    }
                    if "first_app" not in traces:
                        traces["first_app"] = entry
                    if "first_nonself_app" not in traces and not entry["same_tok_id"]:
                        traces["first_nonself_app"] = entry
                    if "first_app" in traces and "first_nonself_app" in traces:
                        break
            if "first_app" in traces and "first_nonself_app" in traces:
                break
        if "first_app" in traces and "first_nonself_app" in traces:
            break

    # Binders: first forallE/lam with bound use, first letE with bound use, and first shared bvar with >=2 binders
    for r in recs:
        for slot in ("type_dag", "value_dag"):
            if r[slot] is None:
                continue
            nodes, _ = r[slot]
            open_bvars = [None] * len(nodes)
            bvar_binders = {}
            for nid, nd in enumerate(nodes):
                tag = nd["tag"]
                if tag == 0:
                    open_bvars[nid] = {nd["bvar_idx"]: {nid: 1}}
                elif tag == 5:
                    d = {}
                    for c in (nd["fn"], nd["arg"]):
                        for k, mp in open_bvars[c].items():
                            dk = d.setdefault(k, {})
                            for bn, cnt in mp.items():
                                dk[bn] = dk.get(bn, 0) + cnt
                    open_bvars[nid] = d
                elif tag in (6, 7, 8):
                    d = {}
                    pre = (nd["type"],) if tag in (6, 7) else (nd["type"], nd["val"])
                    for c in pre:
                        for k, mp in open_bvars[c].items():
                            dk = d.setdefault(k, {})
                            for bn, cnt in mp.items():
                                dk[bn] = dk.get(bn, 0) + cnt
                    bound0 = open_bvars[nd["body"]].get(0, {})
                    for bn in bound0:
                        bvar_binders.setdefault(bn, []).append(nid)
                    if bound0:
                        bn = min(bound0.keys())
                        bvar_nd = nodes[bn]
                        entry = {
                            "decl_idx": r["decl_idx"],
                            "decl_name": r["name_str"],
                            "slot": slot,
                            "binder_node_id": nid,
                            "binder_tag_name": nd["tag_name"],
                            "binder_name": nd["binder_name"],
                            "binder_tag_span": list(nd["tag_span"]),
                            "binder_node_span": list(nd["node_span"]),
                            "binder_rep_tok": tok_info(*nd["tag_span"]),
                            "bvar_node_id": bn,
                            "bvar_idx": bvar_nd["bvar_idx"],
                            "occurrences_in_body": bound0[bn],
                            "bvar_tag_span": list(bvar_nd["tag_span"]),
                            "bvar_node_span": list(bvar_nd["node_span"]),
                            "bvar_rep_tok": tok_info(*bvar_nd["tag_span"]),
                        }
                        if tag in (6, 7) and "first_binder" not in traces:
                            traces["first_binder"] = entry
                        if tag == 8 and "first_let_binder" not in traces:
                            traces["first_let_binder"] = entry
                    for k, mp in open_bvars[nd["body"]].items():
                        if k > 0:
                            dk = d.setdefault(k - 1, {})
                            for bn, cnt in mp.items():
                                dk[bn] = dk.get(bn, 0) + cnt
                    open_bvars[nid] = d
                elif tag in (10, 11):
                    open_bvars[nid] = open_bvars[nd["body"]]
                else:
                    open_bvars[nid] = {}
            if "first_shared_bvar_multi_binder" not in traces:
                for bn, blist in bvar_binders.items():
                    if len(blist) >= 2:
                        bvar_nd = nodes[bn]
                        traces["first_shared_bvar_multi_binder"] = {
                            "decl_idx": r["decl_idx"],
                            "decl_name": r["name_str"],
                            "slot": slot,
                            "bvar_node_id": bn,
                            "bvar_idx": bvar_nd["bvar_idx"],
                            "bvar_tag_span": list(bvar_nd["tag_span"]),
                            "bvar_rep_tok": tok_info(*bvar_nd["tag_span"]),
                            "num_distinct_binders": len(blist),
                            "sample_binders": [
                                {
                                    "node_id": bid,
                                    "tag_name": nodes[bid]["tag_name"],
                                    "binder_name": nodes[bid]["binder_name"],
                                    "rep_tid": tok_info(*nodes[bid]["tag_span"])["tid"],
                                }
                                for bid in blist[:4]
                            ],
                        }
                        break
    return traces


def main():
    t0 = time.time()
    golay = lib.build_golay()
    _, _, id_to_bytes = lib.load_vocab()

    # Exact theoretical MOG baselines over G24
    nonzero_mog_sup = [golay["mog_col_support"][i] for i in range(1, lib.N_VOCAB)]
    nonzero_mog_heavy = [golay["mog_heavy_cols"][i] for i in range(1, lib.N_VOCAB)]
    octad_indices = [i for i in range(1, lib.N_VOCAB) if golay["weights"][i] == 8]
    octad_sup_hist = Counter(golay["mog_col_support"][i] for i in octad_indices)
    mog_theory = {
        "nonzero_mean_active_cols": sum(nonzero_mog_sup) / len(nonzero_mog_sup),
        "nonzero_mean_heavy_cols": sum(nonzero_mog_heavy) / len(nonzero_mog_heavy),
        "octad_count": len(octad_indices),
        "octad_active_col_hist": dict(sorted(octad_sup_hist.items())),
        "octad_le4_cols_frac": sum(v for k, v in octad_sup_hist.items() if k <= 4) / len(octad_indices),
        "nonzero_mean_hamming": sum(golay["weights"][1:]) / (lib.N_VOCAB - 1),
        "nonzero_octad_frac": len(octad_indices) / (lib.N_VOCAB - 1),
    }

    # 1. Load all three modules (exact round-trip verified against jsonl)
    mods = {m: lib.load_module(m, id_to_bytes) for m in lib.MODULES}
    mod_rels = {}
    mod_dir = {}
    mod_diag = {}
    for m in lib.MODULES:
        rels, dlists, diag = lib.extract_relations(mods[m])
        mod_rels[m] = rels
        mod_dir[m] = dlists
        mod_diag[m] = diag

    traces = extract_traces(mods["WilsonMechanism"])

    # 2. Freeze training sets EXCLUSIVELY on WilsonMechanism
    w_rels = mod_rels["WilsonMechanism"]
    w_dir = mod_dir["WilsonMechanism"]

    w_struct_dag = Counter()
    for rname in ("app_dag", "binder_dag", "type_proof_root", "decl_prereq"):
        w_struct_dag.update(w_rels[rname])
    w_struct_directed = (
        w_dir["app_dag"]
        + w_dir["binder_dag"]
        + w_dir["type_proof_root"]
        + w_dir["decl_prereq"]
    )

    w_struct_endpoints = set()
    for u, v in w_struct_dag:
        w_struct_endpoints.add(u)
        w_struct_endpoints.add(v)

    w_all_seen_pairs = set(w_struct_dag.keys()) | set(w_rels["adjacency"].keys())
    w_all_endpoints = set(w_struct_endpoints)
    for u, v in w_rels["adjacency"]:
        w_all_endpoints.add(u)
        w_all_endpoints.add(v)

    print(
        f"Wilson training edges: struct_dag={len(w_struct_dag)} unique / {sum(w_struct_dag.values())} weighted, "
        f"app_dag={len(w_rels['app_dag'])}/{sum(w_rels['app_dag'].values())}, "
        f"binder_dag={len(w_rels['binder_dag'])}/{sum(w_rels['binder_dag'].values())}, "
        f"adjacency={len(w_rels['adjacency'])}/{sum(w_rels['adjacency'].values())}"
    )

    # 3. Fit all map families on WilsonMechanism with 5 matched seeds
    maps_struct_dag = []
    maps_app_dag = []
    maps_adj = []
    maps_struct_shuffled = []
    shuffle_self_loops = []

    for seed in SEEDS:
        maps_struct_dag.append(lib.fit_golay_map(w_struct_dag, golay["weights"], seed))
        maps_app_dag.append(lib.fit_golay_map(w_rels["app_dag"], golay["weights"], seed))
        maps_adj.append(lib.fit_golay_map(w_rels["adjacency"], golay["weights"], seed))
        shuf_edges, shuf_self = lib.shuffle_edges_preserving_marginals(w_struct_directed, seed + 10000)
        shuffle_self_loops.append(shuf_self)
        maps_struct_shuffled.append(lib.fit_golay_map(shuf_edges, golay["weights"], seed))
        print(f"Fitted seed {seed} (elapsed {time.time() - t0:.1f}s, shuf_self_loops={shuf_self})")

    # Save primary frozen structural map (seed 1214)
    primary_map = maps_struct_dag[0]
    (OUT_DIR / "golay-map-structural.json").write_text(json.dumps(primary_map), encoding="utf-8")
    primary_map_sha256 = hashlib.sha256(json.dumps(primary_map).encode("utf-8")).hexdigest()

    # 4. Verify invertibility and 3-bit corruption recovery on all three streams
    inv_primary = {a: i for i, a in enumerate(primary_map)}
    assert len(inv_primary) == lib.N_VOCAB
    triples = list(golay["errors"](3))
    codec_verification = {}
    for m in lib.MODULES:
        tids = mods[m]["tids"]
        out = [
            inv_primary[golay["recover"](golay["encode"](primary_map[t]) ^ triples[i % len(triples)])]
            for i, t in enumerate(tids)
        ]
        exact_ids = out == tids
        repacked = lib.pack_ids(out, 12)
        exact_archive = repacked == mods[m]["raw_tok_archive"]
        recovered_bytes = b"".join(id_to_bytes[t] for t in out)
        exact_bytes = recovered_bytes == mods[m]["raw_bytes"]
        # Also verify 4-bit rejection on first token
        cw0 = golay["encode"](primary_map[tids[0]])
        e4 = next(golay["errors"](4))
        w4_rejected = golay["recover"](cw0 ^ e4) is None
        codec_verification[m] = {
            "tokens": len(tids),
            "three_bit_flips_total": len(tids) * 3,
            "exact_ids_recovered": exact_ids,
            "exact_archive_match": exact_archive,
            "exact_ldag_bytes_match": exact_bytes,
            "sample_weight4_rejected": w4_rejected,
            "archive_sha256": hashlib.sha256(repacked).hexdigest(),
        }
        assert exact_ids and exact_archive and exact_bytes and w4_rejected

    # 5. Evaluate exploratory transfer across all 3 modules, all relations, all splits
    families = {
        "original": [list(range(lib.N_VOCAB))],
        "wilson_struct_dag": maps_struct_dag,
        "wilson_app_dag": maps_app_dag,
        "wilson_adj": maps_adj,
        "wilson_struct_shuffled": maps_struct_shuffled,
    }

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
                res_by_fam = {}
                for fname, flist in families.items():
                    seed_scores = [lib.score_edges(sub_edges, perm, golay) for perm in flist]
                    res_by_fam[fname] = summarize_seed_scores(seed_scores)
                evaluation[m][rname][sname] = res_by_fam

    results = {
        "experiment": "IRIS_GOLAY_STRUCTURE_20261214",
        "standing": "exploratory_transfer (fit exclusively on WilsonMechanism; eval modules previously inspected in adjacency study)",
        "seeds": SEEDS,
        "primary_map_file": "golay-map-structural.json",
        "primary_map_seed": SEEDS[0],
        "primary_map_sha256": primary_map_sha256,
        "training_summary_wilson": {
            "struct_dag_unique_pairs": len(w_struct_dag),
            "struct_dag_weighted_edges": sum(w_struct_dag.values()),
            "struct_dag_endpoints": len(w_struct_endpoints),
            "all_wilson_pairs_union_adj": len(w_all_seen_pairs),
            "all_wilson_endpoints_union_adj": len(w_all_endpoints),
            "shuffle_self_loops_per_seed": shuffle_self_loops,
        },
        "mog_theory_baseline": mog_theory,
        "traces_wilson": traces,
        "diagnostics": mod_diag,
        "codec_verification": codec_verification,
        "evaluation": evaluation,
        "elapsed_seconds": round(time.time() - t0, 2),
    }

    (OUT_DIR / "results.json").write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Done in {results['elapsed_seconds']}s. Wrote results.json and golay-map-structural.json.")


if __name__ == "__main__":
    main()
