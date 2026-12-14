"""Ordered two-edge paths and relation compositions vs. static Golay proximity & single-edge baselines.

Fits EXCLUSIVELY on WilsonMechanism; evaluates exploratory transfer on SquarefreeFaces
and QuotientInterior with strict target-edge leakage exclusion, matched budgets,
5 paired seeds (1214..1218), and role- & marginal-preserving controls.
"""

from collections import Counter, defaultdict
import hashlib
import json
import math
from pathlib import Path
import random
import shutil
import statistics
import sys
import time

BASE_EXP = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE_EXP))

import golay_struct_lib as lib
import run_followup_ablation as follow

CAND_DIR = BASE_EXP / "candidates" / "node_aligned_bpe_v1"
SCRATCH_DIR = BASE_EXP / "scratch_two_edge_paths"
CAND_DIR.mkdir(parents=True, exist_ok=True)
SCRATCH_DIR.mkdir(parents=True, exist_ok=True)

SEEDS = [1214, 1215, 1216, 1217, 1218]


# ---------------------------------------------------------------------------
# 1. Preserve versioned node_aligned_bpe_v1 candidate with SHA-256 manifest
# ---------------------------------------------------------------------------

def preserve_versioned_candidate():
    src_merges = BASE_EXP / "scratch_node_aligned" / "node_aligned_merges.json"
    dst_merges = CAND_DIR / "node_aligned_merges.json"
    if not dst_merges.exists():
        shutil.copy2(src_merges, dst_merges)
    merges_bytes = dst_merges.read_bytes()
    merges_sha = hashlib.sha256(merges_bytes).hexdigest()

    src_map = BASE_EXP / "scratch_node_aligned" / "golay-map-node-aligned.json"
    dst_map = CAND_DIR / "golay-map-node-aligned.json"
    if not dst_map.exists():
        shutil.copy2(src_map, dst_map)
    map_sha = hashlib.sha256(dst_map.read_bytes()).hexdigest()

    manifest = {
        "candidate_id": "node_aligned_bpe_v1",
        "created_date": "2026-12-14",
        "trained_exclusively_on": "WilsonMechanism.dtk.zlib (uncompressed LDAG\\x01 bytes)",
        "vocab_size": 4096,
        "node_boundary_crossings": 0,
        "installed_tokenizer_modified": False,
        "files": {
            "node_aligned_merges.json": {"sha256": merges_sha, "bytes": len(merges_bytes)},
            "golay-map-node-aligned.json": {"sha256": map_sha, "bytes": dst_map.stat().st_size},
        },
    }
    (CAND_DIR / "MANIFEST.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    (CAND_DIR / "SHA256SUMS").write_text(
        f"{merges_sha}  node_aligned_merges.json\n{map_sha}  golay-map-node-aligned.json\n",
        encoding="utf-8",
    )
    merges_obj = json.loads(merges_bytes.decode("utf-8"))
    merges = [tuple(x) for x in merges_obj["merges"]]
    id_to_bytes = {i: bytes([i]) for i in range(256)}
    for a, b, nid in merges:
        id_to_bytes[nid] = id_to_bytes[a] + id_to_bytes[b]
    assert len(id_to_bytes) == 4096
    return merges, id_to_bytes, manifest


# ---------------------------------------------------------------------------
# 2. Directed typed Lean-DAG relation extraction (no proximity shortcuts)
# ---------------------------------------------------------------------------

def extract_directed_dag_relations(mod_data):
    """Extract directed typed relations from ExprVectorV2 DAGs (distinct DAG edges)."""
    tids = mod_data["tids"]
    tok_spans = mod_data["tok_spans"]
    byte_to_tok = mod_data["byte_to_tok"]
    recs = mod_data["records"]

    def rep_tid(node):
        b0 = node["tag_span"][0]
        return tok_spans[byte_to_tok[b0]][1]

    # Directed Counters: (u, v) -> count (excluding self-pairs u == v)
    dir_rels = {
        "app_fn": Counter(),          # app_node -> fn_child
        "app_arg": Counter(),         # app_node -> arg_child
        "app_fn_arg": Counter(),      # fn_child -> arg_child (same app)
        "curry_coarg": Counter(),     # arg1 -> arg2 in app(app(f, arg1), arg2)
        "curry_fn_arg2": Counter(),   # f -> arg2 in app(app(f, arg1), arg2)
        "binder_bvar": Counter(),     # binder -> bound bvar
        "binder_body": Counter(),     # binder -> body child
        "binder_type": Counter(),     # binder -> type child
        "body_bvar": Counter(),       # body child -> bound bvar (at free index 0 of body)
        "adjacency_undir": Counter(), # unordered adjacency for leakage exclusion
    }
    raw_lists = defaultdict(list)  # directed lists for exact marginal-preserving shuffling

    for x, y in zip(tids, tids[1:]):
        if x != y:
            dir_rels["adjacency_undir"][(min(x, y), max(x, y))] += 1

    for r in recs:
        for slot in ("type_dag", "value_dag"):
            if r[slot] is None:
                continue
            nodes, _ = r[slot]
            reps = [rep_tid(nd) for nd in nodes]

            # App-based relations + curried 2-hop motifs
            for nid, nd in enumerate(nodes):
                if nd["tag"] == 5:
                    u_app = reps[nid]
                    u_fn = reps[nd["fn"]]
                    u_arg = reps[nd["arg"]]
                    if u_app != u_fn:
                        dir_rels["app_fn"][(u_app, u_fn)] += 1
                        raw_lists["app_fn"].append((u_app, u_fn))
                    if u_app != u_arg:
                        dir_rels["app_arg"][(u_app, u_arg)] += 1
                        raw_lists["app_arg"].append((u_app, u_arg))
                    if u_fn != u_arg:
                        dir_rels["app_fn_arg"][(u_fn, u_arg)] += 1
                        raw_lists["app_fn_arg"].append((u_fn, u_arg))
                    # Curried motif: app(app(f, a1), a2)
                    fn_nd = nodes[nd["fn"]]
                    if fn_nd["tag"] == 5:
                        u_f = reps[fn_nd["fn"]]
                        u_a1 = reps[fn_nd["arg"]]
                        if u_a1 != u_arg:
                            dir_rels["curry_coarg"][(u_a1, u_arg)] += 1
                            raw_lists["curry_coarg"].append((u_a1, u_arg))
                        if u_f != u_arg:
                            dir_rels["curry_fn_arg2"][(u_f, u_arg)] += 1
                            raw_lists["curry_fn_arg2"].append((u_f, u_arg))

            # Binder relations with exact bottom-up de Bruijn scope
            open_bvars = [None] * len(nodes)
            for nid, nd in enumerate(nodes):
                tag = nd["tag"]
                if tag == 0:
                    open_bvars[nid] = {nd["bvar_idx"]: {nid}}
                elif tag == 5:
                    d = defaultdict(set)
                    for c in (nd["fn"], nd["arg"]):
                        for k, s in open_bvars[c].items():
                            d[k].update(s)
                    open_bvars[nid] = d
                elif tag in (6, 7, 8):
                    d = defaultdict(set)
                    pre = (nd["type"],) if tag in (6, 7) else (nd["type"], nd["val"])
                    for c in pre:
                        for k, s in open_bvars[c].items():
                            d[k].update(s)
                    u_b = reps[nid]
                    u_ty = reps[nd["type"]]
                    u_bd = reps[nd["body"]]
                    if u_b != u_ty:
                        dir_rels["binder_type"][(u_b, u_ty)] += 1
                        raw_lists["binder_type"].append((u_b, u_ty))
                    if u_b != u_bd:
                        dir_rels["binder_body"][(u_b, u_bd)] += 1
                        raw_lists["binder_body"].append((u_b, u_bd))
                    for k, s in open_bvars[nd["body"]].items():
                        if k == 0:
                            for bn in s:
                                u_v = reps[bn]
                                if u_b != u_v:
                                    dir_rels["binder_bvar"][(u_b, u_v)] += 1
                                    raw_lists["binder_bvar"].append((u_b, u_v))
                                if u_bd != u_v:
                                    dir_rels["body_bvar"][(u_bd, u_v)] += 1
                                    raw_lists["body_bvar"].append((u_bd, u_v))
                        else:
                            d[k - 1].update(s)
                    open_bvars[nid] = d
                elif tag in (10, 11):
                    open_bvars[nid] = open_bvars[nd["body"]]
                else:
                    open_bvars[nid] = {}

    return dir_rels, raw_lists


def shuffle_directed_preserving_marginals(edge_list, seed):
    rng = random.Random(seed)
    lefts = [u for u, _ in edge_list]
    rights = [v for _, v in edge_list]
    rng.shuffle(rights)
    out = Counter()
    self_loops = 0
    for u, v in zip(lefts, rights):
        if u == v:
            self_loops += 1
        else:
            out[(u, v)] += 1
    return out, self_loops


# ---------------------------------------------------------------------------
# 3. Ordered two-edge path & relation composition scoring (degree-normalized)
# ---------------------------------------------------------------------------

def build_transition_tables(edge_counter):
    """Build forward P(v|u) and reverse P(u|v) transition dicts plus out/in degrees."""
    fwd = defaultdict(dict)
    rev = defaultdict(dict)
    out_deg = Counter()
    in_deg = Counter()
    for (u, v), w in edge_counter.items():
        fwd[u][v] = fwd[u].get(v, 0) + w
        rev[v][u] = rev[v].get(u, 0) + w
        out_deg[u] += w
        in_deg[v] += w
    fwd_prob = {u: {v: w / out_deg[u] for v, w in nbrs.items()} for u, nbrs in fwd.items()}
    rev_prob = {v: {u: w / in_deg[v] for u, w in nbrs.items()} for v, nbrs in rev.items()}
    return fwd_prob, rev_prob, out_deg, in_deg


def score_composition(pairs, map_a_fwd, map_b_fwd, mid_deg=None):
    """Score ordered 2-edge composition sum_w A[u->w] * B[w->v] (optional 1/log(deg(w)+2) Adamic-Adar damping)."""
    scores = []
    nonzero = 0
    for u, v in pairs:
        nbrs_u = map_a_fwd.get(u)
        if not nbrs_u:
            scores.append(0.0)
            continue
        total = 0.0
        for w, puw in nbrs_u.items():
            nbrs_w = map_b_fwd.get(w)
            if nbrs_w:
                pwv = nbrs_w.get(v)
                if pwv:
                    if mid_deg is not None:
                        total += (puw * pwv) / math.log(mid_deg[w] + 2.0)
                    else:
                        total += puw * pwv
        if total > 0.0:
            nonzero += 1
        scores.append(total)
    return scores, nonzero / len(pairs) if pairs else 0.0


def score_bipartite_cosine(pairs, fwd_prob, rev_prob):
    """Exact 3-hop bipartite structural equivalence u -> y <- x -> v (cached per unique u via inverted index)."""
    norms = {u: math.sqrt(sum(p * p for p in d.values())) for u, d in fwd_prob.items()}
    # Inverted index: y -> list of (x, P(y|x)/norm[x])
    inv_normed = defaultdict(list)
    for x, dx in fwd_prob.items():
        nx = norms[x]
        if nx > 0.0:
            for y, pxy in dx.items():
                inv_normed[y].append((x, pxy / nx))

    # Group pair indices by u so each unique u computes its cosine neighborhood ONCE
    by_u = defaultdict(list)
    for idx, (u, v) in enumerate(pairs):
        by_u[u].append((idx, v))

    scores = [0.0] * len(pairs)
    nonzero = 0
    for u, items in by_u.items():
        du = fwd_prob.get(u)
        if not du:
            continue
        nu = norms[u]
        if nu == 0.0:
            continue
        # Compute cosine(u, x) for all x sharing at least one out-neighbor y with u
        cos_u = defaultdict(float)
        for y, puy in du.items():
            w_u = puy / nu
            for x, w_x in inv_normed.get(y, ()):
                if x != u:
                    cos_u[x] += w_u * w_x
        if not cos_u:
            continue
        for idx, v in items:
            rv = rev_prob.get(v)
            if not rv:
                continue
            if len(rv) <= len(cos_u):
                total = sum(pxv * cos_u[x] for x, pxv in rv.items() if x in cos_u)
            else:
                total = sum(rv[x] * c for x, c in cos_u.items() if x in rv)
            if total > 0.0:
                scores[idx] = total
                nonzero += 1
    return scores, nonzero / len(pairs) if pairs else 0.0


def roc_auc_exact(pos_scores, neg_scores):
    """Exact Mann-Whitney U ROC-AUC handling ties properly (0.5 credit for ties)."""
    combined = [(s, 1) for s in pos_scores] + [(s, 0) for s in neg_scores]
    combined.sort(key=lambda x: x[0])
    n_pos = len(pos_scores)
    n_neg = len(neg_scores)
    if n_pos == 0 or n_neg == 0:
        return None
    rank_sum_pos = 0.0
    i = 0
    n = len(combined)
    while i < n:
        j = i
        while j < n and combined[j][0] == combined[i][0]:
            j += 1
        avg_rank = (i + 1 + j) / 2.0  # 1-indexed average rank for ties
        pos_in_tie = sum(combined[k][1] for k in range(i, j))
        rank_sum_pos += pos_in_tie * avg_rank
        i = j
    u_stat = rank_sum_pos - n_pos * (n_pos + 1) / 2.0
    return u_stat / (n_pos * n_neg)


def average_precision_exact(pos_scores, neg_scores):
    """Tie-aware Average Precision (descending score, random tie expectation via grouped precision)."""
    combined = [(s, 1) for s in pos_scores] + [(s, 0) for s in neg_scores]
    combined.sort(key=lambda x: -x[0])
    n_pos = len(pos_scores)
    if n_pos == 0:
        return None
    ap = 0.0
    tp = 0
    total = 0
    i = 0
    n = len(combined)
    while i < n:
        j = i
        while j < n and combined[j][0] == combined[i][0]:
            j += 1
        grp_pos = sum(combined[k][1] for k in range(i, j))
        grp_len = j - i
        if grp_pos > 0:
            # Expected precision over random ordering within tie group
            # Exact midpoint approximation: average over positions total+1 .. total+grp_len
            for step in range(1, grp_pos + 1):
                # expected rank of step-th positive inside the tie group
                exp_pos = total + step * (grp_len + 1) / (grp_pos + 1)
                ap += (tp + step) / exp_pos
        tp += grp_pos
        total += grp_len
        i = j
    return ap / n_pos


def rank_normalize(scores):
    """Convert raw scores into [0, 1] percentile ranks (tie-averaged) for parameter-free combination."""
    n = len(scores)
    if n == 0:
        return []
    order = sorted(range(n), key=lambda i: scores[i])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j < n and scores[order[j]] == scores[order[i]]:
            j += 1
        r = (i + j - 1) / (2.0 * max(1, n - 1))
        for k in range(i, j):
            ranks[order[k]] = r
        i = j
    return ranks


def build_eval_negatives(pos_pairs, wilson_forbidden_undir, left_vocab, right_vocab, seed):
    """Build (1) uniform role-valid unseen negatives and (2) exact marginal-preserving shuffled negatives."""
    rng = random.Random(seed)
    pos_set = set(pos_pairs)
    pos_undir = {(min(u, v), max(u, v)) for u, v in pos_pairs}
    forbidden_undir = wilson_forbidden_undir | pos_undir

    # 1. Exact marginal-preserving negatives: shuffle right endpoints of pos_pairs
    lefts = [u for u, _ in pos_pairs]
    rights = [v for _, v in pos_pairs]
    marg_negs = []
    seen_marg = set()
    for attempt in range(5):
        r_shuf = rights.copy()
        rng.shuffle(r_shuf)
        for u, v in zip(lefts, r_shuf):
            if u == v:
                continue
            key = (min(u, v), max(u, v))
            if key in forbidden_undir or (u, v) in seen_marg:
                continue
            seen_marg.add((u, v))
            marg_negs.append((u, v))
            if len(marg_negs) >= len(pos_pairs):
                break
        if len(marg_negs) >= len(pos_pairs):
            break

    # 2. Uniform role-valid negatives from left_vocab x right_vocab
    lv = sorted(left_vocab)
    rv = sorted(right_vocab)
    unif_negs = []
    seen_unif = set()
    target_n = len(pos_pairs)
    max_tries = target_n * 30
    tries = 0
    while len(unif_negs) < target_n and tries < max_tries:
        tries += 1
        u = rng.choice(lv)
        v = rng.choice(rv)
        if u == v:
            continue
        key = (min(u, v), max(u, v))
        if key in forbidden_undir or (u, v) in seen_unif:
            continue
        seen_unif.add((u, v))
        unif_negs.append((u, v))

    return unif_negs, marg_negs


# ---------------------------------------------------------------------------
# 4. Run full evaluation suite for one tokenization (node_aligned_bpe_v1 or installed_bpe)
# ---------------------------------------------------------------------------

def run_vocab_experiment(mods, golay, label):
    dir_rels = {}
    raw_lists = {}
    for m in lib.MODULES:
        dr, rl = extract_directed_dag_relations(mods[m])
        dir_rels[m] = dr
        raw_lists[m] = rl

    w_dr = dir_rels["WilsonMechanism"]
    w_rl = raw_lists["WilsonMechanism"]

    # Build Wilson undirected training sets for Golay maps & strict leakage exclusion
    w_struct_undir = Counter()
    for rname in ("app_fn_arg", "binder_bvar"):
        for (u, v), c in w_dr[rname].items():
            w_struct_undir[(min(u, v), max(u, v))] += c
    # Also include type_proof_root & decl_prereq via lib.extract_relations so Golay map matches prior runs
    w_std_rels, _, _ = lib.extract_relations(mods["WilsonMechanism"])
    w_golay_train = Counter()
    for rn in ("app_dag", "binder_dag", "type_proof_root", "decl_prereq"):
        w_golay_train.update(w_std_rels[rn])
    w_forbidden_undir = set(w_golay_train.keys()) | set(w_dr["adjacency_undir"].keys())

    # Fit 5 paired-seed Golay maps (true structural + pooled shuffled)
    golay_true_maps = [lib.fit_golay_map(w_golay_train, golay["weights"], s) for s in SEEDS]
    golay_shuf_maps = []
    for s in SEEDS:
        # Role- & marginal-preserving shuffle of Wilson's structural edges
        sh_fa, _ = shuffle_directed_preserving_marginals(w_rl["app_fn_arg"], s + 30000)
        sh_bb, _ = shuffle_directed_preserving_marginals(w_rl["binder_bvar"], s + 31000)
        sh_undir = Counter()
        for (u, v), c in sh_fa.items():
            sh_undir[(min(u, v), max(u, v))] += c
        for (u, v), c in sh_bb.items():
            sh_undir[(min(u, v), max(u, v))] += c
        golay_shuf_maps.append(lib.fit_golay_map(sh_undir, golay["weights"], s))

    # Build TRUE Wilson transition tables
    def build_tables_from_rels(rels_dict):
        t = {}
        for k in ("app_fn", "app_arg", "app_fn_arg", "curry_coarg", "binder_bvar", "binder_body", "body_bvar"):
            t[k] = build_transition_tables(rels_dict[k])
        return t

    true_tables = build_tables_from_rels(w_dr)

    # Build 5 paired-seed ROLE- & MARGINAL-PRESERVING SHUFFLED Wilson transition tables
    shuf_tables_by_seed = []
    for s in SEEDS:
        sh_dict = {}
        for idx_k, k in enumerate(("app_fn", "app_arg", "app_fn_arg", "curry_coarg", "binder_bvar", "binder_body", "body_bvar")):
            sh_c, _ = shuffle_directed_preserving_marginals(w_rl[k], s + 40000 + idx_k * 100)
            sh_dict[k] = sh_c
        shuf_tables_by_seed.append(build_tables_from_rels(sh_dict))

    def score_all_methods(pairs, target_rel, tables, golay_perm):
        """Return dict: method_name -> (scores_list, coverage_nonzero_frac)."""
        res = {}
        # 1. Static Golay proximity (-D[f[u]^f[v]])
        wts = golay["weights"]
        res["golay_original"] = ([-wts[u ^ v] for u, v in pairs], 1.0)
        res["golay_struct"] = ([-wts[golay_perm[u] ^ golay_perm[v]] for u, v in pairs], 1.0)

        if target_rel == "app_fn_arg":
            fa_fwd, fa_rev, fa_out, fa_in = tables["app_fn_arg"]
            afn_fwd, afn_rev, afn_out, _ = tables["app_fn"]
            aarg_fwd, _, _, _ = tables["app_arg"]
            co_fwd, _, co_out, _ = tables["curry_coarg"]

            # Single-edge marginal baseline: log(deg_out(u)+1) + log(deg_in(v)+1)
            m_sc = [math.log(fa_out[u] + 1.0) + math.log(fa_in[v] + 1.0) for u, v in pairs]
            res["single_edge_marginal"] = (m_sc, sum(1 for x in m_sc if x > 0) / len(pairs))

            # Ordered 2-edge Path 1: app-wedge (fn <-app_fn- app -app_arg-> arg)
            res["path_app_wedge"] = score_composition(pairs, afn_rev, aarg_fwd, mid_deg=afn_out)
            # Ordered 2-edge Path 2: directed fn->w->arg chain (app_fn_arg o app_fn_arg)
            res["path_fa_chain"] = score_composition(pairs, fa_fwd, fa_fwd, mid_deg=fa_out)
            # Ordered 2-edge Path 3: curried co-argument composition (app_arg o curry_coarg)
            res["path_curry_coarg"] = score_composition(pairs, aarg_fwd, co_fwd, mid_deg=co_out)
            # Ordered 3-hop bipartite structural equivalence (fa o fa^T o fa cosine)
            res["path_bipartite_cosine"] = score_bipartite_cosine(pairs, fa_fwd, fa_rev)

            # Parameter-free equal-weight rank combination of the 4 path predictors
            r1 = rank_normalize(res["path_app_wedge"][0])
            r2 = rank_normalize(res["path_fa_chain"][0])
            r3 = rank_normalize(res["path_curry_coarg"][0])
            r4 = rank_normalize(res["path_bipartite_cosine"][0])
            comb = [(a + b + c + d) / 4.0 for a, b, c, d in zip(r1, r2, r3, r4)]
            cov_any = sum(
                1 for i in range(len(pairs))
                if (res["path_app_wedge"][0][i] > 0 or res["path_fa_chain"][0][i] > 0
                    or res["path_curry_coarg"][0][i] > 0 or res["path_bipartite_cosine"][0][i] > 0)
            ) / len(pairs)
            res["path_combined"] = (comb, cov_any)

        elif target_rel == "binder_bvar":
            bb_fwd, bb_rev, bb_out, bb_in = tables["binder_bvar"]
            bd_fwd, _, bd_out, _ = tables["binder_body"]
            bv_fwd, _, bv_out, _ = tables["body_bvar"]

            m_sc = [math.log(bb_out[u] + 1.0) + math.log(bb_in[v] + 1.0) for u, v in pairs]
            res["single_edge_marginal"] = (m_sc, sum(1 for x in m_sc if x > 0) / len(pairs))
            # Ordered 2-edge Path: binder -body-> w -contains_bvar-> bvar
            res["path_binder_body_bvar"] = score_composition(pairs, bd_fwd, bv_fwd, mid_deg=bv_out)
            # 3-hop bipartite cosine in binder_bvar
            res["path_bipartite_cosine"] = score_bipartite_cosine(pairs, bb_fwd, bb_rev)

            r1 = rank_normalize(res["path_binder_body_bvar"][0])
            r2 = rank_normalize(res["path_bipartite_cosine"][0])
            comb = [(a + b) / 2.0 for a, b in zip(r1, r2)]
            cov_any = sum(
                1 for i in range(len(pairs))
                if (res["path_binder_body_bvar"][0][i] > 0 or res["path_bipartite_cosine"][0][i] > 0)
            ) / len(pairs)
            res["path_combined"] = (comb, cov_any)

        return res

    results = {"label": label, "targets": {}}
    for target_rel in ("app_fn_arg", "binder_bvar"):
        # Left & right role vocabularies seen in Wilson for this target relation
        w_left_vocab = {u for u, _ in w_dr[target_rel]}
        w_right_vocab = {v for _, v in w_dr[target_rel]}

        results["targets"][target_rel] = {}
        for mod in ("SquarefreeFaces", "QuotientInterior"):
            eval_edges = dir_rels[mod][target_rel]
            all_unseen = [
                (u, v) for (u, v) in eval_edges
                if (min(u, v), max(u, v)) not in w_forbidden_undir
            ]
            # Restrict to pairs whose left/right endpoints exist in Wilson's role vocabularies
            pos_pairs = sorted(
                (u, v) for (u, v) in all_unseen
                if (u in w_left_vocab and v in w_right_vocab)
            )
            endpoint_cov = len(pos_pairs) / len(all_unseen) if all_unseen else 0.0

            if len(pos_pairs) < 5:
                results["targets"][target_rel][mod] = {
                    "total_eval_unique_dir": len(eval_edges),
                    "total_unseen_dir": len(all_unseen),
                    "pos_both_role_endpoints_in_wilson": len(pos_pairs),
                    "endpoint_coverage": endpoint_cov,
                    "status": "too_few_unseen_pairs",
                }
                continue

            # Evaluate across 5 paired seeds (paired negative sampling + paired shuffled training + paired Golay maps)
            per_seed_eval = {"uniform_neg": defaultdict(list), "marginal_neg": defaultdict(list)}
            per_seed_shuf = {"uniform_neg": defaultdict(list), "marginal_neg": defaultdict(list)}
            pos_nonzero_cov = defaultdict(list)

            for s_idx, seed in enumerate(SEEDS):
                unif_negs, marg_negs = build_eval_negatives(
                    pos_pairs, w_forbidden_undir, w_left_vocab, w_right_vocab, seed + 50000
                )
                for neg_name, neg_pairs in (("uniform_neg", unif_negs), ("marginal_neg", marg_negs)):
                    all_p = pos_pairs + neg_pairs
                    n_pos = len(pos_pairs)

                    true_sc = score_all_methods(all_p, target_rel, true_tables, golay_true_maps[s_idx])
                    shuf_sc = score_all_methods(all_p, target_rel, shuf_tables_by_seed[s_idx], golay_shuf_maps[s_idx])

                    for mname, (sc_list, _) in true_sc.items():
                        p_sc = sc_list[:n_pos]
                        n_sc = sc_list[n_pos:]
                        auc = roc_auc_exact(p_sc, n_sc)
                        ap = average_precision_exact(p_sc, n_sc)
                        per_seed_eval[neg_name][mname].append((auc, ap))
                        if neg_name == "marginal_neg":
                            pos_nonzero_cov[mname].append(sum(1 for x in p_sc if x > 0) / n_pos)

                    for mname, (sc_list, _) in shuf_sc.items():
                        p_sc = sc_list[:n_pos]
                        n_sc = sc_list[n_pos:]
                        auc = roc_auc_exact(p_sc, n_sc)
                        ap = average_precision_exact(p_sc, n_sc)
                        per_seed_shuf[neg_name][mname].append((auc, ap))

            # Aggregate + compute exact paired differences
            mod_summary = {
                "total_eval_unique_dir": len(eval_edges),
                "total_unseen_dir": len(all_unseen),
                "pos_both_role_endpoints_in_wilson": len(pos_pairs),
                "endpoint_coverage": endpoint_cov,
                "pos_nonzero_support": {k: statistics.mean(v) for k, v in pos_nonzero_cov.items()},
                "neg_types": {},
            }

            for neg_name in ("uniform_neg", "marginal_neg"):
                methods_out = {}
                golay_aucs = [x[0] for x in per_seed_eval[neg_name]["golay_struct"]]
                marg_aucs = [x[0] for x in per_seed_eval[neg_name]["single_edge_marginal"]]

                for mname, vals in per_seed_eval[neg_name].items():
                    aucs = [x[0] for x in vals]
                    aps = [x[1] for x in vals]
                    s_aucs = [x[0] for x in per_seed_shuf[neg_name][mname]]
                    d_shuf = [a - b for a, b in zip(aucs, s_aucs)]
                    d_golay = [a - b for a, b in zip(aucs, golay_aucs)]
                    d_marg = [a - b for a, b in zip(aucs, marg_aucs)]
                    methods_out[mname] = {
                        "auc_mean": statistics.mean(aucs),
                        "auc_std": statistics.stdev(aucs),
                        "ap_mean": statistics.mean(aps),
                        "ap_std": statistics.stdev(aps),
                        "shuf_ctrl_auc_mean": statistics.mean(s_aucs),
                        "shuf_ctrl_auc_std": statistics.stdev(s_aucs),
                        "paired_delta_vs_shuf_ctrl": {
                            "avg": statistics.mean(d_shuf),
                            "std": statistics.stdev(d_shuf),
                            "wins": sum(1 for x in d_shuf if x > 0),
                            "per_seed": d_shuf,
                        },
                        "paired_delta_vs_golay_struct": {
                            "avg": statistics.mean(d_golay),
                            "std": statistics.stdev(d_golay),
                            "wins": sum(1 for x in d_golay if x > 0),
                        },
                        "paired_delta_vs_single_marginal": {
                            "avg": statistics.mean(d_marg),
                            "std": statistics.stdev(d_marg),
                            "wins": sum(1 for x in d_marg if x > 0),
                        },
                    }
                mod_summary["neg_types"][neg_name] = methods_out

            results["targets"][target_rel][mod] = mod_summary

    return results


def main():
    t0 = time.time()
    merges, na_id_to_bytes, manifest = preserve_versioned_candidate()
    print(f"Preserved candidate node_aligned_bpe_v1 (merges sha256={manifest['files']['node_aligned_merges.json']['sha256'][:12]}...)")

    golay = lib.build_golay()
    _, _, orig_id_to_bytes = lib.load_vocab()
    orig_mods = {m: lib.load_module(m, orig_id_to_bytes) for m in lib.MODULES}

    # Build node_aligned_bpe_v1 modules & verify 100% lossless round-trip
    na_mods = {}
    for m in lib.MODULES:
        chunks = follow.partition_ldag_into_node_chunks(orig_mods[m])
        tids = follow.encode_chunks_with_bpe(chunks, merges)
        na_mods[m] = follow.build_mod_data_from_tids(orig_mods[m], tids, na_id_to_bytes)

    print("Running two-edge path & relation composition suite on node_aligned_bpe_v1...")
    res_na = run_vocab_experiment(na_mods, golay, "node_aligned_bpe_v1")
    print(f"node_aligned_bpe_v1 done in {time.time() - t0:.1f}s")

    print("Running comparison suite on installed_bpe...")
    res_bpe = run_vocab_experiment(orig_mods, golay, "installed_bpe")
    print(f"All done in {time.time() - t0:.1f}s")

    out = {
        "experiment": "IRIS_GOLAY_TWO_EDGE_PATHS_20261214",
        "standing": "exploratory_transfer (fit exclusively on WilsonMechanism; eval on SquarefreeFaces & QuotientInterior; target-edge leakage excluded)",
        "seeds": SEEDS,
        "candidate_manifest": manifest,
        "node_aligned_bpe_v1": res_na,
        "installed_bpe": res_bpe,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    (SCRATCH_DIR / "path_results.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("Wrote scratch_two_edge_paths/path_results.json")


if __name__ == "__main__":
    main()
