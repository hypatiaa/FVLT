"""Clean, side-effect-free library for Lean DAG extraction, Golay G24 + MOG, and structural map fitting.

All functions operate read-only on inputs in the experiment folder.
"""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import random
import zlib

BASE_DIR = Path(__file__).resolve().parent
BENCH_DIR = BASE_DIR / "inputs"
MODULES = ["WilsonMechanism", "SquarefreeFaces", "QuotientInterior"]

TOKEN_HEADER = b"TOKS\x01"
LDAG_HEADER = b"LDAG\x01"
N_VOCAB = 4096

TAG_NAMES = {
    0: "bvar",
    1: "fvar",
    2: "mvar",
    3: "sort",
    4: "const",
    5: "app",
    6: "lam",
    7: "forallE",
    8: "letE",
    9: "lit",
    10: "mdata",
    11: "proj",
}

# Route A -> Route B (bridge MOG 4x6) coordinate permutation from golay_door_1_v0_2.py
# In Route B MOG, index 4*j + r is row r (0..3) of column j (0..5).
PI_AB_BRIDGE = [
    0, 1, 2, 5, 23, 14, 21, 13, 15, 22, 10, 19,
    3, 17, 8, 6, 11, 16, 4, 7, 12, 20, 18, 9,
]


# ---------------------------------------------------------------------------
# Golay G24 (Door 1 v0.2 Route A, low bit first) — extracted from golay.py
# ---------------------------------------------------------------------------

def build_golay():
    rows = [2047] + [
        2048 + sum(1 << j for j in range(11) if (j - i) % 11 in {0, 1, 3, 4, 5, 9})
        for i in range(11)
    ]
    par = [0]
    for r in rows:
        par.extend([x ^ r for x in par])

    def encode(x):
        return x | (par[x] << 12)

    def syndrome(y):
        return (y >> 12) ^ par[y & 4095]

    def errors(n):
        for c in combinations(range(24), n):
            yield sum(1 << i for i in c)

    weights = [encode(i).bit_count() for i in range(N_VOCAB)]
    assert Counter(weights) == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}

    syn_table = {syndrome(e): e for n in range(4) for e in errors(n)}
    assert len(syn_table) == 2325

    def recover(y):
        s = syndrome(y)
        if s not in syn_table:
            return None
        return (y ^ syn_table[s]) & 4095

    # Precompute MOG column weights for all 4096 codewords under PI_AB_BRIDGE
    # word_B[idx] = word_A[PI_AB_BRIDGE[idx]]
    mog_col_support = []
    mog_heavy_cols = []
    for i in range(N_VOCAB):
        cw = encode(i)
        col_wts = [
            sum((cw >> PI_AB_BRIDGE[4 * j + r]) & 1 for r in range(4))
            for j in range(6)
        ]
        mog_col_support.append(sum(1 for w in col_wts if w > 0))
        mog_heavy_cols.append(sum(1 for w in col_wts if w >= 2))

    return {
        "par": par,
        "encode": encode,
        "syndrome": syndrome,
        "errors": errors,
        "recover": recover,
        "weights": weights,
        "mog_col_support": mog_col_support,
        "mog_heavy_cols": mog_heavy_cols,
    }


# ---------------------------------------------------------------------------
# Tokenizer & lossless LDAG\x01 + ExprVectorV2 parser with exact byte spans
# ---------------------------------------------------------------------------

def load_vocab(bench_dir=BENCH_DIR):
    tok_data = json.loads((bench_dir / "dag-tokenizer.json").read_text(encoding="utf-8"))
    vocab = tok_data["model"]["vocab"]
    assert len(vocab) == N_VOCAB
    id_to_token = {tid: tok for tok, tid in vocab.items()}
    id_to_bytes = {tid: bytes(ord(c) - 0xE000 for c in tok) for tid, tok in id_to_token.items()}
    return vocab, id_to_token, id_to_bytes


def get_nat(buf, pos):
    val = 0
    shift = 0
    while True:
        b = buf[pos]
        pos += 1
        val |= (b & 127) << shift
        if b < 128:
            return val, pos
        shift += 7


def put_nat(out, value):
    while value >= 128:
        out.append((value & 127) | 128)
        value >>= 7
    out.append(value)


def pack_ids(ids, width=12):
    out = bytearray(TOKEN_HEADER)
    put_nat(out, width)
    put_nat(out, len(ids))
    buf_val = 0
    pending = 0
    for tid in ids:
        buf_val |= tid << pending
        pending += width
        while pending >= 8:
            out.append(buf_val & 255)
            buf_val >>= 8
            pending -= 8
    if pending:
        out.append(buf_val)
    return bytes(out)


def unpack_ids(payload):
    assert payload[:5] == TOKEN_HEADER
    pos = 5
    width, pos = get_nat(payload, pos)
    length, pos = get_nat(payload, pos)
    buf_val = 0
    pending = 0
    ids = []
    mask = (1 << width) - 1
    for _ in range(length):
        while pending < width:
            buf_val |= payload[pos] << pending
            pos += 1
            pending += 8
        ids.append(buf_val & mask)
        buf_val >>= width
        pending -= width
    assert buf_val == 0 and pos == len(payload)
    return width, ids


def get_zigzag_vec_with_spans(buf, pos):
    size, pos = get_nat(buf, pos)
    if size == 0:
        return None, pos
    entries = []
    for _ in range(size - 1):
        s = pos
        v, pos = get_nat(buf, pos)
        iv = v // 2 if (v & 1) == 0 else -(v // 2) - 1
        entries.append((iv, s, pos))
    return entries, pos


def parse_ldag_with_spans(buf):
    assert buf[:5] == LDAG_HEADER
    pos = 5
    n_rec, pos = get_nat(buf, pos)
    records = []
    for idx in range(n_rec):
        rec_start = pos
        mlen, pos = get_nat(buf, pos)
        meta_start = pos
        meta_raw = buf[pos : pos + mlen]
        pos += mlen
        meta = json.loads(meta_raw.decode("utf-8"))
        tvec, pos = get_zigzag_vec_with_spans(buf, pos)
        vvec, pos = get_zigzag_vec_with_spans(buf, pos)
        records.append({
            "decl_idx": idx,
            "byte_span": (rec_start, pos),
            "meta_span": (meta_start, meta_start + mlen),
            "meta": meta,
            "name_str": ".".join(str(seg[1]) for seg in meta["name"]),
            "type_entries": tvec,
            "value_entries": vvec,
        })
    assert pos == len(buf)
    return records


def fmt_name(n):
    if n is None:
        return "<anon>"
    parts = []
    cur = n
    while cur is not None:
        _, parent, val = cur
        parts.append(str(val))
        cur = parent
    return ".".join(reversed(parts))


def parse_expr_v2(entries):
    n = len(entries)
    pos = 0

    def get_int():
        nonlocal pos
        v = entries[pos][0]
        pos += 1
        return v

    def get_nat_e():
        v = get_int()
        assert v >= 0
        return v

    def get_bool():
        v = get_nat_e()
        assert v in (0, 1)
        return bool(v)

    def get_list(fn):
        cnt = get_nat_e()
        return [fn() for _ in range(cnt)]

    def get_string():
        return "".join(chr(c) for c in get_list(get_nat_e))

    def get_name():
        t = get_nat_e()
        if t == 0:
            return None
        if t == 1:
            return ("str", get_name(), get_string())
        if t == 2:
            return ("num", get_name(), get_nat_e())
        raise ValueError(f"bad name tag {t}")

    def get_level():
        t = get_nat_e()
        if t == 0:
            return ("zero",)
        if t == 1:
            return ("succ", get_level())
        if t == 2:
            return ("max", get_level(), get_level())
        if t == 3:
            return ("imax", get_level(), get_level())
        if t == 4:
            return ("param", get_name())
        if t == 5:
            return ("mvar", get_name())
        raise ValueError(f"bad level tag {t}")

    def get_binder():
        t = get_nat_e()
        assert t in (0, 1, 2, 3)
        return t

    def get_literal():
        t = get_nat_e()
        if t == 0:
            return ("nat", get_nat_e())
        if t == 1:
            return ("str", get_string())
        raise ValueError(f"bad lit tag {t}")

    def get_substring():
        return (get_string(), get_nat_e(), get_nat_e())

    def get_source_info():
        t = get_nat_e()
        if t == 0:
            return ("none",)
        if t == 1:
            return ("orig", get_substring(), get_nat_e(), get_substring(), get_nat_e())
        if t == 2:
            return ("synth", get_nat_e(), get_nat_e(), get_bool())
        raise ValueError(f"bad source info {t}")

    def get_preresolved():
        t = get_nat_e()
        if t == 0:
            return ("ns", get_name())
        if t == 1:
            return ("decl", get_name(), get_list(get_string))
        raise ValueError(f"bad preresolved {t}")

    def get_syntax():
        t = get_nat_e()
        if t == 0:
            return ("missing",)
        if t == 1:
            return ("node", get_source_info(), get_name(), get_list(get_syntax))
        if t == 2:
            return ("atom", get_source_info(), get_string())
        if t == 3:
            return ("ident", get_source_info(), get_substring(), get_name(), get_list(get_preresolved))
        raise ValueError(f"bad syntax {t}")

    def get_dataval():
        t = get_nat_e()
        if t == 0:
            return get_string()
        if t == 1:
            return get_bool()
        if t == 2:
            return get_name()
        if t == 3:
            return get_nat_e()
        if t == 4:
            return get_int()
        if t == 5:
            return get_syntax()
        raise ValueError(f"bad dataval {t}")

    def get_metadata():
        return get_list(lambda: (get_name(), get_dataval()))

    ver = get_nat_e()
    assert ver == 2
    node_count = get_nat_e()
    assert node_count >= 1
    nodes = []
    for nid in range(node_count):
        tag_byte_start = entries[pos][1]
        tag_byte_end = entries[pos][2]
        tag = get_nat_e()
        info = {
            "id": nid,
            "tag": tag,
            "tag_name": TAG_NAMES[tag],
            "tag_span": (tag_byte_start, tag_byte_end),
            "children": [],
        }
        if tag == 0:
            info["bvar_idx"] = get_nat_e()
        elif tag in (1, 2):
            info["name"] = fmt_name(get_name())
        elif tag == 3:
            info["level"] = get_level()
        elif tag == 4:
            info["name"] = fmt_name(get_name())
            info["levels"] = get_list(get_level)
        elif tag == 5:
            fn_id = get_nat_e()
            arg_id = get_nat_e()
            assert fn_id < nid and arg_id < nid
            info["fn"] = fn_id
            info["arg"] = arg_id
            info["children"] = [fn_id, arg_id]
        elif tag in (6, 7):
            info["binder_name"] = fmt_name(get_name())
            ty_id = get_nat_e()
            body_id = get_nat_e()
            binfo = get_binder()
            assert ty_id < nid and body_id < nid
            info["type"] = ty_id
            info["body"] = body_id
            info["binder_info"] = binfo
            info["children"] = [ty_id, body_id]
        elif tag == 8:
            info["binder_name"] = fmt_name(get_name())
            ty_id = get_nat_e()
            val_id = get_nat_e()
            body_id = get_nat_e()
            nondep = get_bool()
            assert ty_id < nid and val_id < nid and body_id < nid
            info["type"] = ty_id
            info["val"] = val_id
            info["body"] = body_id
            info["nondep"] = nondep
            info["children"] = [ty_id, val_id, body_id]
        elif tag == 9:
            info["lit"] = get_literal()
        elif tag == 10:
            info["mdata"] = get_metadata()
            body_id = get_nat_e()
            assert body_id < nid
            info["body"] = body_id
            info["children"] = [body_id]
        elif tag == 11:
            info["struct_name"] = fmt_name(get_name())
            info["proj_idx"] = get_nat_e()
            body_id = get_nat_e()
            assert body_id < nid
            info["body"] = body_id
            info["children"] = [body_id]
        else:
            raise ValueError(f"unknown tag {tag}")
        info["node_span"] = (tag_byte_start, entries[pos - 1][2])
        nodes.append(info)
    root_id = get_nat_e()
    assert root_id < node_count
    assert pos == n
    return nodes, root_id


def load_module(mod_name, id_to_bytes, bench_dir=BENCH_DIR):
    comp = (bench_dir / "dag-packed" / f"{mod_name}.dtk.zlib").read_bytes()
    raw_tok_archive = zlib.decompress(comp)
    width, tids = unpack_ids(raw_tok_archive)
    assert width == 12
    assert pack_ids(tids, 12) == raw_tok_archive
    raw_bytes = b"".join(id_to_bytes[t] for t in tids)

    tok_spans = []
    byte_to_tok = []
    cur = 0
    for tpos, tid in enumerate(tids):
        blen = len(id_to_bytes[tid])
        tok_spans.append((tpos, tid, cur, cur + blen))
        byte_to_tok.extend([tpos] * blen)
        cur += blen
    assert cur == len(raw_bytes)

    recs = parse_ldag_with_spans(raw_bytes)
    # Verify exact match with jsonl
    jsonl_recs = [
        json.loads(line)
        for line in (bench_dir / "nucleus/packets" / f"{mod_name}.jsonl").read_bytes().splitlines()
        if line.strip()
    ]
    assert len(recs) == len(jsonl_recs)
    for r_p, r_j in zip(recs, jsonl_recs):
        assert r_j["format"] == "lean-decl-vector/2"
        assert r_p["meta"]["name"] == r_j["name"]
        assert r_p["meta"]["universeParameters"] == r_j["universeParameters"]
        assert r_p["meta"]["kind"] == r_j["kind"]
        t_dec = None if r_p["type_entries"] is None else [str(x[0]) for x in r_p["type_entries"]]
        v_dec = None if r_p["value_entries"] is None else [str(x[0]) for x in r_p["value_entries"]]
        assert t_dec == r_j["type"]
        assert v_dec == r_j["value"]

    for r in recs:
        r["type_dag"] = parse_expr_v2(r["type_entries"]) if r["type_entries"] is not None else None
        r["value_dag"] = parse_expr_v2(r["value_entries"]) if r["value_entries"] is not None else None

    return {
        "name": mod_name,
        "tids": tids,
        "raw_tok_archive": raw_tok_archive,
        "raw_bytes": raw_bytes,
        "tok_spans": tok_spans,
        "byte_to_tok": byte_to_tok,
        "records": recs,
    }


def extract_relations(mod_data):
    """Extract all structural relations and adjacency, tracking coverage, boundary crossings, and self-pairs."""
    tids = mod_data["tids"]
    tok_spans = mod_data["tok_spans"]
    byte_to_tok = mod_data["byte_to_tok"]
    recs = mod_data["records"]

    def rep_tid_and_boundary(node):
        b0, b1 = node["tag_span"]
        tpos = byte_to_tok[b0]
        _, tid, ts, te = tok_spans[tpos]
        # tag_span is 1 byte for tags 0..11; record whether covering token extends before/after tag byte
        crosses_tag_tok = (ts < b0) or (te > b1)
        nb0, nb1 = node["node_span"]
        tpos_end = byte_to_tok[nb1 - 1]
        _, _, ts_end, te_end = tok_spans[tpos_end]
        crosses_node_boundary = (ts < nb0) or (te_end > nb1)
        return tid, tpos, crosses_tag_tok, crosses_node_boundary

    # Containers: each stores directed_raw_edges (u_tid, v_tid, weight) or Counters of unordered non-self pairs
    rels = {
        "app_dag": Counter(),
        "app_expanded": Counter(),
        "binder_dag": Counter(),
        "binder_expanded": Counter(),
        "type_proof_root": Counter(),
        "decl_prereq": Counter(),
        "adjacency": Counter(),
    }
    directed_lists = {
        "app_dag": [],
        "binder_dag": [],
        "type_proof_root": [],
        "decl_prereq": [],
    }
    diagnostics = {
        "app_dag": {"total_edges": 0, "self_pairs": 0, "same_tok_pos": 0, "fn_crosses_tag_tok": 0, "arg_crosses_tag_tok": 0, "fn_crosses_node_bdy": 0, "arg_crosses_node_bdy": 0, "missing_coverage": 0},
        "app_expanded": {"total_weight": 0, "self_weight": 0},
        "binder_dag": {"total_edges": 0, "self_pairs": 0, "same_tok_pos": 0, "by_kind": Counter(), "shared_bvar_multi_binder_nodes": 0, "dangling_bvars": 0, "binder_crosses_tag_tok": 0, "bvar_crosses_tag_tok": 0, "missing_coverage": 0},
        "binder_expanded": {"total_weight": 0, "self_weight": 0},
        "type_proof_root": {"total_decls": len(recs), "supported_decls": 0, "unsupported_no_value": 0, "self_pairs": 0, "by_kind": Counter()},
        "decl_prereq": {"in_module_const_nodes": 0, "external_const_nodes_unsupported": 0, "self_pairs": 0},
        "ctor_elim": {"constructors": 0, "recursors": 0, "explicit_metadata_links": 0, "stem_matched_pairs": 0},
        "adjacency": {"total_transitions": max(0, len(tids) - 1), "self_pairs": 0},
    }

    # Adjacency
    for x, y in zip(tids, tids[1:]):
        if x == y:
            diagnostics["adjacency"]["self_pairs"] += 1
        else:
            rels["adjacency"][(min(x, y), max(x, y))] += 1

    name_to_decl = {r["name_str"]: r for r in recs}

    # Constructor / recursor audit
    ctors = [r for r in recs if r["meta"]["kind"] == "constructor"]
    recs_elim = [r for r in recs if r["meta"]["kind"] == "recursor"]
    diagnostics["ctor_elim"]["constructors"] = len(ctors)
    diagnostics["ctor_elim"]["recursors"] = len(recs_elim)
    ctor_stems = {r["name_str"].rsplit(".", 1)[0] for r in ctors if "." in r["name_str"]}
    rec_stems = {r["name_str"].rsplit(".", 1)[0] for r in recs_elim if "." in r["name_str"]}
    diagnostics["ctor_elim"]["stem_matched_pairs"] = len(ctor_stems & rec_stems)

    for r in recs:
        # Type -> proof/value root
        if r["type_dag"] is not None and r["value_dag"] is not None:
            diagnostics["type_proof_root"]["supported_decls"] += 1
            diagnostics["type_proof_root"]["by_kind"][r["meta"]["kind"]] += 1
            t_nodes, t_root = r["type_dag"]
            v_nodes, v_root = r["value_dag"]
            u, _, _, _ = rep_tid_and_boundary(t_nodes[t_root])
            v, _, _, _ = rep_tid_and_boundary(v_nodes[v_root])
            directed_lists["type_proof_root"].append((u, v))
            if u == v:
                diagnostics["type_proof_root"]["self_pairs"] += 1
            else:
                rels["type_proof_root"][(min(u, v), max(u, v))] += 1
        else:
            diagnostics["type_proof_root"]["unsupported_no_value"] += 1

        for slot in ("type_dag", "value_dag"):
            if r[slot] is None:
                continue
            nodes, root_id = r[slot]
            n_nodes = len(nodes)

            # Tree multiplicity from root (top-down in reverse topo order)
            mult = [0] * n_nodes
            mult[root_id] = 1
            for nid in range(n_nodes - 1, -1, -1):
                m = mult[nid]
                if m == 0:
                    continue
                for c in nodes[nid]["children"]:
                    mult[c] += m

            # Precompute representative token IDs for all nodes
            reps = [rep_tid_and_boundary(nd) for nd in nodes]

            # 1. App fn -> arg, and 4. in-module const -> prereq
            for nid, nd in enumerate(nodes):
                tag = nd["tag"]
                if tag == 5:
                    fn_tid, fn_tpos, fn_ct, fn_cn = reps[nd["fn"]]
                    arg_tid, arg_tpos, arg_ct, arg_cn = reps[nd["arg"]]
                    m = mult[nid]
                    diagnostics["app_dag"]["total_edges"] += 1
                    diagnostics["app_dag"]["fn_crosses_tag_tok"] += int(fn_ct)
                    diagnostics["app_dag"]["arg_crosses_tag_tok"] += int(arg_ct)
                    diagnostics["app_dag"]["fn_crosses_node_bdy"] += int(fn_cn)
                    diagnostics["app_dag"]["arg_crosses_node_bdy"] += int(arg_cn)
                    diagnostics["app_expanded"]["total_weight"] += m
                    directed_lists["app_dag"].append((fn_tid, arg_tid))
                    if fn_tpos == arg_tpos:
                        diagnostics["app_dag"]["same_tok_pos"] += 1
                    if fn_tid == arg_tid:
                        diagnostics["app_dag"]["self_pairs"] += 1
                        diagnostics["app_expanded"]["self_weight"] += m
                    else:
                        pair = (min(fn_tid, arg_tid), max(fn_tid, arg_tid))
                        rels["app_dag"][pair] += 1
                        rels["app_expanded"][pair] += m
                elif tag == 4:
                    tgt_name = nd["name"]
                    if tgt_name in name_to_decl:
                        diagnostics["decl_prereq"]["in_module_const_nodes"] += 1
                        prereq_decl = name_to_decl[tgt_name]
                        pt_nodes, pt_root = prereq_decl["type_dag"]
                        u = reps[nid][0]
                        v = rep_tid_and_boundary(pt_nodes[pt_root])[0]
                        directed_lists["decl_prereq"].append((u, v))
                        if u == v:
                            diagnostics["decl_prereq"]["self_pairs"] += 1
                        else:
                            rels["decl_prereq"][(min(u, v), max(u, v))] += 1
                    else:
                        diagnostics["decl_prereq"]["external_const_nodes_unsupported"] += 1

            # 2. Binder -> bound bvar (exact bottom-up de Bruijn scope; handles sharing & shadowing)
            open_bvars = [None] * n_nodes  # free_k -> {bvar_nid: count_in_subtree}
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
                    b_tid, b_tpos, b_ct, _ = reps[nid]
                    m_binder = mult[nid]
                    for k, mp in open_bvars[nd["body"]].items():
                        if k == 0:
                            for bn, cnt in mp.items():
                                bvar_binders.setdefault(bn, set()).add(nid)
                                v_tid, v_tpos, v_ct, _ = reps[bn]
                                exp_w = m_binder * cnt
                                diagnostics["binder_dag"]["total_edges"] += 1
                                diagnostics["binder_dag"]["by_kind"][nd["tag_name"]] += 1
                                diagnostics["binder_dag"]["binder_crosses_tag_tok"] += int(b_ct)
                                diagnostics["binder_dag"]["bvar_crosses_tag_tok"] += int(v_ct)
                                diagnostics["binder_expanded"]["total_weight"] += exp_w
                                directed_lists["binder_dag"].append((b_tid, v_tid))
                                if b_tpos == v_tpos:
                                    diagnostics["binder_dag"]["same_tok_pos"] += 1
                                if b_tid == v_tid:
                                    diagnostics["binder_dag"]["self_pairs"] += 1
                                    diagnostics["binder_expanded"]["self_weight"] += exp_w
                                else:
                                    pair = (min(b_tid, v_tid), max(b_tid, v_tid))
                                    rels["binder_dag"][pair] += 1
                                    rels["binder_expanded"][pair] += exp_w
                        else:
                            dk = d.setdefault(k - 1, {})
                            for bn, cnt in mp.items():
                                dk[bn] = dk.get(bn, 0) + cnt
                    open_bvars[nid] = d
                elif tag in (10, 11):
                    open_bvars[nid] = open_bvars[nd["body"]]
                else:
                    open_bvars[nid] = {}

            if open_bvars[root_id]:
                diagnostics["binder_dag"]["dangling_bvars"] += len(open_bvars[root_id])
            for bn, bset in bvar_binders.items():
                if len(bset) > 1:
                    diagnostics["binder_dag"]["shared_bvar_multi_binder_nodes"] += 1

    # Convert Counters in diagnostics to plain dicts
    diagnostics["binder_dag"]["by_kind"] = dict(diagnostics["binder_dag"]["by_kind"])
    diagnostics["type_proof_root"]["by_kind"] = dict(diagnostics["type_proof_root"]["by_kind"])

    return rels, directed_lists, diagnostics


# ---------------------------------------------------------------------------
# Bijective 4096-ID greedy assignment (same budget as geometry.py) & scoring
# ---------------------------------------------------------------------------

def fit_golay_map(edges, weights, seed, sample_size=64):
    """Exact same greedy bijective 4096-ID assignment budget as SERENA_WIRE_20261214/geometry.py."""
    rng = random.Random(seed)
    adj = [{} for _ in range(N_VOCAB)]
    for (x, y), n in edges.items():
        if x == y:
            continue
        adj[x][y] = adj[x].get(y, 0) + n
        adj[y][x] = adj[y].get(x, 0) + n
    order = sorted(range(N_VOCAB), key=lambda x: (-sum(adj[x].values()), x))
    free = list(range(N_VOCAB))
    rng.shuffle(free)
    f = [None] * N_VOCAB
    for x in order:
        neighbors = [(f[y], n) for y, n in adj[x].items() if f[y] is not None]
        if not neighbors:
            k = rng.randrange(len(free))
        else:
            cand_indices = rng.sample(range(len(free)), min(sample_size, len(free)))
            k = min(
                cand_indices,
                key=lambda idx: sum(weights[free[idx] ^ a] * n for a, n in neighbors),
            )
        f[x] = free[k]
        free[k] = free[-1]
        free.pop()
    assert sorted(f) == list(range(N_VOCAB))
    return f


def shuffle_edges_preserving_marginals(directed_edge_list, seed):
    """Shuffle right-hand endpoints of directed edges to preserve exact left & right token marginals."""
    rng = random.Random(seed)
    lefts = [u for u, _ in directed_edge_list]
    rights = [v for _, v in directed_edge_list]
    rng.shuffle(rights)
    edges = Counter()
    self_loops = 0
    for u, v in zip(lefts, rights):
        if u == v:
            self_loops += 1
        else:
            edges[(min(u, v), max(u, v))] += 1
    return edges, self_loops


def score_edges(edges, perm, golay):
    """Score unordered non-self edge Counter both frequency-weighted and unique, plus MOG 6-column stats."""
    if not edges:
        return None
    weights = golay["weights"]
    mog_sup = golay["mog_col_support"]
    mog_heavy = golay["mog_heavy_cols"]

    w_hist = Counter()
    u_hist = Counter()
    w_mog_sup = 0
    u_mog_sup = 0
    w_mog_heavy = 0
    u_mog_heavy = 0
    w_oct_le4 = 0
    u_oct_le4 = 0
    w_oct = 0
    u_oct = 0

    for (x, y), n in edges.items():
        if x == y:
            continue
        diff = perm[x] ^ perm[y]
        d = weights[diff]
        ks = mog_sup[diff]
        kh = mog_heavy[diff]

        w_hist[d] += n
        u_hist[d] += 1
        w_mog_sup += ks * n
        u_mog_sup += ks
        w_mog_heavy += kh * n
        u_mog_heavy += kh
        if d == 8:
            w_oct += n
            u_oct += 1
            if ks <= 4:
                w_oct_le4 += n
                u_oct_le4 += 1

    w_cnt = sum(w_hist.values())
    u_cnt = sum(u_hist.values())
    if w_cnt == 0 or u_cnt == 0:
        return None

    return {
        "weighted": {
            "count": w_cnt,
            "mean": sum(d * v for d, v in w_hist.items()) / w_cnt,
            "octad": w_hist[8] / w_cnt,
            "mog_mean_active_cols": w_mog_sup / w_cnt,
            "mog_mean_heavy_cols": w_mog_heavy / w_cnt,
            "mog_octad_le4_cols_frac": (w_oct_le4 / w_oct) if w_oct else None,
        },
        "unique": {
            "count": u_cnt,
            "mean": sum(d * v for d, v in u_hist.items()) / u_cnt,
            "octad": u_hist[8] / u_cnt,
            "mog_mean_active_cols": u_mog_sup / u_cnt,
            "mog_mean_heavy_cols": u_mog_heavy / u_cnt,
            "mog_octad_le4_cols_frac": (u_oct_le4 / u_oct) if u_oct else None,
        },
    }
