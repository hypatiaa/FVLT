"""Deterministic lossless verifier & Lean-Vector-to-Natural-Language translator (v0.2).

Supports both `lean-decl-vector/1` (ExprVector v1 tree) and `lean-decl-vector/2`
(ExprVector v2 topological DAG), unfolds internal compiler/proof helpers (`._f`,
`.match_*`, `._proof_*`, `._unary`, `._cstage`) across closure bundles, assigns
deterministic step IDs (`S1`, `S1.1`, ...), and emits Markdown, plain text, JSON
Proof IR (`lean-vector-proof-ir/0.2`), or grounded LLM exposition packs
(`lean-vector-llm-pack/0.2`).
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import sys
from typing import Any

from .expr_vector_codec import (
    CodecError,
    DeclPacket,
    DecodedDecl,
    Expr,
    Level,
    Name,
    decode_expr,
    decode_packet,
    dump_packet,
    encode_expr_v1,
    encode_expr_v2,
    extract_references,
    load_packets_from_path,
)
from .verify_exposition import canonical_exposition


AUX_MARKERS = ("._f", "._proof_", ".match_", "._unary", "._cstage")


def is_helper_name(name_str: str) -> bool:
    return name_str.startswith("_private.") or any(m in name_str for m in AUX_MARKERS)


def clean_stem(name: Name) -> str:
    raw = name.to_display()
    if raw == "[anonymous]":
        return "_"
    if "._@" in raw:
        stem = raw.split("._@", 1)[0]
        return stem or "_"
    return raw


def allocate_binder_name(raw_name: Name, env_names: list[str], fallback: str = "x") -> str:
    stem = clean_stem(raw_name)
    if stem == "_":
        stem = fallback
    if "." in stem and not stem.startswith("_"):
        stem = stem.rsplit(".", 1)[-1]
    candidate = stem
    suffix = 1
    while candidate in env_names:
        candidate = f"{stem}_{suffix}"
        suffix += 1
    return candidate


def bvar_occurs(expr: Expr, target: int) -> bool:
    k = expr.kind
    a = expr.args
    if k == "bvar":
        return a[0] == target
    if k == "app":
        return bvar_occurs(a[0], target) or bvar_occurs(a[1], target)
    if k in ("lam", "forallE"):
        return bvar_occurs(a[1], target) or bvar_occurs(a[2], target + 1)
    if k == "letE":
        return (
            bvar_occurs(a[1], target)
            or bvar_occurs(a[2], target)
            or bvar_occurs(a[3], target + 1)
        )
    if k == "mdata":
        return bvar_occurs(a[1], target)
    if k == "proj":
        return bvar_occurs(a[2], target)
    return False


def unwrap_mdata(expr: Expr) -> Expr:
    while expr.kind == "mdata":
        expr = expr.args[1]
    return expr


def decompose_app(expr: Expr) -> tuple[Expr, list[Expr]]:
    args: list[Expr] = []
    cur = unwrap_mdata(expr)
    while cur.kind == "app":
        args.append(cur.args[1])
        cur = unwrap_mdata(cur.args[0])
    args.reverse()
    return cur, args


def format_level(lvl: Level) -> str:
    if lvl.kind == "zero":
        return "0"
    if lvl.kind == "succ":
        inner = lvl.args[0]
        depth = 1
        while inner.kind == "succ":
            depth += 1
            inner = inner.args[0]
        if inner.kind == "zero":
            return str(depth)
        return f"{format_level(inner)} + {depth}"
    if lvl.kind in ("max", "imax"):
        return f"{lvl.kind}({format_level(lvl.args[0])}, {format_level(lvl.args[1])})"
    if lvl.kind in ("param", "mvar"):
        return clean_stem(lvl.args[0])
    return repr(lvl)


def _wrap_if(text: str, need: bool) -> str:
    if not need:
        return text
    if (text.startswith("(") and text.endswith(")")) or " " not in text:
        return text
    return f"({text})"


def _is_infix_like(text: str) -> bool:
    for op in (" = ", " ≠ ", " ∧ ", " ∨ ", " ↔ ", " → ", " ≤ ", " < ", " + ", " - ", " * ", " / "):
        if op in text:
            return True
    return False


def render_expr(expr: Expr, env_names: list[str], prec: int = 0) -> str:
    """Render a Lean Expr deterministically using lexical binder names."""
    expr = unwrap_mdata(expr)
    k = expr.kind
    a = expr.args

    if k == "bvar":
        idx = a[0]
        if 0 <= idx < len(env_names):
            return env_names[-1 - idx]
        return f"#{idx}"
    if k == "fvar":
        return clean_stem(a[0])
    if k == "mvar":
        return f"?{clean_stem(a[0])}"
    if k == "sort":
        lvl = a[0]
        if lvl.kind == "zero":
            return "Prop"
        if lvl.kind == "succ" and lvl.args[0].kind == "zero":
            return "Type"
        return f"Sort {format_level(lvl)}"
    if k == "lit":
        lit = a[0]
        if lit.kind == "natVal":
            return str(lit.value)
        return json.dumps(str(lit.value), ensure_ascii=False)
    if k == "const":
        cname = a[0].to_display()
        if cname == "Nat.zero":
            return "0"
        return cname
    if k == "proj":
        owner, field, body = a
        base = render_expr(body, env_names, prec=90)
        return f"{_wrap_if(base, _is_infix_like(base))}.{field + 1}"

    if k == "app":
        head, args = decompose_app(expr)
        if head.kind == "const":
            cname = head.args[0].to_display()

            if cname == "OfNat.ofNat" and len(args) == 3:
                lit_e = unwrap_mdata(args[1])
                if lit_e.kind == "lit" and lit_e.args[0].kind == "natVal":
                    return str(lit_e.args[0].value)

            if cname == "Nat.succ" and len(args) == 1:
                inner = render_expr(args[0], env_names, prec=50)
                return _wrap_if(f"{inner} + 1", prec > 50)

            if cname == "id" and len(args) == 2:
                return render_expr(args[1], env_names, prec=prec)

            if cname == "Eq" and len(args) == 3:
                lhs = render_expr(args[1], env_names, prec=40)
                rhs = render_expr(args[2], env_names, prec=40)
                return _wrap_if(f"{lhs} = {rhs}", prec > 35)
            if cname == "Ne" and len(args) == 3:
                lhs = render_expr(args[1], env_names, prec=40)
                rhs = render_expr(args[2], env_names, prec=40)
                return _wrap_if(f"{lhs} ≠ {rhs}", prec > 35)
            if cname == "LE.le" and len(args) == 4:
                lhs = render_expr(args[2], env_names, prec=40)
                rhs = render_expr(args[3], env_names, prec=40)
                return _wrap_if(f"{lhs} ≤ {rhs}", prec > 35)
            if cname == "LT.lt" and len(args) == 4:
                lhs = render_expr(args[2], env_names, prec=40)
                rhs = render_expr(args[3], env_names, prec=40)
                return _wrap_if(f"{lhs} < {rhs}", prec > 35)

            if cname == "And" and len(args) == 2:
                lhs = render_expr(args[0], env_names, prec=32)
                rhs = render_expr(args[1], env_names, prec=31)
                return _wrap_if(f"{lhs} ∧ {rhs}", prec > 30)
            if cname == "Or" and len(args) == 2:
                lhs = render_expr(args[0], env_names, prec=27)
                rhs = render_expr(args[1], env_names, prec=26)
                return _wrap_if(f"{lhs} ∨ {rhs}", prec > 25)
            if cname == "Iff" and len(args) == 2:
                lhs = render_expr(args[0], env_names, prec=22)
                rhs = render_expr(args[1], env_names, prec=22)
                return _wrap_if(f"{lhs} ↔ {rhs}", prec > 20)
            if cname == "Not" and len(args) == 1:
                inner = render_expr(args[0], env_names, prec=45)
                return _wrap_if(f"¬{inner}", prec > 45)
            if cname == "Exists" and len(args) == 2:
                pred = unwrap_mdata(args[1])
                if pred.kind == "lam":
                    vname = allocate_binder_name(pred.args[0], env_names)
                    dom = render_expr(pred.args[1], env_names, prec=0)
                    body = render_expr(pred.args[2], env_names + [vname], prec=0)
                    return _wrap_if(f"∃ {vname} : {dom}, {body}", prec > 15)

            het_ops = {
                "HAdd.hAdd": ("+", 55),
                "HSub.hSub": ("-", 55),
                "HMul.hMul": ("*", 65),
                "HDiv.hDiv": ("/", 65),
                "HMod.hMod": ("%", 65),
            }
            if cname in het_ops and len(args) == 6:
                sym, op_prec = het_ops[cname]
                lhs = render_expr(args[4], env_names, prec=op_prec)
                rhs = render_expr(args[5], env_names, prec=op_prec + 1)
                return _wrap_if(f"{lhs} {sym} {rhs}", prec > op_prec)

            nat_ops = {
                "Nat.add": ("+", 55),
                "Nat.sub": ("-", 55),
                "Nat.mul": ("*", 65),
                "Nat.div": ("/", 65),
                "Nat.mod": ("%", 65),
            }
            if cname in nat_ops and len(args) == 2:
                sym, op_prec = nat_ops[cname]
                lhs = render_expr(args[0], env_names, prec=op_prec)
                rhs = render_expr(args[1], env_names, prec=op_prec + 1)
                return _wrap_if(f"{lhs} {sym} {rhs}", prec > op_prec)

            if cname in ("rfl", "Eq.refl") and len(args) == 2:
                witness = render_expr(args[1], env_names, prec=80)
                return f"rfl({witness})"

            if cname == "Eq.symm" and len(args) == 4:
                prf = render_expr(args[3], env_names, prec=80)
                return f"symm({prf})"

            if cname == "congrArg" and len(args) == 6:
                lhs = render_expr(args[2], env_names, prec=0)
                rhs = render_expr(args[3], env_names, prec=0)
                fn_s = render_expr(args[4], env_names, prec=80)
                prf = render_expr(args[5], env_names, prec=80)
                return _wrap_if(f"congrArg({fn_s}, {prf} : {lhs} = {rhs})", prec > 85)

        head_s = render_expr(head, env_names, prec=85)
        arg_ss = [render_expr(arg, env_names, prec=86) for arg in args]
        rendered = " ".join([head_s] + [_wrap_if(s, " " in s) for s in arg_ss])
        return _wrap_if(rendered, prec > 85)

    if k == "forallE":
        raw_name, dom, body, _binfo = a
        if not bvar_occurs(body, 0):
            dom_s = render_expr(dom, env_names, prec=21)
            body_s = render_expr(body, env_names + ["_"], prec=19)
            return _wrap_if(f"{dom_s} → {body_s}", prec > 20)
        vname = allocate_binder_name(raw_name, env_names)
        dom_s = render_expr(dom, env_names, prec=0)
        body_s = render_expr(body, env_names + [vname], prec=0)
        return _wrap_if(f"∀ {vname} : {dom_s}, {body_s}", prec > 15)

    if k == "lam":
        raw_name, dom, body, _binfo = a
        vname = allocate_binder_name(raw_name, env_names)
        dom_s = render_expr(dom, env_names, prec=0)
        body_s = render_expr(body, env_names + [vname], prec=0)
        return _wrap_if(f"fun {vname} : {dom_s} => {body_s}", prec > 15)

    if k == "letE":
        raw_name, _val_type, val_expr, body, _nondep = a
        vname = allocate_binder_name(raw_name, env_names)
        val_s = render_expr(val_expr, env_names, prec=0)
        body_s = render_expr(body, env_names + [vname], prec=0)
        return _wrap_if(f"let {vname} := {val_s}; {body_s}", prec > 15)

    return f"<{k}>"


def _looks_prop_hypothesis(dom: Expr) -> bool:
    d = unwrap_mdata(dom)
    if d.kind == "app":
        head, _ = decompose_app(d)
        if head.kind == "const" and head.args[0].to_display() in (
            "Eq",
            "Ne",
            "And",
            "Or",
            "Iff",
            "Not",
            "Exists",
            "LE.le",
            "LT.lt",
            "Nat.le",
            "Nat.lt",
        ):
            return True
    return d.kind == "forallE"


@dataclass
class ParameterIR:
    name: str
    raw_name: str
    binder: str
    type: str
    is_hypothesis: bool


@dataclass
class ProofStepIR:
    step_id: str
    summary: str
    rule: str | None = None
    children: list["ProofStepIR"] | None = None


@dataclass
class TheoremProofIR:
    format: str
    packet_format: str
    name: str
    kind: str
    universe_parameters: list[str]
    type_coords: int
    value_coords: int | None
    roundtrip_exact: bool
    parameters: list[ParameterIR]
    hypotheses: list[ParameterIR]
    binders: list[ParameterIR]
    conclusion: str
    proof_steps: list[ProofStepIR]
    type_symbols: list[str]
    proof_lemmas: list[str]
    unfolded_helpers: list[str]
    edge_count: int
    sorry_detected: bool
    kernel_receipt: dict[str, Any] | None


def _unpack_type(type_expr: Expr) -> tuple[list[ParameterIR], str]:
    binders: list[ParameterIR] = []
    env_names: list[str] = []
    cur = unwrap_mdata(type_expr)
    hyp_idx = 1

    while cur.kind == "forallE":
        raw_name, dom, body, binfo = cur.args
        dep = bvar_occurs(body, 0)
        dom_s = render_expr(dom, env_names, prec=0)
        raw_disp = raw_name.to_display()
        is_hyp = (not dep) and (binfo == "default") and (
            _looks_prop_hypothesis(dom) or raw_disp.startswith(("h", "H", "x._@", "_@"))
        )
        if is_hyp:
            fallback = f"h{hyp_idx}"
            hyp_idx += 1
        else:
            fallback = "x"
        vname = allocate_binder_name(raw_name, env_names, fallback=fallback)
        entry = ParameterIR(
            name=vname,
            raw_name=raw_disp,
            binder=binfo,
            type=dom_s,
            is_hypothesis=is_hyp,
        )
        binders.append(entry)
        env_names.append(vname)
        cur = unwrap_mdata(body)

    conclusion = render_expr(cur, env_names, prec=0)
    return binders, conclusion


def _contains_match_const(expr: Expr, helper_map: dict[str, DecodedDecl]) -> tuple[str, list[Expr]] | None:
    expr = unwrap_mdata(expr)
    if expr.kind != "app":
        return None
    head, args = decompose_app(expr)
    if head.kind == "const":
        cname = head.args[0].to_display()
        if ".match_" in cname and cname in helper_map:
            return cname, args
    return None


def _peel_lambdas(expr: Expr) -> tuple[list[tuple[Name, Expr]], Expr]:
    cur = unwrap_mdata(expr)
    binders: list[tuple[Name, Expr]] = []
    while cur.kind == "lam":
        binders.append((cur.args[0], cur.args[1]))
        cur = unwrap_mdata(cur.args[2])
    return binders, cur


def _unfold_helper_brecon(
    helper_name: str,
    major_name: str,
    applied_args: list[str],
    outer_env: list[str],
    helper_map: dict[str, DecodedDecl],
    unfolded_used: list[str],
) -> list[ProofStepIR] | None:
    """Unfold Lean 4's `Nat.brecOn` + `._f` + `.match_*` pattern into base and inductive steps."""
    helper = helper_map.get(helper_name)
    if helper is None or helper.value_expr is None:
        return None
    if helper_name not in unfolded_used:
        unfolded_used.append(helper_name)

    h_binders, h_body = _peel_lambdas(helper.value_expr)
    if len(h_binders) < 2:
        return None

    # First binder is recursion variable (matching major_name), second is Nat.below (ih),
    # remaining binders correspond to `applied_args`.
    h_env: list[str] = [major_name, "ih"]
    for idx, (_bn, _bt) in enumerate(h_binders[2:]):
        if idx < len(applied_args):
            h_env.append(applied_args[idx])
        else:
            h_env.append(allocate_binder_name(_bn, h_env, fallback="x"))

    match_hit = _contains_match_const(h_body, helper_map)
    if match_hit is not None:
        match_name, m_args = match_hit
        match_decl = helper_map[match_name]
        if match_name not in unfolded_used:
            unfolded_used.append(match_name)
        # In Lean 4 compiled Nat.match_1_1, the two case lambdas sit right before the final `ih` arg
        # when match takes `(motive, discrs..., branch0, branchSucc, ih)` -> check length >= 3
        if match_decl.value_expr is not None and len(m_args) >= 4:
            branch0 = unwrap_mdata(m_args[-3])
            branch_succ = unwrap_mdata(m_args[-2])
            if branch0.kind == "lam" and branch_succ.kind == "lam":
                case0 = _explain_match_branch(
                    branch0,
                    h_env,
                    f"Base case (`{major_name} = 0`)",
                    skip_below=True,
                    helper_map=helper_map,
                    unfolded_used=unfolded_used,
                )
                case_succ = _explain_match_branch(
                    branch_succ,
                    h_env,
                    f"Inductive step (`{major_name} = succ {major_name}'`)",
                    skip_below=True,
                    helper_map=helper_map,
                    unfolded_used=unfolded_used,
                )
                return [case0, case_succ]

    return _explain_proof_body(
        h_body,
        h_env,
        depth=1,
        helper_map=helper_map,
        unfolded_used=unfolded_used,
    )


def _explain_match_branch(
    branch: Expr,
    env_names: list[str],
    label: str,
    skip_below: bool,
    helper_map: dict[str, DecodedDecl],
    unfolded_used: list[str],
) -> ProofStepIR:
    cur = unwrap_mdata(branch)
    b_env = list(env_names)
    introduced: list[str] = []
    while cur.kind == "lam":
        raw_n, dom, body, _ = cur.args
        dom_u = unwrap_mdata(dom)
        is_below = False
        if skip_below and dom_u.kind == "app":
            dh, _ = decompose_app(dom_u)
            if dh.kind == "const" and dh.args[0].to_display() == "Nat.below":
                is_below = True
        if is_below:
            b_env.append("ih")
        else:
            vname = allocate_binder_name(raw_n, b_env, fallback="n")
            dom_s = render_expr(dom, b_env, prec=0)
            b_env.append(vname)
            introduced.append(f"`{vname} : {dom_s}`")
        cur = unwrap_mdata(body)
    inner = _explain_proof_body(
        cur,
        b_env,
        depth=2,
        helper_map=helper_map,
        unfolded_used=unfolded_used,
    )
    intro_note = (" with " + ", ".join(introduced)) if introduced else ""
    return ProofStepIR(
        step_id="",
        summary=f"{label}{intro_note}:",
        rule="match_case",
        children=inner,
    )


def _describe_eq_rewrite(proof_expr: Expr, env_names: list[str]) -> str:
    p = unwrap_mdata(proof_expr)
    if p.kind == "app":
        head, args = decompose_app(p)
        if head.kind == "const" and head.args[0].to_display() == "id" and len(args) == 2:
            return _describe_eq_rewrite(args[1], env_names)
        if head.kind == "const" and head.args[0].to_display() == "congrArg" and len(args) == 6:
            lhs = render_expr(args[2], env_names, prec=0)
            rhs = render_expr(args[3], env_names, prec=0)
            inner_s = render_expr(args[5], env_names, prec=0)
            return f"congruence using `{inner_s}` (`{lhs} = {rhs}`)"
    return f"`{render_expr(p, env_names, prec=0)}`"


def _explain_proof_body(
    expr: Expr,
    env_names: list[str],
    depth: int = 0,
    helper_map: dict[str, DecodedDecl] | None = None,
    unfolded_used: list[str] | None = None,
) -> list[ProofStepIR]:
    if helper_map is None:
        helper_map = {}
    if unfolded_used is None:
        unfolded_used = []
    expr = unwrap_mdata(expr)
    k = expr.kind

    if k == "letE":
        raw_name, val_type, val_expr, body, _ = expr.args
        vname = allocate_binder_name(raw_name, env_names, fallback="h")
        val_s = render_expr(val_expr, env_names, prec=0)
        vt_s = render_expr(val_type, env_names, prec=0)
        # Explain RHS concisely if it is a congrArg/Nat lemma
        val_u = unwrap_mdata(val_expr)
        extra = ""
        if val_u.kind == "app":
            vh, vargs = decompose_app(val_u)
            if vh.kind == "const" and vh.args[0].to_display() == "congrArg" and len(vargs) == 6:
                fn_s = render_expr(vargs[4], env_names, prec=0)
                prf_s = render_expr(vargs[5], env_names, prec=0)
                extra = f" (via congruence `congrArg {fn_s}` on `{prf_s}`)"
        step = ProofStepIR(
            step_id="",
            summary=f"Establish `{vname} : {vt_s}` := `{val_s}`{extra}.",
            rule="let",
        )
        return [step] + _explain_proof_body(
            body,
            env_names + [vname],
            depth + 1,
            helper_map=helper_map,
            unfolded_used=unfolded_used,
        )

    if k == "lam":
        raw_name, dom, body, _binfo = expr.args
        is_hyp = _looks_prop_hypothesis(dom)
        vname = allocate_binder_name(raw_name, env_names, fallback="h" if is_hyp else "x")
        dom_s = render_expr(dom, env_names, prec=0)
        verb = "Assume" if is_hyp else "Introduce"
        step = ProofStepIR(step_id="", summary=f"{verb} `{vname} : {dom_s}`.", rule="lambda")
        return [step] + _explain_proof_body(
            body,
            env_names + [vname],
            depth + 1,
            helper_map=helper_map,
            unfolded_used=unfolded_used,
        )

    if k == "proj":
        owner, field, body = expr.args
        target_s = render_expr(body, env_names, prec=0)
        return [
            ProofStepIR(
                step_id="",
                summary=f"Project field #{field + 1} of `{owner.to_display()}` from `{target_s}`.",
                rule=f"{owner.to_display()}.proj.{field}",
            )
        ]

    if k == "app":
        head, args = decompose_app(expr)
        if head.kind == "const":
            cname = head.args[0].to_display()

            if cname in ("rfl", "Eq.refl") and len(args) == 2:
                witness = render_expr(args[1], env_names, prec=0)
                return [
                    ProofStepIR(
                        step_id="",
                        summary=f"The goal holds directly by reflexivity (`{cname}` on `{witness}`).",
                        rule=cname,
                    )
                ]

            if cname == "Eq.rec" and len(args) == 6:
                a_s = render_expr(args[1], env_names, prec=0)
                b_s = render_expr(args[4], env_names, prec=0)
                eq_s = render_expr(args[5], env_names, prec=0)
                base_u = unwrap_mdata(args[3])
                base_head, _ = decompose_app(base_u)
                if base_head.kind == "const" and base_head.args[0].to_display() in ("rfl", "Eq.refl"):
                    return [
                        ProofStepIR(
                            step_id="",
                            summary=(
                                f"Rewrite `{a_s}` to `{b_s}` along equality `{eq_s}` "
                                f"starting from reflexivity on `{a_s}` (`Eq.rec`)."
                            ),
                            rule="Eq.rec",
                        )
                    ]
                if base_head.kind == "const" and base_head.args[0].to_display() == "Eq.rec":
                    prior_steps = _explain_proof_body(
                        base_u,
                        env_names,
                        depth=depth + 1,
                        helper_map=helper_map,
                        unfolded_used=unfolded_used,
                    )
                    return prior_steps + [
                        ProofStepIR(
                            step_id="",
                            summary=f"Then rewrite `{a_s}` to `{b_s}` along equality `{eq_s}` (`Eq.rec`).",
                            rule="Eq.rec",
                        )
                    ]
                base_desc = f"`{render_expr(args[3], env_names, prec=0)}`"
                return [
                    ProofStepIR(
                        step_id="",
                        summary=(
                            f"Rewrite `{a_s}` to `{b_s}` along equality `{eq_s}` "
                            f"starting from {base_desc} (`Eq.rec`)."
                        ),
                        rule="Eq.rec",
                    )
                ]

            if cname == "congrArg" and len(args) == 6:
                lhs = render_expr(args[2], env_names, prec=0)
                rhs = render_expr(args[3], env_names, prec=0)
                fn_s = render_expr(args[4], env_names, prec=0)
                prf = render_expr(args[5], env_names, prec=0)
                return [
                    ProofStepIR(
                        step_id="",
                        summary=f"Apply congruence (`congrArg` with `{fn_s}`) to `{prf}` (`{lhs} = {rhs}`).",
                        rule="congrArg",
                    )
                ]

            if cname in ("Eq.mpr", "Eq.mp") and len(args) == 4:
                tgt_s = render_expr(args[0], env_names, prec=0)
                src_s = render_expr(args[1], env_names, prec=0)
                rw_desc = _describe_eq_rewrite(args[2], env_names)
                prf_s = render_expr(args[3], env_names, prec=0)
                return [
                    ProofStepIR(
                        step_id="",
                        summary=(
                            f"Transport `{prf_s}` (`{src_s}` → `{tgt_s}`) by {rw_desc} (`{cname}`)."
                        ),
                        rule=cname,
                    )
                ]

            if cname == "Eq.ndrec" and len(args) == 6:
                base_s = render_expr(args[3], env_names, prec=0)
                eq_s = render_expr(args[5], env_names, prec=0)
                return [
                    ProofStepIR(
                        step_id="",
                        summary=f"Transport proof `{base_s}` along equality `{eq_s}` (`Eq.ndrec`).",
                        rule="Eq.ndrec",
                    )
                ]

            if cname == "Eq.symm" and len(args) == 4:
                lhs = render_expr(args[1], env_names, prec=0)
                rhs = render_expr(args[2], env_names, prec=0)
                prf = render_expr(args[3], env_names, prec=0)
                return [
                    ProofStepIR(
                        step_id="",
                        summary=f"Apply symmetry of equality (`Eq.symm`) to `{prf}` (`{lhs} = {rhs}` → `{rhs} = {lhs}`).",
                        rule="Eq.symm",
                    )
                ]

            if cname == "Iff.intro" and len(args) == 4:
                p_s = render_expr(args[0], env_names, prec=0)
                q_s = render_expr(args[1], env_names, prec=0)
                fwd_children = _explain_branch(args[2], env_names, "Forward (`→`)", depth + 1, helper_map, unfolded_used)
                bwd_children = _explain_branch(args[3], env_names, "Backward (`←`)", depth + 1, helper_map, unfolded_used)
                return [
                    ProofStepIR(
                        step_id="",
                        summary=f"Prove equivalence `{p_s} ↔ {q_s}` by proving both directions (`Iff.intro`):",
                        rule="Iff.intro",
                        children=[fwd_children, bwd_children],
                    )
                ]

            if cname == "And.intro" and len(args) == 4:
                left_c = _explain_branch(args[2], env_names, "Left conjunct", depth + 1, helper_map, unfolded_used)
                right_c = _explain_branch(args[3], env_names, "Right conjunct", depth + 1, helper_map, unfolded_used)
                return [
                    ProofStepIR(
                        step_id="",
                        summary="Prove the conjunction by proving both sides (`And.intro`):",
                        rule="And.intro",
                        children=[left_c, right_c],
                    )
                ]

            if cname == "And.symm" and len(args) == 2:
                p_s = render_expr(args[0], env_names, prec=0)
                q_s = render_expr(args[1], env_names, prec=0)
                return [
                    ProofStepIR(
                        step_id="",
                        summary=f"Apply `And.symm` to swap `{p_s} ∧ {q_s}` into `{q_s} ∧ {p_s}`.",
                        rule="And.symm",
                    )
                ]

            if cname == "Or.rec" and len(args) == 6:
                p_s = render_expr(args[0], env_names, prec=0)
                q_s = render_expr(args[1], env_names, prec=0)
                disj_s = render_expr(args[5], env_names, prec=0)
                left_c = _explain_branch(args[3], env_names, f"Left case (`{p_s}`)", depth + 1, helper_map, unfolded_used)
                right_c = _explain_branch(args[4], env_names, f"Right case (`{q_s}`)", depth + 1, helper_map, unfolded_used)
                return [
                    ProofStepIR(
                        step_id="",
                        summary=f"Proceed by case analysis on `{disj_s} : {p_s} ∨ {q_s}` (`Or.rec`):",
                        rule="Or.rec",
                        children=[left_c, right_c],
                    )
                ]

            if cname == "Or.inl" and len(args) in (2, 3):
                a_s = render_expr(args[0], env_names, prec=0)
                b_s = render_expr(args[1], env_names, prec=0)
                if len(args) == 3:
                    sub = render_expr(args[2], env_names, prec=0)
                    msg = f"Conclude left disjunct of `{a_s} ∨ {b_s}` (`Or.inl`) using `{sub}`."
                else:
                    msg = f"Inject into left disjunct of `{a_s} ∨ {b_s}` (`Or.inl`)."
                return [ProofStepIR(step_id="", summary=msg, rule="Or.inl")]

            if cname == "Or.inr" and len(args) in (2, 3):
                a_s = render_expr(args[0], env_names, prec=0)
                b_s = render_expr(args[1], env_names, prec=0)
                if len(args) == 3:
                    sub = render_expr(args[2], env_names, prec=0)
                    msg = f"Conclude right disjunct of `{a_s} ∨ {b_s}` (`Or.inr`) using `{sub}`."
                else:
                    msg = f"Inject into right disjunct of `{a_s} ∨ {b_s}` (`Or.inr`)."
                return [ProofStepIR(step_id="", summary=msg, rule="Or.inr")]

            if cname == "Nat.brecOn" and len(args) >= 3:
                motive_s = render_expr(args[0], env_names, prec=0)
                target_n = render_expr(args[1], env_names, prec=0)
                step_fn = unwrap_mdata(args[2])
                extra_args = [render_expr(a, env_names, prec=0) for a in args[3:]]
                children: list[ProofStepIR] | None = None

                if step_fn.kind == "const" and step_fn.args[0].to_display() in helper_map:
                    helper_name = step_fn.args[0].to_display()
                    children = _unfold_helper_brecon(
                        helper_name,
                        target_n,
                        extra_args,
                        env_names,
                        helper_map,
                        unfolded_used,
                    )
                elif step_fn.kind == "lam":
                    n_name = allocate_binder_name(step_fn.args[0], env_names, fallback="n")
                    inner_env = env_names + [n_name]
                    body = unwrap_mdata(step_fn.args[2])
                    if body.kind == "lam":
                        ih_name = allocate_binder_name(body.args[0], inner_env, fallback="ih")
                        inner_env = inner_env + [ih_name]
                        children = _explain_proof_body(
                            body.args[2],
                            inner_env,
                            depth + 1,
                            helper_map=helper_map,
                            unfolded_used=unfolded_used,
                        )

                if children is None:
                    step_s = render_expr(step_fn, env_names, prec=0)
                    children = [
                        ProofStepIR(
                            step_id="",
                            summary=f"Recursive step is defined by auxiliary term `{step_s}`.",
                            rule=step_s,
                        )
                    ]

                extra_note = (
                    ", instantiated at " + ", ".join(f"`{ea}`" for ea in extra_args)
                    if extra_args
                    else ""
                )
                return [
                    ProofStepIR(
                        step_id="",
                        summary=(
                            f"Prove motive `{motive_s}` by well-founded structural recursion / induction "
                            f"on `{target_n} : Nat` (`Nat.brecOn`){extra_note}:"
                        ),
                        rule="Nat.brecOn",
                        children=children,
                    )
                ]

            # Unfold direct call to an auxiliary helper present in helper_map
            if cname in helper_map and is_helper_name(cname):
                helper = helper_map[cname]
                if helper.value_expr is not None and cname not in unfolded_used:
                    unfolded_used.append(cname)
                    h_binders, h_body = _peel_lambdas(helper.value_expr)
                    h_env = list(env_names)
                    for idx, (bn, _bt) in enumerate(h_binders):
                        if idx < len(args):
                            arg_s = render_expr(args[idx], env_names, prec=0)
                            h_env.append(arg_s)
                        else:
                            h_env.append(allocate_binder_name(bn, h_env, fallback="x"))
                    sub_steps = _explain_proof_body(
                        h_body,
                        h_env,
                        depth + 1,
                        helper_map=helper_map,
                        unfolded_used=unfolded_used,
                    )
                    return [
                        ProofStepIR(
                            step_id="",
                            summary=f"Unfold internal auxiliary helper `{cname}`:",
                            rule=cname,
                            children=sub_steps,
                        )
                    ]

            rendered_args = [render_expr(arg, env_names, prec=0) for arg in args]
            shown = ", ".join(f"`{a}`" for a in rendered_args[:6])
            if len(rendered_args) > 6:
                shown += f", ... ({len(rendered_args)} args)"
            return [
                ProofStepIR(
                    step_id="",
                    summary=f"Apply `{cname}`" + (f" to {shown}." if rendered_args else "."),
                    rule=cname,
                )
            ]

    term_s = render_expr(expr, env_names, prec=0)
    return [ProofStepIR(step_id="", summary=f"Conclude with `{term_s}`.", rule=None)]


def _explain_branch(
    branch: Expr,
    env_names: list[str],
    label: str,
    depth: int,
    helper_map: dict[str, DecodedDecl],
    unfolded_used: list[str],
) -> ProofStepIR:
    b = unwrap_mdata(branch)
    if b.kind == "lam":
        raw_name, dom, body, _ = b.args
        vname = allocate_binder_name(raw_name, env_names, fallback="h")
        dom_s = render_expr(dom, env_names, prec=0)
        inner = _explain_proof_body(
            body,
            env_names + [vname],
            depth + 1,
            helper_map=helper_map,
            unfolded_used=unfolded_used,
        )
        summary = f"{label}: assume `{vname} : {dom_s}`"
        if len(inner) == 1 and not inner[0].children:
            return ProofStepIR(step_id="", summary=f"{summary}; {inner[0].summary}", rule=inner[0].rule)
        return ProofStepIR(step_id="", summary=f"{summary}:", rule="branch", children=inner)
    sub = _explain_proof_body(
        b,
        env_names,
        depth + 1,
        helper_map=helper_map,
        unfolded_used=unfolded_used,
    )
    if len(sub) == 1 and not sub[0].children:
        return ProofStepIR(step_id="", summary=f"{label}: {sub[0].summary}", rule=sub[0].rule)
    return ProofStepIR(step_id="", summary=f"{label}:", rule="branch", children=sub)


def _assign_step_ids(steps: list[ProofStepIR], prefix: str = "S") -> None:
    for idx, step in enumerate(steps, 1):
        sid = f"{prefix}{idx}" if prefix == "S" else f"{prefix}.{idx}"
        step.step_id = sid
        if step.children:
            _assign_step_ids(step.children, sid)


def _unpack_value(
    value_expr: Expr,
    binders: list[ParameterIR],
    helper_map: dict[str, DecodedDecl],
    unfolded_used: list[str],
) -> list[ProofStepIR]:
    cur = unwrap_mdata(value_expr)
    env_names: list[str] = []
    idx = 0
    while cur.kind == "lam" and idx < len(binders):
        env_names.append(binders[idx].name)
        cur = unwrap_mdata(cur.args[2])
        idx += 1
    steps = _explain_proof_body(
        cur,
        env_names,
        depth=0,
        helper_map=helper_map,
        unfolded_used=unfolded_used,
    )
    _assign_step_ids(steps)
    return steps


def _unique_targets(edges: list[dict[str, Any]], role: str) -> list[str]:
    seen: set[str] = set()
    out: list[str] = []
    for edge in edges:
        if edge["role"] != role:
            continue
        target_segs = edge["target"]
        disp = ".".join(seg[1] for seg in target_segs) if target_segs else "[anonymous]"
        if disp not in seen:
            seen.add(disp)
            out.append(disp)
    return out


def verify_and_decode_packet(packet: DeclPacket) -> DecodedDecl:
    """Strictly verify lossless round-trip on type and value vectors."""
    decoded = decode_packet(packet)
    if packet.format == "lean-decl-vector/1":
        if encode_expr_v1(decoded.type_expr) != packet.type_vec:
            raise CodecError(f"v1 type vector failed round-trip for {packet.name.to_display()}")
        if decoded.value_expr is not None:
            assert packet.value_vec is not None
            if encode_expr_v1(decoded.value_expr) != packet.value_vec:
                raise CodecError(f"v1 value vector failed round-trip for {packet.name.to_display()}")
    else:
        re_t = encode_expr_v2(decoded.type_expr)
        if decode_expr(re_t) != decoded.type_expr:
            raise CodecError(f"v2 type AST failed round-trip for {packet.name.to_display()}")
        if decoded.value_expr is not None:
            re_v = encode_expr_v2(decoded.value_expr)
            if decode_expr(re_v) != decoded.value_expr:
                raise CodecError(f"v2 value AST failed round-trip for {packet.name.to_display()}")
    return decoded


def build_proof_ir(
    packet: DeclPacket,
    helper_map: dict[str, DecodedDecl] | None = None,
    kernel_receipt: dict[str, Any] | None = None,
) -> TheoremProofIR:
    decoded = verify_and_decode_packet(packet)
    if helper_map is None:
        helper_map = {}

    edges = extract_references(decoded)
    binders, conclusion = _unpack_type(decoded.type_expr)
    unfolded_used: list[str] = []
    proof_steps = (
        _unpack_value(decoded.value_expr, binders, helper_map, unfolded_used)
        if decoded.value_expr is not None
        else [ProofStepIR(step_id="S1", summary="No proof term payload (`value` is `null`).", rule=None)]
    )

    type_syms = _unique_targets(edges, "type")
    proof_syms = _unique_targets(edges, "value")
    # Include symbols referenced inside unfolded helpers as verified closure proof lemmas
    merged_lemmas: list[str] = list(proof_syms)
    for hname in unfolded_used:
        hdecl = helper_map.get(hname)
        if hdecl is not None:
            for edge in extract_references(hdecl):
                tdisp = ".".join(seg[1] for seg in edge["target"]) if edge["target"] else "[anonymous]"
                if tdisp not in merged_lemmas:
                    merged_lemmas.append(tdisp)

    reported_axioms = kernel_receipt["transitiveAxioms"] if kernel_receipt else []
    sorry_detected = "sorryAx" in (type_syms + merged_lemmas + reported_axioms)

    return TheoremProofIR(
        format="lean-vector-proof-ir/0.2",
        packet_format=decoded.format,
        name=decoded.name.to_display(),
        kind=decoded.kind,
        universe_parameters=[p.to_display() for p in decoded.universe_parameters],
        type_coords=len(packet.type_vec),
        value_coords=len(packet.value_vec) if packet.value_vec is not None else None,
        roundtrip_exact=True,
        parameters=[p for p in binders if not p.is_hypothesis],
        hypotheses=[p for p in binders if p.is_hypothesis],
        binders=binders,
        conclusion=conclusion,
        proof_steps=proof_steps,
        type_symbols=type_syms,
        proof_lemmas=merged_lemmas,
        unfolded_helpers=unfolded_used,
        edge_count=len(edges),
        sorry_detected=sorry_detected,
        kernel_receipt=kernel_receipt,
    )


def match_kernel_receipt(
    packets: list[DeclPacket], receipt: dict[str, Any],
) -> dict[Name, dict[str, Any]]:
    """Bind Lean's audit results to the exact packets used by the renderer."""
    if receipt.get("format") != "lean-vector-kernel-audit/1":
        raise CodecError("Unsupported kernel audit receipt format")
    for field in ("module", "leanVersion"):
        if not isinstance(receipt.get(field), str) or not receipt[field]:
            raise CodecError(f"Missing {field} in kernel audit receipt")
    reports = receipt.get("declarations")
    if not isinstance(reports, list) or len(reports) != len(packets):
        raise CodecError("Kernel audit receipt does not cover the entire packet set")
    expected = {p.name: dump_packet(p) for p in packets}
    if len(expected) != len(packets):
        raise CodecError("Duplicate declaration in packet set")
    matched = {}
    for packet, entry in zip(packets, reports, strict=True):
        if not isinstance(entry, dict) or entry.get("packet") != expected[packet.name]:
            raise CodecError(f"Kernel audit receipt differs from packet {packet.name.to_display()}")
        axioms = entry.get("transitiveAxioms")
        rechecked = entry.get("kernelRechecked")
        if not isinstance(axioms, list) or not all(isinstance(a, str) for a in axioms):
            raise CodecError("Invalid transitiveAxioms field in kernel audit receipt")
        if type(rechecked) is not bool or rechecked != (packet.kind == "theorem" and packet.value_vec is not None):
            raise CodecError(f"Invalid kernel replay flag for {packet.name.to_display()}")
        matched[packet.name] = {
            "module": receipt["module"],
            "leanVersion": receipt["leanVersion"],
            "kernelRechecked": rechecked,
            "transitiveAxioms": axioms,
        }
    if (receipt.get("matched") != len(matched) or receipt.get("recheckedTheorems") !=
            sum(p["kernelRechecked"] for p in matched.values())):
        raise CodecError("Kernel audit receipt summary counts differ from its declaration records")
    return matched


def translate_packets(
    packets: list[DeclPacket],
    unfold_helpers: bool = True,
    include_helpers: bool = False,
    kernel_audit: dict[str, Any] | None = None,
) -> list[TheoremProofIR]:
    audits = match_kernel_receipt(packets, kernel_audit) if kernel_audit is not None else {}
    decoded_all = [(pkt, verify_and_decode_packet(pkt)) for pkt in packets]
    helper_map: dict[str, DecodedDecl] = {}
    if unfold_helpers:
        for _pkt, dec in decoded_all:
            helper_map[dec.name.to_display()] = dec

    irs: list[TheoremProofIR] = []
    for pkt, dec in decoded_all:
        name = dec.name.to_display()
        if unfold_helpers and not include_helpers and is_helper_name(name):
            continue
        irs.append(build_proof_ir(pkt, helper_map=helper_map, kernel_receipt=audits.get(pkt.name)))
    return irs


def _collect_all_steps(steps: list[ProofStepIR]) -> list[ProofStepIR]:
    out: list[ProofStepIR] = []
    for st in steps:
        out.append(st)
        if st.children:
            out.extend(_collect_all_steps(st.children))
    return out


def build_llm_pack(irs: list[TheoremProofIR]) -> dict[str, Any]:
    """Build a strict `lean-vector-llm-pack/0.2` grounding payload for LLM prose exposition."""
    theorem_packs: list[dict[str, Any]] = []
    for ir in irs:
        allowed_syms: list[str] = [ir.name]
        for s in ir.type_symbols + ir.proof_lemmas + ir.unfolded_helpers:
            if s not in allowed_syms:
                allowed_syms.append(s)
        for st in _collect_all_steps(ir.proof_steps):
            if st.rule and st.rule not in allowed_syms:
                allowed_syms.append(st.rule)
        axioms_or_sorry = (list(ir.kernel_receipt["transitiveAxioms"]) if ir.kernel_receipt is not None
                          else [s for s in ("sorryAx", "propext", "Classical.choice", "Quot.sound") if s in allowed_syms])
        if ir.sorry_detected and "sorryAx" not in axioms_or_sorry:
            axioms_or_sorry.append("sorryAx")

        flat_steps = [
            {"step_id": st.step_id, "rule": st.rule, "summary": st.summary}
            for st in _collect_all_steps(ir.proof_steps)
        ]
        prompt = (
            f"Explain Lean theorem `{ir.name}` in clear mathematical English using ONLY the "
            f"Proof IR steps below. Cite step IDs in brackets (e.g. `[S1]`, `[S1.1]`) "
            f"and only reference Lean constants present in `allowed_symbols`. Free-form prose requires semantic review. "
            + (
                "WARNING: `sorryAx` appears in this closure; you MUST explicitly state the proof is incomplete (`sorry`)."
                if ir.sorry_detected
                else "Do NOT invent any external lemma or tactic step absent from `steps`."
            )
        )
        theorem_packs.append(
            {
                "name": ir.name,
                "kind": ir.kind,
                "packet_format": ir.packet_format,
                "roundtrip_exact": ir.roundtrip_exact,
                "universe_parameters": ir.universe_parameters,
                "parameters": [asdict(p) for p in ir.parameters],
                "hypotheses": [asdict(h) for h in ir.hypotheses],
                "binders": [asdict(p) for p in ir.binders],
                "conclusion": ir.conclusion,
                "steps": flat_steps,
                "unfolded_helpers": ir.unfolded_helpers,
                "allowed_symbols": allowed_syms,
                "axioms_or_sorry_flags": axioms_or_sorry,
                "kernel_receipt": ir.kernel_receipt,
                "grounding_prompt": prompt,
            }
        )
    return {
        "format": "lean-vector-llm-pack/0.2.2",
        "theorem_count": len(theorem_packs),
        "theorems": theorem_packs,
    }


def _render_steps_md(steps: list[ProofStepIR], indent: int = 0) -> list[str]:
    lines: list[str] = []
    pad = "  " * indent
    for st in steps:
        lines.append(f"{pad}- `[{st.step_id}]` {st.summary}")
        if st.children:
            lines.extend(_render_steps_md(st.children, indent + 1))
    return lines


def render_markdown(irs: list[TheoremProofIR]) -> str:
    blocks: list[str] = [
        "# Lean Vector -> Natural Language Translations (`v0.2`)",
        "",
        "> **Scope:** The vector round trip checks expression structure. The walkthrough is a generated description. A separate Lean audit supplies proof replay and transitive axioms for the exact packet.",
        "",
    ]
    for ir in irs:
        blocks.append(f"## `{ir.name}` (`{ir.kind}`, `{ir.packet_format}`)")
        blocks.append("")
        u_str = ", ".join(ir.universe_parameters) if ir.universe_parameters else "none"
        v_str = str(ir.value_coords) if ir.value_coords is not None else "null"
        blocks.append(
            f"- **Exact vector gate:** `roundtrip_exact = {str(ir.roundtrip_exact).lower()}` "
            f"(`type`: {ir.type_coords} ints, `value`: {v_str} ints, reference edges: {ir.edge_count})"
        )
        blocks.append(f"- **Universe levels:** `{u_str}`")
        if ir.binders:
            declarations = ", ".join(f"`{p.name} : {p.type}`" for p in ir.binders)
            blocks.append(f"- **Binders in Lean order:** {declarations}")
        blocks.append(f"- **Statement:** `{ir.conclusion}`")
        if ir.kernel_receipt is not None:
            axioms = ", ".join(f"`{a}`" for a in ir.kernel_receipt["transitiveAxioms"]) or "none"
            blocks.append(f"- **Transitive axioms:** {axioms}")
        if ir.sorry_detected:
            blocks.append("- **Incomplete proof.** The proof data reports a dependency on `sorryAx`.")
        if ir.unfolded_helpers:
            blocks.append(
                "- **Unfolded helpers:** " + ", ".join(f"`{h}`" for h in ir.unfolded_helpers)
            )
        blocks.append("- **Proof walkthrough:**")
        blocks.extend(_render_steps_md(ir.proof_steps, indent=1))
        t_syms = ", ".join(f"`{s}`" for s in ir.type_symbols) or "none"
        v_syms = ", ".join(f"`{s}`" for s in ir.proof_lemmas) or "none"
        blocks.append(f"- **Type symbols:** {t_syms}")
        blocks.append(f"- **Proof lemmas/constructors (incl. unfolded):** {v_syms}")
        blocks.append("")
    return "\n".join(blocks).rstrip() + "\n"


def render_text(irs: list[TheoremProofIR]) -> str:
    blocks: list[str] = []
    for ir in irs:
        lines = [
            f"=== {ir.name} ({ir.kind}, {ir.packet_format}) ===",
            f"Gate: roundtrip_exact={ir.roundtrip_exact} (type={ir.type_coords}, value={ir.value_coords}, edges={ir.edge_count})",
        ]
        if ir.binders:
            lines.append("Binders in Lean order · " + ", ".join(f"{p.name} : {p.type}" for p in ir.binders))
        lines.append(f"we prove: {ir.conclusion}")
        if ir.kernel_receipt is not None:
            axioms = ", ".join(ir.kernel_receipt["transitiveAxioms"]) or "none"
            lines.append(f"Transitive axioms · {axioms}")
        if ir.sorry_detected:
            lines.append("Incomplete proof. The proof data reports a dependency on sorryAx.")
        if ir.unfolded_helpers:
            lines.append("Unfolded helpers: " + ", ".join(ir.unfolded_helpers))
        lines.append("Proof:")
        for st in _collect_all_steps(ir.proof_steps):
            lines.append(f"  [{st.step_id}] {st.summary}")
        blocks.append("\n".join(lines))
    return "\n\n".join(blocks) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Render lean-decl-vector/1 or /2 packets with optional packet-bound Lean audit receipts."
    )
    parser.add_argument("input", help="Path to a lean-decl-vector/1 or /2 .json or .jsonl file")
    parser.add_argument(
        "--format",
        choices=("markdown", "text", "json", "llm-pack", "canonical-markdown"),
        default="markdown",
        help="Output format (default: markdown)",
    )
    parser.add_argument(
        "--no-unfold-helpers",
        action="store_true",
        help="Do not inline auxiliary helper declarations (._f, .match_*, ._proof_*)",
    )
    parser.add_argument(
        "--include-helpers",
        action="store_true",
        help="Also emit top-level sections for internal auxiliary helper declarations",
    )
    parser.add_argument("--output", help="Optional output file path (UTF-8, strict LF)")
    parser.add_argument("--kernel-audit", help="Receipt from leanVectorV2 verify-audit for these exact packets")
    args = parser.parse_args(argv)

    packets = load_packets_from_path(args.input)
    kernel_audit = None
    if args.kernel_audit:
        with open(args.kernel_audit, encoding="utf-8") as f:
            kernel_audit = json.load(f)
    irs = translate_packets(
        packets,
        unfold_helpers=not args.no_unfold_helpers,
        include_helpers=args.include_helpers,
        kernel_audit=kernel_audit,
    )

    if args.format == "markdown":
        out_text = render_markdown(irs)
    elif args.format == "text":
        out_text = render_text(irs)
    elif args.format == "llm-pack":
        out_text = json.dumps(build_llm_pack(irs), ensure_ascii=False, indent=2) + "\n"
    elif args.format == "canonical-markdown":
        pack = build_llm_pack(irs)
        theorems = [t for t in pack["theorems"] if t["kind"] == "theorem"]
        out_text = "\n\n".join(canonical_exposition(t) for t in theorems) + "\n"
    else:
        out_text = json.dumps([asdict(ir) for ir in irs], ensure_ascii=False, indent=2) + "\n"

    if args.output:
        with open(args.output, "w", encoding="utf-8", newline="\n") as f:
            f.write(out_text)
    else:
        sys.stdout.write(out_text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
