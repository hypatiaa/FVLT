"""Typed constructor-tree audits for the FVLT StageIdentification languages."""
import argparse
import json
import random
import sys
from pathlib import Path

HF, S2, L1, A = "SetFormula", "S2Formula", "L1Formula", "Formula"
SORTS = {HF: ["hf"], S2: ["nat", "real"], L1: ["l1"], A: ["nat"]}
# Uppercase values are sorts or typed subtrees. Lowercase 'c' is a literal.
SIG = {
    HF: {"equal": "TT", "mem": "TT", "some": "HP"},
    S2: {"atom": "A", "mem": "NR", "someNat": "NP", "someReal": "RP"},
    L1: {"mem": "LL", "eq": "LL", "some": "LP"},
    A: {"numeral": "Nc", "equal": "NN", "plus": "NNN", "times": "NNN", "someNat": "NP"},
}
TYPES = dict(H="hf", L="l1", N="nat", R="real")
for sig in SIG.values():
    sig.update(neg="P", disj="PP")


def require(cond, message):
    if not cond:
        raise ValueError(message)


def number(x):
    require(type(x) is int and x >= 0, f"expected a natural number, got {x!r}")
    return x


def ns(i):
    return 2*i + 2


def rs(i):
    return 2*i + 1


def audit(doc):
    require(isinstance(doc, dict), "expected a JSON object")
    lang = doc["language"]
    require(lang in (HF, S2, L1), "unknown language")
    allowed = {"language", "formula"}
    if lang == HF:
        allowed.add("sub")
    if lang == S2:
        allowed.add("slots")
    require(not (doc.keys() - allowed), "unsupported option for language")
    free = {s: set() for s in SORTS[lang]}
    seen = {s: set() for s in SORTS[lang]}
    binders, uses, constants, errors = [], [], [], []
    sub = doc.get("sub")
    if "sub" in doc:
        require(isinstance(sub, dict) and set(sub) == {"map", "default", "k"},
                "sub requires map, default and k")
        k, default = number(sub["k"]), number(sub["default"])
        mapping = index_map(sub["map"])
        if max([default, *mapping.values()]) >= k:
            errors.append("Bridge.sub_ok requires every r(i) < k, including default")
    slots = doc.get("slots", {})
    require(isinstance(slots, dict) and slots.keys() <= {"nat", "real"}, "invalid slots")
    overrides = {s: index_map(m) for s, m in slots.items()}

    def slot(sort, i):
        return overrides.get(sort, {}).get(i, (ns if sort == "nat" else rs)(i))

    def visit(tree, kind, scope, path):
        require(isinstance(tree, list) and tree and type(tree[0]) is str,
                f"{path} expected constructor array")
        op, *args = tree
        sig = SIG[kind].get(op)
        require(sig is not None and len(args) == len(sig), f"{path} bad {kind}.{op} or arity")
        for pos, (t, x) in enumerate(zip(sig, args), 1):
            where = f"{path}[{pos}]"
            if t in "PA":
                visit(x, kind if t == "P" else A, scope, where)
                continue
            if t == "T":
                require(isinstance(x, list) and len(x) == 2 and x[0] in ("var", "const"),
                        f"{where} expected HTerm")
                t, x = ("H" if x[0] == "var" else "c"), x[1]
            number(x)
            if t == "c":
                if kind == HF:
                    constants.append(where)
                continue
            s = TYPES[t]
            seen[s].add(x)
            prior = next((b for b in reversed(scope) if (s, x) == (b["sort"], b["index"])), None)
            binding = op.startswith("some")
            dest = x
            if lang == S2:
                dest = slot(s, x)
            if sub is not None:
                dest = k + len(scope) if binding else prior["target"] if prior else mapping.get(x, default)
            entry = dict(path=where, sort=s, index=x, target=dest)
            if binding:
                entry.update(shadow=prior is not None, references=0)
                binders.append(entry)
                scope = [*scope, entry]
                continue
            if prior:
                prior["references"] += 1
            else:
                free[s].add(x)
            actual = next((b for b in reversed(scope) if b["target"] == dest), None)
            if actual is not prior:
                errors.append(f"{where} captured by {actual['path']} at target slot {dest}")
            uses.append(dict(**entry, binder=prior["path"] if prior else None))

    visit(doc["formula"], lang, [], "$")
    assumptions = []
    if lang == HF:
        if constants:
            errors.append("liftHF requires pureHF; constant-bearing atoms lower to false")
        assumptions = ["pureHF p = true", "W i = codeHF (v i) on freeVarsHF p"]
    if lang == L1:
        assumptions = ["RawCodeEquivalence (Bridge.rawCodeEquivalence)",
                       "same real valuation; natural slots 1 and 2 are macro-local"]
    layout = {}
    if lang == S2:
        assumptions = ["W (natSlot i) = codeHF (ordinalCode (v i)) on freeNatVars",
                       "W (realSlot X) = V X for every X"]
        owners = {0: "scratch"}
        for s, expected in (("nat", ns), ("real", rs)):
            for i in sorted(seen[s] | overrides.get(s, {}).keys()):
                d = slot(s, i)
                name = f"{s}[{i}]"
                layout[name] = d
                if d != expected(i):
                    errors.append(f"{name} uses {d}, expected {expected(i)}")
                if d in owners:
                    errors.append(f"{name} collides with {owners[d]} at {d}")
                owners[d] = name
    return dict(ok=not errors, language=lang, free={s: sorted(v) for s, v in free.items()},
                binders=binders, uses=uses, slots=layout, errors=errors,
                pureHF=not constants if lang == HF else None, constantPaths=constants,
                assumptionsNotDischarged=assumptions)


def index_map(m):
    require(isinstance(m, dict), "expected an object mapping indices to slots")
    require(all(str(number(int(i))) == i for i in m), "noncanonical index")
    return {int(i): number(x) for i, x in m.items()}

# HF sets and finite real parameters are encoded by their characteristic bit masks.
def bit(i, mask):
    return bool(mask >> i & 1)


def ordinal(n):
    x = 0
    for _ in range(n):
        x += 1 << x
    return x


def source(p, kind, v, V, size, family):
    op, *a = p
    if op == "atom":
        return source(a[0], A, v, V, size, family)
    if op == "neg":
        return not source(a[0], kind, v, V, size, family)
    if op == "disj":
        return any(source(q, kind, v, V, size, family) for q in a)
    if op.startswith("some"):
        i, q = a
        if kind == L1 or op == "someReal":
            return any(source(q, kind, v, V | {i: x}, size, family) for x in family)
        return any(source(q, kind, v | {i: x}, V, size, family) for x in range(size))
    i, j = a[:2]
    if kind == HF:
        x, y = [v[m] if t == "var" else m for t, m in a]
        return x == y if op == "equal" else bit(x, y)
    if kind == L1:
        return V[i] == V[j] if op == "eq" else bit(V[i], V[j])
    if kind == S2:
        return bit(v[i], V[j])
    if op == "numeral":
        return v[i] == j
    if op == "equal":
        return v[i] == v[j]
    return (v[i] + v[j] if op == "plus" else v[i] * v[j]) == v[a[2]]


def translate(p, kind, fault=None):
    op, *a = p
    if op == "atom":
        return translate(a[0], A, fault)
    if op in ("neg", "disj"):
        return [op, *(translate(q, kind, fault) for q in a)]
    if op.startswith("some"):
        i, q = a
        body = translate(q, kind, fault)
        if kind == HF:
            return ["existsHF", i, body]
        if kind == L1:
            return ["someReal", i, body]
        if op == "someNat":
            return ["existsOrd", ns(i), body]
        return ["some", rs(i), body]
    i, j = a[:2]
    if kind == HF:
        if i[0] == "const" or j[0] == "const":
            return ["neg", ["eq", 0, 0]]
        return ["eq" if op == "equal" else op, i[1], j[1]]
    if kind == L1:
        if op == "eq":
            return ["l1RealEqS2", i, j]
        return ["l1MemS2", j, i] if fault == "reverse" else ["l1MemS2", i, j]
    if kind == S2:
        return ["existsHF", 0, ["and", ["rawL1", 0, ns(i)],
                ["mem", ns(i) if fault == "ordinal" else 0, rs(j)]]]
    if op == "numeral":
        return ["numF", ns(i), j]
    return [{"equal": "eq", "plus": "addF", "times": "mulF"}[op], *map(ns, a)]


def target(p, w, size, family):
    op, *a = p
    if op == "neg":
        return not target(a[0], w, size, family)
    if op in ("and", "disj"):
        return (all if op == "and" else any)(target(q, w, size, family) for q in a)
    if op in ("existsOrd", "existsHF", "some", "someReal"):
        domain = family
        if op == "existsOrd":
            domain = map(ordinal, range(size))
        if op == "existsHF":
            domain = range(size)
        return any(target(a[1], w | {a[0]: x}, size, family) for x in domain)
    i, j = a[:2]
    x = w[i]
    if op == "numF":
        return x == ordinal(j)
    y = w[j]
    if op == "eq":
        return x == y
    if op == "mem":
        return bit(x, y)
    if op == "rawL1":
        return y == ordinal(x)
    if op == "l1RealEqS2":
        return all(bit(k, x) == bit(k, y) for k in range(size))
    if op == "l1MemS2":
        return any(bit(m, y) and all(bit(k, x) == bit(k, m) for k in range(size))
                   for m in range(size))
    decode = {ordinal(n): n for n in range(size)}
    z = decode[w[a[2]]]
    return z == (decode[x] + decode[y] if op == "addF" else decode[x] * decode[y])


def compare(case, fault=None):
    require(isinstance(case, dict) and set(case) - {"W"} == {"language", "formula", "family", "v", "V", "size"},
            "compare requires language, formula, family, v, V and size, with optional W")
    kind, p = case["language"], case["formula"]
    info = audit(dict(language=kind, formula=p))
    size, family = number(case["size"]), case["family"]
    require(1 <= size <= 4, "size must be 1..4")
    require(isinstance(family, list) and family and all(number(x) < 2**size for x in family),
            "family must contain masks on the chosen domain")
    v, V = [index_map(case[key]) for key in ("v", "V")]
    require(all(x < size for x in v.values()) and all(x in family for x in V.values()),
            "valuation out of domain")
    for sort, indices in info["free"].items():
        require(set(indices) <= (v if sort in ("nat", "hf") else V).keys(), "missing free variable")
    if kind == S2:
        def validate_literals(t):
            if t[0] == "numeral":
                require(t[2] <= 4, "bounded numeral limit is 4")
            for child in t[1:]:
                if isinstance(child, list):
                    validate_literals(child)
        validate_literals(p)
        w = {ns(i): ordinal(x) for i, x in v.items()} | {rs(i): y for i, y in V.items()}
    else:
        w = {0: 0} | (v if kind == HF else V)
    assumptions = list(info["errors"])
    if "W" in case:
        require(kind != L1, "l1ToS2 uses the same valuation V")
        for d, mask in index_map(case["W"]).items():
            if kind == S2 and d % 2:
                require((d-1)//2 in V, "supply V for every overridden real slot")
                restricted = True
            elif kind == S2:
                restricted = (d-2)//2 in info["free"]["nat"]
            else:
                restricted = d in info["free"]["hf"]
            if restricted and w[d] != mask:
                assumptions.append(f"W[{d}] is {mask}, expected {w[d]}")
            w[d] = mask
    if kind == S2 and assumptions:
        # The arithmetic macro's ordinal interpretation is partial off its hypotheses.
        return dict(case=case, source=source(p, kind, v, V, size, family), target=None,
                    assumptionsValid=False, errors=assumptions, agrees=None)
    q = translate(p, kind, fault)
    actual = source(p, kind, v, V, size, family)
    observed = target(q, w, size, family)
    return dict(case=case, translated=q, fault=fault, source=actual, target=observed,
                assumptionsValid=not assumptions, errors=assumptions, agrees=actual == observed)


def generate(rng, kind, depth, size):
    op = rng.choice(list(SIG[kind]) if depth else
                    [k for k in SIG[kind] if "P" not in SIG[kind][k]])
    a = [op]
    for t in SIG[kind][op]:
        if t == "T":
            a.append(["var", rng.randrange(4)])
        elif t in "AP":
            a.append(generate(rng, kind if t == "P" else A, max(0, depth - 1), size))
        else:
            a.append(rng.randrange(size if t == "c" else 4))
    return a


def random_case(rng, lang, depth):
    size = rng.randrange(1, 5)
    family = sorted(rng.sample(range(1 << size), rng.randint(1, 1 << size)))
    return dict(language=lang, formula=generate(rng, lang, depth, size), size=size, family=family,
                v={str(i): rng.randrange(size) for i in range(4)},
                V={str(i): rng.choice(family) for i in range(4)})


def render(p):
    if isinstance(p, int):
        return str(p)
    return "(." + p[0] + " " + " ".join(map(render, p[1:])) + ")"


def shape(p, kind):
    op, *a = p
    if op in ("neg", "disj"):
        return "(." + op + " " + " ".join(shape(q, kind) for q in a) + ")"
    if op.startswith("some"):
        i, q = a
        body = shape(q, kind)
        if kind == HF:
            return f"(.some {i} (l1And (isHFF {i}) {body}))"
        if kind == L1:
            return f"(.someReal {i} {body})"
        if op == "someReal":
            return f"(.some {rs(i)} {body})"
        d = ns(i)
        return f"(.some {d} (l1And (isHFF {d}) (l1And (ordL1 {d}) {body})))"
    if kind == HF:
        return render(translate(p, HF))
    if op == "atom":
        return shape(a[0], A)
    i, j = a[:2]
    if kind == S2:
        return f"(.some 0 (l1And (isHFF 0) (l1And (rawL1 0 {ns(i)}) (.mem 0 {rs(j)}))))"
    if kind == L1:
        macro = "l1RealEqS2" if op == "eq" else "l1MemS2"
        return f"({macro} {i} {j})"
    if op == "equal":
        return f"(.eq {ns(i)} {ns(j)})"
    return f"(transArithL1 {render(p)})"


def lean(doc):
    kind, p = doc["language"], doc["formula"]
    info = audit(dict(language=kind, formula=p))
    expression = render(p)
    translation = {L1: "l1ToS2", S2: "transS2", HF: "liftHF"}[kind]
    lines = [f"example : {translation} {expression} = {shape(p, kind)} := by rfl"]
    for sort, indices in info["free"].items():
        fn = {"l1": "freeL1", "hf": "freeVarsHF", "nat": "freeNatVars", "real": "freeReal"}[sort]
        expected = "{" + ", ".join(map(str, indices)) + "}" if indices else "∅"
        lines.append(f"example : {fn} {expression} = {expected} := by decide")
    if kind == HF:
        lines.append(f"example : pureHF {expression} = {str(info['pureHF']).lower()} := by rfl")
        if info["pureHF"]:
            lines.append(f"""example (v : ℕ → ℕ) (W : ℕ → Set ℕ)
    (h : ∀ i ∈ freeVarsHF {expression}, W i = codeHF (v i)) :
    holdsL1 W (liftHF {expression}) ↔ SetFormula.sat v {expression} :=
  holdsL1_liftHF _ rfl v W h""")
    if kind == S2:
        lines.append(f"""example (v : ℕ → ℕ) (V W : ℕ → Set ℕ)
    (hn : ∀ i ∈ freeNatVars {expression}, W (natSlot i) = codeHF (ordinalCode (v i)))
    (hr : ∀ X, W (realSlot X) = V X) :
    holdsL1 W (transS2 {expression}) ↔ holds2 v V {expression} :=
  holdsL1_transS2 _ v V W hn hr""")
    if kind == L1:
        lines.append(f"""example (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    holds2 v V (l1ToS2 {expression}) ↔ holdsL1 V {expression} :=
  holds2_l1ToS2 rawCodeEquivalence _ v V""")
    return "\n".join(lines)


def emit(path, docs):
    if path:
        body = """import FormulaAudit
namespace FVLT.PrimeBoundary.Hierarchy.Constructible.FormulaAudit
open Discipline Bridge
set_option maxHeartbeats 2000000
"""
        for doc in docs:
            body += "\n-- " + json.dumps(doc, sort_keys=True) + "\n" + lean(doc) + "\n"
        Path(path).write_text(body + "\nend FVLT.PrimeBoundary.Hierarchy.Constructible.FormulaAudit\n",
                              encoding="utf-8", newline="\n")


def controls():
    capture = audit(dict(language=HF, formula=["some", 2, ["equal", ["var", 0], ["var", 2]]],
                         sub={"k": 1, "map": {"0": 1}, "default": 0}))
    collision = audit(dict(language=S2, formula=["someReal", 0, ["mem", 0, 0]],
                           slots={"real": {"0": 2}}))
    base = dict(size=4, family=[0, 4], v={"0": 2}, V={"0": 4, "1": 0})
    witnesses = [
        compare(dict(base, language=S2, formula=["mem", 0, 0]), "ordinal"),
        compare(dict(base, language=L1, formula=["mem", 1, 0], family=[1, 0], V={"0": 1, "1": 0}), "reverse"),
        compare(dict(base, language=HF, formula=["equal", ["const", 0], ["const", 0]])),
    ]
    return dict(ok=all(any("captured" in msg for msg in a["errors"]) for a in (capture, collision))
                and all(not w["agrees"] for w in witnesses),
                capture=capture, collision=collision, witnesses=witnesses)


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest="mode", required=True)
    for name in ("audit", "compare", "controls", "fuzz"):
        sub = cmds.add_parser(name)
        sub.add_argument("--lean", help="write Lean regressions for canonical translations")
        if name in ("audit", "compare"):
            sub.add_argument("file", help="JSON file or - for stdin")
        if name == "fuzz":
            sub.add_argument("--cases", type=int, default=300)
            sub.add_argument("--seed", type=int, default=2594)
            sub.add_argument("--depth", type=int, default=4, choices=range(7))
    args = parser.parse_args()
    if args.mode in ("audit", "compare"):
        data = json.loads(sys.stdin.read() if args.file == "-" else Path(args.file).read_text(encoding="utf-8-sig"))
        if args.mode == "audit":
            out = audit(data)
        else:
            out = compare(data)
            out["ok"] = out["agrees"] and out["assumptionsValid"]
        docs = [data]
    elif args.mode == "controls":
        out = controls()
        docs = [w["case"] for w in out["witnesses"]]
    else:
        require(args.cases > 0, "cases must be positive")
        rng = random.Random(args.seed)
        docs = []
        out = dict(ok=True, seed=args.seed, depth=args.depth, counts={HF: 0, S2: 0, L1: 0})
        for i in range(args.cases):
            lang = (HF, S2, L1)[i % 3]
            data = random_case(rng, lang, args.depth)
            result = compare(data)
            out["counts"][lang] += 1
            if not result["agrees"] or not result["assumptionsValid"]:
                out.update(ok=False, counterexample=result, index=i)
                docs = [data]
                break
            if args.lean:
                docs.append(data)
    emit(args.lean, docs)
    if args.mode != "audit":
        out["scope"] = "bounded macro semantics only; no proof from sampling"
    print(json.dumps(out, ensure_ascii=True, indent=2, sort_keys=True))
    return 0 if out["ok"] else 1


def main():
    try:
        return run()
    except (KeyError, ValueError, TypeError, OSError, RecursionError) as e:
        print(json.dumps(dict(ok=False, inputError=str(e))), file=sys.stderr)
        return 2

