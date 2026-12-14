"""English theorem statements derived from exact Lean expression trees."""

from lean_vector_core.vector_to_nl import (
    allocate_binder_name, decompose_app, render_expr, unwrap_mdata,
)


_TYPES = {
    "Nat": "a natural number", "Int": "an integer", "Rat": "a rational number",
    "Real": "a real number", "Complex": "a complex number", "Bool": "a Boolean value",
    "Prop": "a proposition", "Nat → Bool": "a bit stream indexed by the natural numbers",
}
_RELATIONS = {
    "Eq": (3, "equals"), "Ne": (3, "does not equal"),
    "LT.lt": (4, "is less than"), "LE.le": (4, "is less than or equal to"),
    "Nat.lt": (2, "is less than"), "Nat.le": (2, "is less than or equal to"),
    "Dvd.dvd": (4, "divides"), "Nat.dvd": (2, "divides"),
}


def _call(expr):
    head, args = decompose_app(unwrap_mdata(expr))
    return (head.args[0].to_display() if head.kind == "const" else "", args)


def _code(expr, names):
    return f"`{render_expr(expr, names)}`"


def _term(expr, names, dice):
    head, args = _call(expr)
    if dice and head == "FVLT.DiceExactV1.pickProb" and len(args) == 2:
        faces, face = (_code(arg, names) for arg in args)
        return f"the model probability of face {face} for a die with {faces} faces"
    if dice and head in {"FVLT.DiceExactV1.evenCount", "FVLT.DiceExactV1.strideCount"} and len(args) == 2:
        stream, count = (_code(arg, names) for arg in args)
        if head.endswith(".evenCount"):
            return f"the number of even rolls among the first {count} two-face rolls from {stream}"
        return f"the number of true bits among the first {count} stride-32 samples of {stream}, starting at index 31"
    if head == "HDiv.hDiv" and len(args) == 6:
        cast, cast_args = _call(args[-1])
        if cast == "Nat.cast" and len(cast_args) == 3:
            numer = render_expr(args[-2], names)
            typ, denom = (render_expr(arg, names) for arg in (cast_args[0], cast_args[-1]))
            return f"`{numer} / ({denom} : {typ})`"
    return _code(expr, names)


def _statement(expr, names, dice, style):
    """Return a clause plus whether it can be used as an assumption."""
    expr = unwrap_mdata(expr)
    head, args = _call(expr)
    relation = _RELATIONS.get(head)
    if relation and len(args) == relation[0]:
        left, right = (_term(arg, names, dice) for arg in args[-2:])
        return f"{left} {relation[1]} {right}", True
    if head == "Membership.mem" and len(args) == 5:
        container, element = args[-2:]
        container_head, bounds = _call(container)
        if container_head == "Finset.Ioc" and len(bounds) == 5:
            low, high = (_code(arg, names) for arg in bounds[-2:])
            value = _code(element, names)
            return f"{value} is greater than {low} and less than or equal to {high}", True
        if container_head == "Nat.divisors" and len(bounds) == 1:
            return f"{_code(element, names)} is a member of the divisor set of {_code(bounds[0], names)}", True
        return f"{_code(element, names)} belongs to {_code(container, names)}", True
    if head in {"And", "Or", "Iff"} and len(args) == 2:
        left, right = [_statement(arg, names, dice, style)[0] for arg in args]
        if head == "Iff":
            if style == "ste":
                return f"({left}) and ({right}) are equivalent", True
            return f"({left}) if and only if ({right})", True
        conjunction = "and" if head == "And" else "or"
        return f"({left}) {conjunction} ({right})", True
    if head == "Not" and len(args) == 1:
        inner, _ = _statement(args[0], names, dice, style)
        return f"it is false that ({inner})", True
    if head == "Exists" and len(args) == 2:
        pred = unwrap_mdata(args[-1])
        if pred.kind == "lam":
            raw, domain, body, _ = pred.args
            name = allocate_binder_name(raw, names)
            typ = render_expr(domain, names)
            clause, _ = _statement(body, names + [name], dice, style)
            return f"there is a value `{name}` of type `{typ}` such that {clause}", True
    if dice and head == "FVLT.DiceExactV1.HalfDensity" and len(args) == 1:
        count, inputs = _call(args[0])
        if len(inputs) == 1:
            stream = _code(inputs[0], names)
            if count == "FVLT.DiceExactV1.evenCount":
                return f"the proportion of even rolls in the two-face sequence from {stream} tends to one half", True
            if count == "FVLT.DiceExactV1.strideCount":
                return f"the proportion of true bits in {stream} at indices congruent to 31 modulo 32 tends to one half", True
    return f"{_code(expr, names)} holds", False


def _capitalize(text):
    return text[:1].upper() + text[1:]


def render_theorem(type_expr, entry, *, style, dice=False):
    names = []
    sentences = []
    conditions = []
    for binder in entry["binders"]:
        name = binder["name"]
        _, domain, body, _ = unwrap_mdata(type_expr).args
        clause, recognized = _statement(domain, names, dice, style)
        if binder["is_hypothesis"] and recognized:
            sentences.append(f"Assume that {clause}.")
            conditions.append(clause)
        else:
            typ = render_expr(domain, names)
            template = _TYPES.get(typ)
            sentences.append(f"Let `{name}` be {template}." if template else
                             f"Let `{name}` have type `{typ}`.")
        names.append(name)
        type_expr = body
    head, args = _call(type_expr)
    if style == "ste" and head == "Iff" and len(args) == 2:
        clauses = [_capitalize(_statement(arg, names, dice, style)[0]) + "." for arg in args]
        conclusion = "The following conditions are equivalent.\n" + "\n".join(f"- {c}" for c in clauses)
        sentences.append(conclusion)
        return {"statement": "\n".join(sentences), "conditions": conditions, "conclusion": conclusion}
    conclusion, _ = _statement(type_expr, names, dice, style)
    prefix = "Then " if style == "est" and sentences else ""
    sentences.append(_capitalize(prefix + conclusion) + ".")
    return {"statement": ("\n".join(sentences) if style == "ste" else " ".join(sentences)),
            "conditions": conditions, "conclusion": _capitalize(conclusion) + "."}
