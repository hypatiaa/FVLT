"""Check named Liu scalar constraints on a single shared rational box."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
import re

from budget_interval import (IntervalDomainError, IntervalError, IntervalIndeterminate,
                             IntervalLimitError, evaluate, parse_interval)
from engine import _require_int
from liu_budget_constraints import CONSTRAINTS, DEFINITIONS, SCOPE
from transfer import invalid


_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
_CHAIN_ID = "coupled.log_floor"
_CHAIN_PARENTS = {"pillar1.hlog_bp", "pillar3.hB_le"}
_CATALOG = dict(CONSTRAINTS)
_CATALOG[_CHAIN_ID] = (
    CONSTRAINTS["pillar1.hlog_bp"][0], "<=", CONSTRAINTS["pillar3.hB_le"][2],
    "Necessary by transitivity of pillar1.hlog_bp and pillar3.hB_le on the same b_p.",
)


def _variables(expr):
    if isinstance(expr, (tuple, list)):
        return set().union(*(_variables(child) for child in expr[1:]))
    return {expr} if isinstance(expr, str) and _NAME.fullmatch(expr) else set()


def _display_endpoint(value, lower):
    """Short exact rationals; for large ones return a directed binary enclosure."""
    a, b = value.numerator, value.denominator
    if max(abs(a).bit_length(), b.bit_length()) <= 512:
        return str(value)
    shift = abs(a).bit_length() - b.bit_length() - 192
    numerator, denominator = (a, b << shift) if shift >= 0 else (a << -shift, b)
    m = numerator // denominator if lower else -((-numerator) // denominator)
    return {"coefficient": str(m), "power_of_two": shift}


def _bounds(interval):
    return [_display_endpoint(interval[0], True), _display_endpoint(interval[1], False)]


def _verdict(lo, hi, relation):
    if relation in (">", ">="):
        lo, hi = -hi, -lo
        relation = "<" if relation == ">" else "<="
    if relation == "<":
        success, failure = hi < 0, lo >= 0
    elif relation == "<=":
        success, failure = hi <= 0, lo > 0
    elif relation == "=":
        success, failure = lo == hi == 0, hi < 0 or lo > 0
    else:
        raise RuntimeError("unsupported catalog relation")
    return "holds" if success else "fails" if failure else "undetermined"


def _comparison(left, right, relation, enclosure):
    """Compare exponentials on log scale when the original bounds are enormous."""
    lexp = isinstance(left, tuple) and left[0] == "exp"
    rexp = isinstance(right, tuple) and right[0] == "exp"
    scale = "original"
    if lexp or rexp:
        # Verify the real exponent's domain even when positivity alone settles the row.
        for expr in (left, right):
            if isinstance(expr, tuple) and expr[0] == "exp":
                enclosure(expr[1])
        if lexp != rexp:
            other = enclosure(right if lexp else left)
            if other[1] <= 0:
                sign = 1 if lexp else -1
                return {"status": _verdict(sign, sign, relation), "comparison_scale": "sign",
                        "certificate": "exp(real) is strictly positive; the other side is nonpositive",
                        "nonpositive_side_bounds": _bounds(other)}
        if (lexp and rexp) or other[0] > 0:
            left = left[1] if lexp else ("log", left)
            right = right[1] if rexp else ("log", right)
            scale = "natural log of both sides"
    a, b = enclosure(left), enclosure(right)
    # Structurally identical defined expressions share a value on the entire box.
    diff = (Fraction(0), Fraction(0)) if left == right else (a[0]-b[1], a[1]-b[0])
    return {"status": _verdict(*diff, relation), "comparison_scale": scale,
            "lhs_bounds": _bounds(a), "rhs_bounds": _bounds(b), "lhs_minus_rhs": _bounds(diff)}


def _names(raw, label, limit):
    if not isinstance(raw, list) or len(raw) > limit or any(type(x) is not str for x in raw):
        invalid(f"{label} must be an array of at most {limit} names")
    return list(dict.fromkeys(raw))


def scale_budget_probe(parameters, constraints=None, precision=40, derive=None):
    precision = _require_int(precision, "precision", 12, 120)
    if not isinstance(parameters, dict) or len(parameters) > 256:
        invalid("parameters must be an object of at most 256 shared parameter values")
    catalog_names = set(DEFINITIONS) | {"q0"}
    for lhs, _, rhs, _ in _CATALOG.values():
        catalog_names.update(_variables(lhs) | _variables(rhs))
    for expr in DEFINITIONS.values():
        catalog_names.update(_variables(expr))
    unknown = set(parameters) - catalog_names
    if unknown:
        invalid(f"unknown parameters: {', '.join(sorted(unknown))}")
    try:
        env = {key: parse_interval(val) for key, val in parameters.items()}
    except IntervalError as err:
        invalid(str(err))
    definitions = _names(derive, "derive", 32) if derive is not None else []
    for name in definitions:
        if name not in DEFINITIONS or name in env:
            invalid(f"{name}: choose one supplied value or one catalog definition")
    if "phi" in definitions and env.get("q0") != (18480, 18480):
        invalid("derive phi=3840 requires the supplied point q0=18480")

    selected = []
    if constraints is None:
        selected.extend(_CATALOG)
    else:
        for name in _names(constraints, "constraints", 256):
            if name in _CATALOG:
                selected.append(name)
            else:
                block = [key for key in _CATALOG if key.split(".")[0] == name]
                if not block:
                    invalid(f"unknown constraint or block: {name}")
                selected.extend(block)
        if not selected:
            invalid("select at least one constraint or omit constraints for the full catalog")
        if _CHAIN_PARENTS.issubset(selected):
            selected.append(_CHAIN_ID)
    selected = list(dict.fromkeys(selected))

    def expand(expr, trail=()):
        if isinstance(expr, (list, tuple)):
            return (expr[0], *(expand(child, trail) for child in expr[1:]))
        if expr in definitions:
            if expr in trail:
                raise RuntimeError("cyclic source definition")
            return expand(DEFINITIONS[expr], (*trail, expr))
        return expr

    @lru_cache(maxsize=768)
    def enclosure(expr):
        return evaluate(expr, env, precision)

    rows = []
    for key in selected:
        lhs, relation, rhs, source = _CATALOG[key]
        left, right = expand(lhs), expand(rhs)
        row = {"id": key, "lhs": lhs, "relation": relation, "rhs": rhs, "source": source}
        if key == _CHAIN_ID:
            row["derived_from"] = sorted(_CHAIN_PARENTS)
        missing = sorted((_variables(left) | _variables(right)) - env.keys())
        if missing:
            row.update(status="missing", missing=missing)
        else:
            try:
                row.update(_comparison(left, right, relation, enclosure))
                if key == _CHAIN_ID and row["status"] == "undetermined":
                    eps_lo, eps_hi = env["eps"]
                    if eps_lo == eps_hi and eps_lo > 0:
                        # 64 <= n^(p/q) iff 64^q <= n^p for n >= 0. This
                        # separates consecutive huge integer cutoffs even when
                        # their logarithms round to the same precision.
                        n = CONSTRAINTS["p47_1.integer_cutoff"][2]
                        try:
                            exact = _comparison(("pow", 64, eps_lo.denominator),
                                                ("pow", n, eps_lo.numerator), "<=", enclosure)
                        except IntervalLimitError:
                            pass
                        else:
                            row.update(exact, comparison_scale="64^denominator versus floor_nat(y)^numerator")
            except IntervalLimitError as err:
                row.update(status="resource_limit", detail=str(err))
            except IntervalDomainError as err:
                row.update(status="outside_domain", detail=str(err))
            except IntervalIndeterminate as err:
                row.update(status="undetermined", detail=str(err))
        rows.append(row)
    counts = Counter(row["status"] for row in rows)
    # A uniform failure excludes every possible completion of the supplied
    # box, even if some other comparisons are missing or undecided.
    if counts["fails"]:
        status = "excluded"
    elif counts["holds"] == len(rows):
        status = "certified"
    elif counts["missing"]:
        status = "incomplete"
    else:
        status = "undetermined"
    blocks = {key.split(".")[0] for key in selected}
    return {
        "kind": "scale_budget_probe", "status": status, "precision": precision,
        "catalog_source": "Baiying Liu, arXiv:2611.38136v1, and the corresponding local Lean scalar interfaces",
        "standing": "Point or box certificate for the selected scalar comparisons.",
        "input_kind": "point" if env and all(lo == hi for lo, hi in env.values()) else "box" if env else "unspecified",
        "parameters": parameters, "derived": {k: DEFINITIONS[k] for k in definitions},
        "available_definitions": sorted(DEFINITIONS), "counts": dict(counts),
        "scope": {k: note for k, note in SCOPE.items() if k in blocks},
        "quantifiers": "The selected rows form a conjunction, including any selected hypotheses of conditional propositions. A pass holds throughout the supplied box under the selected bindings. A failed row excludes this box from that conjunction. The asymptotic obligation requires fixed strip parameters and a common geometric witness at every later cutoff.",
        "endpoint_encoding": "A large displayed endpoint is coefficient times 2^power_of_two, rounded outward. Row verdicts use the underlying rational bounds.",
        "rows": rows,
    }
