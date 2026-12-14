"""Liu v1 §44.1 pairing checks at a fixed arrow, twist, and embedding."""
from fractions import Fraction

from transfer import gaussian_scalar_reader, invalid


RATIONAL = {"type": ["integer", "string"]}
VALUE = {"oneOf": [RATIONAL, {"type": "array", "minItems": 1, "maxItems": 32,
                              "items": RATIONAL}]}
LABEL = {"type": "string", "minLength": 1, "maxLength": 256}


def record(properties, required=()):
    return {"type": "object", "properties": properties, "required": list(required),
            "additionalProperties": False}


CONTEXT = ("tuple", "arrow", "twist", "embedding", "source")
PAIR = record({"x": LABEL, "y": LABEL, "target_pair": VALUE, "comparison_pair": VALUE,
               "return_pair": VALUE}, ("x", "y"))
ROUTE_PROPERTIES = {
    "context": record(dict.fromkeys(CONTEXT, LABEL), CONTEXT),
    "minpoly": {"type": "array", "minItems": 2, "maxItems": 33, "items": RATIONAL,
                "description": "Monic irreducible polynomial over Q, constant term first. Default X²+1."},
    "scale": record({"w0": {"type": "integer", "minimum": 1},
                     "B_xi": {"type": "integer", "minimum": 1}, "C": VALUE}),
    "pairs": {"type": "array", "minItems": 1, "maxItems": 256, "items": PAIR},
}


def checked_record(value, schema, label):
    if not isinstance(value, dict) or set(value) - set(schema["properties"]):
        invalid(f"Invalid fields in {label}")
    if set(schema["required"]) - set(value):
        invalid(f"Missing required fields in {label}: {sorted(set(schema['required']) - set(value))}")
    return value


def check_label(value, name):
    if not isinstance(value, str) or not value.strip() or len(value) > 256:
        invalid(f"{name} must be a nonblank label of at most 256 characters")


class PowerBasis:
    """Exact Q[T]/(f) arithmetic; supplied values already include all conjugations."""
    def __init__(self, polynomial):
        self.rational = gaussian_scalar_reader()
        if not isinstance(polynomial, list) or not 2 <= len(polynomial) <= 33:
            invalid("minpoly requires 2 to 33 rational coefficients, constant term first")
        self.f = [self.rational(a) for a in polynomial]
        if self.f[-1] != 1:
            invalid("minpoly must be monic")
        if len(self.f) > 2 and self.f != [1, 0, 1]:
            try:
                from sympy import Poly, QQ, symbols
            except ImportError:
                invalid("Install sympy in the inspector interpreter to check this number field")
            if not Poly.from_list(list(reversed(self.f)), symbols("T"), domain=QQ).is_irreducible:
                invalid("minpoly must be irreducible over Q")

    def read(self, value):
        coefficients = value if isinstance(value, list) else [value]
        if not 1 <= len(coefficients) < len(self.f):
            invalid("A field element needs 1 to degree(minpoly) rational coefficients")
        return [self.rational(a) for a in coefficients] + [Fraction(0)] * (
            len(self.f) - 1 - len(coefficients))

    def mul(self, a, b):
        degree = len(a)
        product = [Fraction(0)] * (2 * degree - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                product[i + j] += x * y
        for k in range(len(product) - 1, degree - 1, -1):
            for i in range(degree):
                product[k - degree + i] -= product[k] * self.f[i]
        return product[:degree]


def liu_first_arrow(**args):
    checked_record(args, record(ROUTE_PROPERTIES), "liu_first_arrow")
    report = {
        "route": "Liu v1 Propositions 5.1–5.2, §34.2 and §44.1 (p. 530)",
        "tuple_adapter": "LiuTierA.shared_tuple_completion",
        "conditional_theorem": "LiuTierBMechanisms.first_arrow_injective_of_perturbation",
        "source_sha256": {
            "LiuTupleCompletionAdapter.lean": "216a0cae2c629d3c52fb57511380479e9e2ac814e70a4f51d3c80b2ac8c77163",
            "LiuTierBMechanisms.lean": "4dd75b5ae098eded7fdebcdf0c9f97c853b5144dbb9a226cfbd7ad5f687c005b"},
        "coordinate_free_test": {
            "declaration": "FVLT.LiuFirstArrow.weighted_iff_return_at",
            "source": "LiuFirstArrowPairing.lean",
            "scope": "For fixed y and all source x, given the adjoint identity and nonzero "
                     "w0 and B_xi, the weighted Gram identity is equivalent to "
                     "B_i y = C_i/(w0 B_xi) V_i y. Liu derives this return from Gram in "
                     "section 44.1; using it as evidence requires an independent derivation."},
        "actual_first_arrow": "open",
        "obligations": {
            "hGram": "w0 B_xi <A_i x,A_i y> = C_i <x,V_i y>, for all x,y in W",
            "hc": "C_i / B_xi is nonzero at the chosen twist and embedding",
            "hV": "||V_i y - y|| <= ||y||/2 for all y in W",
            "hB": "<x,B_i y> = <A_i x,A_i y> for all x,y in W"},
        "section": "https://arxiv.org/pdf/2611.38136v1#page=530",
        "standing": "Finite tests on caller-supplied pairings at one identification. "
                    "The pinned package supplies an existential tuple and no evaluated Petersson pairs.",
        "first_observation": "Choose one actual marked lift y and one source test vector x. "
                             "At the same twist and embedding, independently evaluate "
                             "<A_i x,A_i y> and <x,V_i y>, and identify w0, B_xi and C_i."}
    field = PowerBasis(args.get("minpoly", [1, 0, 1]))
    if "context" in args:
        ctx = checked_record(args["context"], ROUTE_PROPERTIES["context"], "context")
        for key, label in ctx.items():
            check_label(label, key)
        report["context"] = ctx
    scale = checked_record(args.get("scale", {}), ROUTE_PROPERTIES["scale"], "scale")
    for key in ("w0", "B_xi"):
        if key in scale and (type(scale[key]) is not int or scale[key] < 1):
            invalid(f"{key} must be a positive integer")
    c = field.read(scale["C"]) if "C" in scale else None
    if c is not None and not any(c):
        invalid("C must be nonzero")
    missing = [key for key in ("context", "pairs") if key not in args]
    missing.extend("scale." + key for key in ("w0", "B_xi", "C") if key not in scale)
    report["missing_for_weighted_test"] = missing
    checks = (("weighted_gram", "target_pair", "comparison_pair"),
              ("adjoint_return", "target_pair", "return_pair"),
              ("scaled_return", "return_pair", "comparison_pair"))
    if "pairs" not in args:
        for name, left, right in checks:
            report[name] = {"status": "missing_inputs", "checked": 0,
                            "pairings_needed": [left, right]}
        return report
    if "context" not in args:
        invalid("Identify the shared tuple, arrow, twist, embedding and data source in context")
    pairs = args["pairs"]
    if not isinstance(pairs, list) or not 1 <= len(pairs) <= 256:
        invalid("Supply 1 to 256 selected pairs per call")
    outcomes = {k: {"checked": 0, "missing_pairs": [], "first_difference": None}
                for k, _, _ in checks}
    seen = set()
    for i, pair in enumerate(pairs):
        checked_record(pair, PAIR, f"pairs[{i}]")
        address = (pair["x"], pair["y"])
        for label in address:
            check_label(label, "vector")
        if address in seen:
            invalid("Repeated ordered pair within one call")
        seen.add(address)
        values = {k: field.read(v) for k, v in pair.items() if k not in ("x", "y")}
        for name, left, right in checks:
            outcome = outcomes[name]
            absent = [k for k in (left, right) if k not in values]
            if absent:
                outcome["missing_pairs"].append({"index": i, "fields": absent})
            if absent or (name != "adjoint_return" and missing):
                continue
            lhs, rhs = values[left], values[right]
            if name != "adjoint_return":
                lhs = [a * scale["w0"] * scale["B_xi"] for a in lhs]
                rhs = field.mul(c, rhs)
            outcome["checked"] += 1
            if lhs != rhs and outcome["first_difference"] is None:
                outcome["first_difference"] = {"x": address[0], "y": address[1],
                    "lhs": list(map(str, lhs)), "rhs": list(map(str, rhs))}
    for name, outcome in outcomes.items():
        if outcome["first_difference"]:
            status = "unequal_on_supplied_pair"
        elif outcome["checked"] == len(pairs):
            status = "equal_on_supplied_pairs"
        else:
            status = "missing_inputs"
        report[name] = dict(status=status, **outcome)
    return report
