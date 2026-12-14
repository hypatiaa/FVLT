"""OS-entropy draws and optional exact FVLT rosette contacts."""
from secrets import SystemRandom

from engine import divisors_from_factors, factorize
from transfer import invalid


PROPERTIES = {
    "mode": {"type": "string", "enum": ["int", "coin", "dice", "choice", "sample", "shuffle"]},
    "low": {"type": "integer"}, "high": {"type": "integer"},
    "count": {"type": "integer", "minimum": 1, "maximum": 128,
              "description": "Independent repetitions."},
    "dice": {"type": "integer", "minimum": 1, "maximum": 1000},
    "sides": {"type": "integer", "minimum": 1},
    "items": {"type": "array", "maxItems": 1024, "items": {"type": "string"}},
    "k": {"type": "integer", "minimum": 0},
    "rosette": {"type": "boolean", "description": "Include divisor contact rings for integer draws in 1..10^12."},
}


def contacts(value):
    if not 1 <= value <= 10**12:
        return {"status": "outside rosette range"}
    order, window = 1, 1
    while window + 1 < value:
        order += 1
        window *= order
    rings = [{"ring": d, "phi3": window + 1 - d,
              "ray": "+real" if ((d - 1) * value) % (2*d) == 0 else "-real"}
             for d in divisors_from_factors(factorize(value))]
    return {"factorial_order": order, "contacts": rings}


def random_pick(mode="int", count=1, **options):
    allowed = {"int": {"low", "high", "rosette"}, "coin": set(), "dice": {"dice", "sides"},
               "choice": {"items"}, "sample": {"items", "k"}, "shuffle": {"items"}}
    if mode not in allowed or options.keys() - allowed[mode]:
        invalid("Unknown mode or unsupported option for this draw")
    rng = SystemRandom()
    items = options.get("items", [])
    if mode in ("choice", "sample", "shuffle") and "items" not in options:
        invalid("Supply the items to draw from")
    if mode == "choice" and not items:
        invalid("choice requires at least one item")
    if mode == "sample" and not 0 <= options.get("k", -1) <= len(items):
        invalid("Supply k between zero and the number of items")
    low, high = options.get("low", 1), options.get("high", 100)
    if low > high:
        invalid("low must not exceed high")
    size = {"sample": options.get("k", 0), "shuffle": len(items),
            "dice": options.get("dice", 1)}.get(mode, 1)
    if count * max(1, size) > 4096 or count * sum(len(x) for x in items) > 262144:
        invalid("Draw exceeds the per-call output budget")
    results = []
    for _ in range(count):
        if mode == "int":
            value = rng.randint(low, high)
            draw = {"value": value, "rosette": contacts(value)} if options.get("rosette") else value
        elif mode == "dice":
            rolls = [rng.randint(1, options.get("sides", 6)) for _ in range(size)]
            draw = {"rolls": rolls, "total": sum(rolls)}
        elif mode == "coin":
            draw = rng.choice(["heads", "tails"])
        elif mode == "choice":
            draw = rng.choice(items)
        else:
            draw = rng.sample(items, size)
        results.append(draw)
    return {"mode": mode, "source": "OS entropy via SystemRandom", "draws": results}
