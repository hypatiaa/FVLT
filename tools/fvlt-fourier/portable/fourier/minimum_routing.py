"""Exact capacitated exchange along prime axes, with a residual certificate."""
from crystal_clip import divisors
from engine import ToolError, _require_int

BALANCES = [-6274, -5912, 19345, -7885, 8393, -4476, -5252, 3877,
            1213, -10022, -1647, 2926, -5874, 3248, 3772, -1739]
VECTOR = {"type": "array", "maxItems": 32, "items": {"type": "integer"}}
PROPERTIES = {
    "policy": {"type": "string", "enum": ["free", "fixed"]},
    "primes": {"type": "array", "maxItems": 5, "items": {"type": "integer"}},
    "balances": VECTOR, "reserves": VECTOR, "survivors": VECTOR,
}


def vector(values, size, lo=0):
    if not isinstance(values, list) or len(values) != size:
        raise ToolError("INVALID_ARGUMENT", f"Expected {size} entries in bit-mask order")
    return [_require_int(v, "entry", lo, 10**9) for v in values]


def residual(arcs, flow):
    for i, (u, v, cap, cost) in enumerate(arcs):
        if flow[i] < cap:
            yield u, v, cap-flow[i], cost, i, 1
        if flow[i]:
            yield v, u, flow[i], -cost, i, -1


def shortest(edges, size, source=None):
    # With no source, add a virtual zero-cost source to every vertex.
    dist = [0 if source is None or i == source else None for i in range(size)]
    parent = [None]*size
    for _ in range(size):
        changed = False
        for edge in edges:
            u, v, _, cost, _, _ = edge
            if dist[u] is not None and (dist[v] is None or dist[u]+cost < dist[v]):
                dist[v] = dist[u]+cost
                parent[v] = edge
                changed = True
        if not changed:
            return dist, parent
    raise ArithmeticError("Negative residual cycle")


def solve(arcs, source, sink, target):
    flow = [0]*len(arcs)
    sent = 0
    while sent < target:
        dist, parent = shortest(list(residual(arcs, flow)), sink+1, source)
        if dist[sink] is None:
            side = [i for i, d in enumerate(dist) if d is not None]
            cut = sum(c for u, v, c, _ in arcs if u in side and v not in side)
            if cut != sent:
                raise ArithmeticError("Cut mismatch")
            return flow, sent, {"source_side": side, "cut_capacity": cut}
        path = []
        v = sink
        while v != source:
            path.append(parent[v])
            v = parent[v][0]
        amount = min(edge[2] for edge in path)
        for _, _, _, _, index, direction in path:
            flow[index] += direction*amount
        sent += amount
    edges = list(residual(arcs, flow))
    potential, _ = shortest(edges, sink+1)
    if any(cost+potential[u]-potential[v] < 0 for u, v, _, cost, _, _ in edges):
        raise ArithmeticError("Dual mismatch")
    return flow, sent, {"potential": potential}


def minimum_routing(policy="free", primes=None, balances=None, reserves=None, survivors=None):
    if policy not in ("free", "fixed") or (policy == "free" and survivors is not None):
        raise ToolError("INVALID_ARGUMENT", "Use fixed policy to prescribe survivors")
    fixture = primes is None and balances is None and reserves is None
    if fixture:
        primes = [5, 7, 11, 13]
        balances = BALANCES
        reserves = [7135, 1223] + [0]*14
        if policy == "fixed" and survivors is None:
            survivors = [0]*16
            survivors[9] = 6307
    if not isinstance(primes, list) or len(primes) > 5:
        raise ToolError("INVALID_ARGUMENT", "Supply at most five prime axes")
    labels = [str(d) for d, _ in divisors(primes)]
    size = len(labels)
    balances = vector(balances, size, -10**9)
    reserves = vector(reserves, size)
    positive = [max(0, r) for r in balances]
    negative = [max(0, -r) for r in balances]
    target = sum(positive)
    demand = negative
    if policy == "fixed":
        z = vector(survivors, size)
        demand = [n-s for n, s in zip(negative, z)]
        if min(demand) < 0 or sum(demand) != target:
            raise ToolError("INVALID_ARGUMENT", "Fixed survivors must fit negative rows and balance supply")
    source = 2*size
    sink = source+1
    arcs = []
    for i in range(size):
        entry = 2*i
        out = entry+1
        arcs.extend([(source, out, positive[i], 0), (entry, sink, demand[i], 0),
                     (entry, out, reserves[i], 1)])
        for bit in range(len(primes)):
            arcs.append((out, 2*(i ^ (1 << bit)), target, 0))
    flow, sent, certificate = solve(arcs, source, sink, target)
    net = [0]*(sink+1)
    links = []
    opened = [0]*size
    left = negative.copy()
    for (u, v, cap, cost), f in zip(arcs, flow):
        if not 0 <= f <= cap:
            raise ArithmeticError("Capacity mismatch")
        net[u] += f
        net[v] -= f
        if v == sink:
            left[u//2] -= f
        elif cost:
            opened[u//2] = f
        elif u != source and f:
            links.append([labels[u//2], labels[v//2], f])
    if net != [0]*source+[sent, -sent] or sum(a[2] for a in links) != sent+sum(opened):
        raise ArithmeticError("Flow conservation mismatch")
    certificate["arcs"] = [list(a)+[f] for a, f in zip(arcs, flow)]
    result = dict(policy=policy, rows=labels, balances=balances, reserves=reserves,
                  feasible=sent == target, required=target, routed=sent, links=links,
                  certificate=certificate, scope="Finite row capacities and unrestricted adjacent-row partners.")
    if fixture:
        result["fixture_x"] = 70750000000
    if sent == target:
        result.update(minimum_reopenings=sum(opened), reopened_by_row=opened, survivors=left,
                      cross_links=sent+sum(opened))
    return result
