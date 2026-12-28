"""Exact finite orbit obstruction checks for FVLT. Standard library only."""
from collections import Counter
from fractions import Fraction
from math import gcd
import hashlib
import json

LIMIT = 10**12


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def integer(x, low=1, high=LIMIT):
    return type(x) is int and low <= x <= high


def rows(data, size, maximum):
    require(type(data) is list and 1 <= len(data) <= maximum and
            all(type(r) is list and len(r) == size and
                all(integer(x, -LIMIT) for x in r) for r in data),
            "Expected bounded integer rows of the documented size.")


def alignment(terms):
    # Each term is sign * exp(2 pi i * frequency * turns).
    d = 0
    for _, k in terms:
        d = gcd(d, k)
    if all(s == 1 for s, _ in terms):
        return {"reachable": True, "turns": "0"}
    if d and all(s == (1 if (k // d) % 2 == 0 else -1) for s, k in terms):
        return {"reachable": True, "turns": str(Fraction(1, 2*d))}
    return {"reachable": False, "reason": "incompatible normalized frequency parities"}


def graph_data(nodes, edges):
    rows(nodes, 2, 4096)
    rows(edges, 3, 8192)
    require(all(abs(s) == 1 for s, _ in nodes), "Signs must be +1 or -1.")
    parent = list(range(len(nodes)))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    seen, tree, chords, terms = set(), [], [], []
    for e, (gap, i, j) in enumerate(edges):
        require(gap > 0 and 0 <= i < j < len(nodes), "Use [gap,i,j] with gap>0 and 0<=i<j<n.")
        require((i, j) not in seen, "An unordered pair was charged twice.")
        seen.add((i, j))
        a, b = root(i), root(j)
        if a == b:
            chords.append(e)
        else:
            parent[b] = a
            tree.append(e)
        s, k = nodes[i]
        t, l = nodes[j]
        terms.append((gap, s*t, k-l))
    # A forest plus chord determines one independent cycle per chord.
    graph = dict(vertices=len(nodes), edges=len(edges), components=len(nodes)-len(tree),
                 forestEdges=len(tree), cycleRank=len(chords), chordExamples=chords[:8],
                 signConstraint="At sign-valued phases every cycle product is +1.")
    return graph, terms


def orbit_guard(operation="orbit", **args):
    """Check finite exceptional-gap and joint budgets under integer-frequency rotation. orbit uses nodes [sign,frequency] and edges [gap,i,j] (0-based i<j, each pair once). occupation uses trusted [gap,signed sum,pair count] rows for the squarefree Möbius occupation lift. Supply positive Y,G,g with g<=G. Reports exact witnesses, never a uniform arithmetic proof."""
    fields = {"orbit": {"nodes", "edges"}, "occupation": {"gaps"}}
    require(operation in fields and set(args) == fields[operation] | {"Y","G","g"},
            "Supply Y,G,g and exactly the fields for this operation.")
    Y, G, g = (args[x] for x in ("Y","G","g"))
    require(all(integer(x) for x in (Y,G,g)) and g <= G, "Require 1<=g<=G and Y>0.")
    digest = hashlib.sha256(json.dumps([operation,args],sort_keys=True,
                                      separators=(",",":")).encode()).hexdigest()
    result = dict(tool="OrbitGuard", version=1, inputSHA256=digest,
                  scope="Supplied finite support only. No uniform theorem or cone certificate.",
                  threshold=str(Fraction(Y,G*g)), cap=G)
    base, upper = Counter(), Counter()
    if operation == "occupation":
        rows(args["gaps"], 3, 512)
        for t, f, u in args["gaps"]:
            require(t > 0 and t not in upper and abs(f) <= u and (u-f)%2 == 0,
                    "Require distinct positive gaps, count>=abs(sum), equal parity.")
            base[t], upper[t] = f, u
        result["assumption"] = "Conditional on supplied pair counts and signs mu=(-1)^Omega. Support not independently verified."
        probes = [("0",base),("1/2",upper)]
    else:
        graph, terms = graph_data(args["nodes"], args["edges"])
        result["graph"] = graph
        result["allNodesPositive"] = alignment(args["nodes"])
        result["allPairProductsPositive"] = alignment([(s,k) for _,s,k in terms])
        d = 0
        for t, s, k in terms:
            base[t] += s
            upper[t] += 1
            d = gcd(d,k)
        require(len(upper)<=512, "Use at most 512 distinct gaps.")
        probes = [("0",base)]
        if d:
            other = Counter()
            for t,s,k in terms:
                other[t] += -s if (k//d)%2 else s
            probes.append((str(Fraction(1,2*d)),other))

    def score(values):
        order = sorted(values, key=lambda t: (-values[t],t))
        bad = [t for t in order if G*g*values[t] > Y]
        best = order[:G+1]
        joint = None
        if len(best) == G+1:
            margin = (G+1)*Y-G*g*sum(values[t] for t in best)
            joint = dict(gaps=best, margin=str(margin), violated=margin<0)
        return dict(exceptionCount=len(bad), exceptionalGaps=bad,
                    countViolated=len(bad)>G, worstJoint=joint)

    tested = [dict(turns=r, **score(v)) for r,v in probes]
    bound = score(upper)
    def verdict(violates):
        if any(violates(v) for v in tested):
            return "witness"
        if not violates(bound):
            return "bounded_on_supplied_orbit"
        return "unresolved"
    result.update(probes=tested, pairCountEnvelope=bound,
                  countStatus=verdict(lambda v:v["countViolated"]),
                  jointStatus=verdict(lambda v:bool(v["worstJoint"] and v["worstJoint"]["violated"])))
    return result


def install(wire, register):
    def call(**kw):
        try:
            return orbit_guard(**kw)
        except ValueError as ex:
            raise wire.engine.ToolError("INVALID_ARGUMENT",str(ex)) from None
    call.__doc__ = orbit_guard.__doc__
    def table(n,k):
        return dict(type="array",minItems=1,maxItems=n,items=dict(type="array",
                    minItems=k,maxItems=k,items=dict(type="integer",minimum=-LIMIT,maximum=LIMIT)))
    number = dict(type="integer",minimum=1,maximum=LIMIT)
    register("OrbitGuard",call,["orbit","occupation"],Y=number,G=number,g=number,
             nodes=table(4096,2),edges=table(8192,3),gaps=table(512,3))
    wire.TOOLS[-1]["inputSchema"]["required"] = ["Y","G","g"]
