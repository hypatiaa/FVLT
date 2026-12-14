"""Exact finite Hall charges for overlapping cores and saturated rank-2/4/6 scans.

Cores may overlap, touch, or share Hall neighbors. Each core keeps its own
identity-level Hall witness, while the joint audit counts every shared negative
shell once and tests the inclusion-exclusion bound

    jointCharge <= sum(individual charges) + neighborOverlapExcess.
"""

from bisect import bisect_left, bisect_right
from collections import Counter, deque
from dataclasses import dataclass
from math import gcd, isqrt
import json
from pathlib import Path

from engine import ToolError

MAX_CUTOFF = 1_000_000
LOW_RANKS = (2, 4, 6)
HIGH_GROUPS = ((8, 10), (12,), (14,))
DENOMINATOR = 1_000_000
PRODUCT = {"type": "string", "pattern": "^[1-9][0-9]{0,21}$"}
PROPERTIES = {
    "mode": {"type": "string", "enum": ["saved", "check", "search"], "default": "saved"},
    "cutoff": {"type": "integer", "minimum": 1, "maximum": 1_000_000_000,
               "description": "Saved cutoff, or fresh cutoff at most 1,000,000."},
    "cores": {"type": "array", "minItems": 1, "maxItems": 64, "items": {
        "type": "object", "properties": {"startProduct": PRODUCT, "endProduct": PRODUCT},
        "required": ["startProduct", "endProduct"], "additionalProperties": False},
        "description": "Distinct positive rank-4 shell endpoint intervals for fresh check mode. "
                       "Cores may overlap or share Hall neighbors; the joint audit counts shared "
                       "negative shells once."},
    "minimumWidthOverRadius": {"type": "integer", "minimum": 1, "maximum": 1024,
                               "default": 8, "description": "Strict width threshold for search mode."},
    "certificate": {"type": "object", "description": "Previously emitted check-mode witness to verify."},
    "includeCertificate": {"type": "boolean", "default": False,
                           "description": "Return identity-level witnesses for a small fresh check."},
}

UNRESOLVED = (
    "Uniform control of actual signed interior mass against the matched and halo terms on the same intervals.",
    "Total positive charge across arbitrary core families, including gaps at most four radii.",
    "Residual deep demand, band-end collars, and exterior ranks other than rank six.",
)


def _bad(message, code="INVALID_INPUT"):
    raise ToolError(code, message)


def _int(value, lo, hi, label):
    if type(value) is not int or not lo <= value <= hi:
        _bad(f"{label} must be an integer from {lo} through {hi}.")
    return value


def _product(value, cutoff):
    if (type(value) is str and 0 < len(value) <= 22 and value.isascii()
            and value.isdecimal() and value[0] != "0"):
        value = int(value)
    return _int(value, 1, cutoff * cutoff, "Endpoint product")


def _near(a, b, numerator):
    if a > b:
        a, b = b, a
    residual = (b - a) * DENOMINATOR - numerator
    return residual <= 0 or residual * residual <= 4 * a * DENOMINATOR * numerator


def _edge(positive, negative, radius):
    p, n = positive.rank, negative.rank
    allowed = (p == n or (p == 4 and n in (2, 6)) or (p == 8 and n in (6, 10))
               or (p == 10 and n == 8))
    return allowed and _near(positive.product, negative.product, radius)


@dataclass(frozen=True, slots=True)
class Shell:
    q: int
    r: int
    product: int
    rank: int

    def encode(self):
        return [self.q, self.r, self.rank]


def _band(cutoff):
    """Pair in the full squarefree, coprime-six stream before restricting the band."""
    omega = bytearray(cutoff + 1)
    squarefree = bytearray(b"\1") * (cutoff + 1)
    for prime in range(2, cutoff + 1):
        if omega[prime] != 0:
            continue
        for multiple in range(prime, cutoff + 1, prime):
            omega[multiple] += 1
        square = prime * prime
        if square <= cutoff:
            squarefree[square::square] = b"\0" * (cutoff // square)
    positives, negatives = [], []
    pending = None
    half = cutoff // 2
    direct_sum = 0
    for q in range(1, cutoff + 1, 2):
        if not squarefree[q] or q % 3 == 0:
            continue
        sign = 1 - 2 * (omega[q] % 2)
        if q > half:
            direct_sum += sign
        if pending is None:
            pending = q
            continue
        a, pending = pending, None
        if a <= half or omega[a] % 2 != omega[q] % 2:
            continue
        rank = omega[a] + omega[q] - 2 * omega[gcd(a, q)]
        (positives if sign == 1 else negatives).append(Shell(a, q, a * q, rank))
    boundary = direct_sum - 2 * (len(positives) - len(negatives))
    return positives, negatives, boundary


def _limits(values, center, radius):
    """Half-open index interval containing exactly the centers at distance at most R."""
    middle = bisect_left(values, center)
    lo, hi = 0, middle
    while lo < hi:
        pivot = (lo + hi) // 2
        if _near(values[pivot], center, radius):
            hi = pivot
        else:
            lo = pivot + 1
    first = lo
    lo, hi = middle, len(values)
    while lo < hi:
        pivot = (lo + hi) // 2
        if _near(values[pivot], center, radius):
            lo = pivot + 1
        else:
            hi = pivot
    return first, lo


def _charge(signed, halo, high_inside, matched, left, right):
    return {"signedCore": signed, "lowRankHalo": halo, "highNegativesInside": high_inside,
            "highMatched": matched, "highCorrection": high_inside - matched,
            "leftCollar": left, "rightCollar": right, "collarTotal": left + right,
            "fixedCoreCharge": signed - halo + high_inside - matched + left + right}


def _totals(rows):
    return _charge(*(sum(row[key] for row in rows) for key in (
        "signedCore", "lowRankHalo", "highNegativesInside", "highMatched",
        "leftCollar", "rightCollar")))


def _saved(cutoff):
    fixture = json.loads(Path(__file__).with_name("long_core_charge_ledgers.json").read_bytes())
    ledger = fixture["cutoffs"].get(str(cutoff))
    if ledger is None:
        _bad(f"Saved cutoffs are {', '.join(fixture['cutoffs'])}.")
    radius = cutoff * 1151**2
    rows = []
    for row in ledger["cores"]:
        a, b = (int(row[key]) for key in ("startProduct", "endProduct"))
        if a >= b or (rows and (a < int(rows[-1]["endProduct"]) or
                                _near(a, int(rows[-1]["endProduct"]), 16 * radius))):
            _bad("Saved core endpoints are unordered or have overlapping collar ranges.", "HALL_LEDGER")
        groups = row["highGroups"]
        charge = _charge(row["signedCore"], row["lowRankHalo"], row["highNegativesInside"],
                         sum(group["matched"] for group in groups),
                         row["leftCollar"], row["rightCollar"])
        base = row["lowPositivesInside"] - row["lowNeighbors"]
        high = sum(group["deficit"] for group in groups)
        if (any(g["matched"] > min(g["positives"], g["candidateNegatives"]) or
                g["deficit"] != g["positives"] - g["matched"] for g in groups)
                or any(row[key] != charge[key] for key in charge)
                or charge["fixedCoreCharge"] != base + high + charge["collarTotal"]
                or row["savedInteriorCharge"] + charge["collarTotal"] != row["savedCoreCollarCharge"]):
            _bad("Saved rank, matching, or collar counts do not reconcile.", "HALL_LEDGER")
        rows.append(row)
    totals = _totals(rows)
    if (totals["fixedCoreCharge"] != ledger["expectedFixedCoreCharge"]
            or sum(r["savedInteriorCharge"] for r in rows) + ledger["savedFullGraphExteriorCharge"]
            != ledger["savedFullGraphCharge"]):
        _bad("Saved fixed-core or full-graph totals do not reconcile.", "HALL_LEDGER")
    return {"source": "packaged reference ledger replay", "sourceEvidence": fixture["evidence"],
            "cores": rows, "totals": totals, "savedFullGraphCharge": ledger["savedFullGraphCharge"],
            "savedFullGraphExteriorCharge": ledger["savedFullGraphExteriorCharge"],
            "savedFullGraphAllowance": ledger["savedFullGraphAllowance"],
            "savedCoreCollarCharge": sum(row["savedCoreCollarCharge"] for row in rows),
            "evidenceScope": "Integer count reconciliation and geometric separation of saved endpoints."}


def _stream_by_rank(shells, ranks):
    members = [shell for shell in shells if shell.rank in ranks]
    return members, [shell.product for shell in members]


def _collar(positives, pos_centers, negatives, neg_centers, endpoint, radius, left):
    p0, p1 = _limits(pos_centers, endpoint, radius)
    n0, n1 = _limits(neg_centers, endpoint, radius)
    if left:
        selected = positives[p0:bisect_left(pos_centers, endpoint)][::-1]
        get_bounds = lambda p: (_limits(neg_centers, p, radius)[0], n0)
    else:
        selected = positives[bisect_right(pos_centers, endpoint):p1]
        get_bounds = lambda p: (n1, _limits(neg_centers, p, radius)[1])
    best, count, lo, hi = 0, 0, 0, 0
    for i, p in enumerate(selected, 1):
        lower, upper = get_bounds(p.product)
        deficit = i - (upper - lower)
        if deficit > best:
            best, count, lo, hi = deficit, i, lower, upper
    return best, selected[:count], negatives[lo:hi]


def _matching(positives, negatives, radius):
    centers = [shell.product for shell in negatives]
    windows = [_limits(centers, shell.product, radius) for shell in positives]
    owner, partners = {}, {}
    next_neg = 0
    for p, (lo, hi) in enumerate(windows):
        next_neg = max(next_neg, lo)
        if next_neg < hi:
            owner[next_neg], partners[p] = p, next_neg
            next_neg += 1
    # Alternating reachability yields the Hall witness of the same deficit.
    selected = {p for p in range(len(positives)) if p not in partners}
    pending = deque(sorted(selected))
    reached = set()
    successor = list(range(len(negatives) + 1))

    def first_unseen(n):
        while successor[n] != n:
            successor[n] = successor[successor[n]]
            n = successor[n]
        return n

    while pending:
        lo, hi = windows[pending.popleft()]
        n = first_unseen(lo)
        while n < hi:
            if n not in owner:
                _bad("A high-rank augmenting path remains.", "HALL_CERTIFICATE")
            reached.add(n)
            p = owner[n]
            if p not in selected:
                selected.add(p)
                pending.append(p)
            successor[n] = first_unseen(n + 1)
            n = successor[n]
    if len(selected) - len(reached) != len(positives) - len(partners):
        _bad("High-rank Hall witness does not attain the matching bound.", "HALL_CERTIFICATE")
    return ([(positives[p], negatives[n]) for p, n in partners.items()],
            [positives[p] for p in sorted(selected)], [negatives[n] for n in sorted(reached)])


def _neighbors(positives, negatives, radius):
    """Recompute the exact union, comparing the nearest eligible source per rank."""
    sources = {rank: _stream_by_rank(positives, (rank,))[1]
               for rank in {shell.rank for shell in positives}}
    out = set()
    for n in negatives:
        for rank, values in sources.items():
            i = bisect_left(values, n.product)
            for j in (i - 1, i):
                if 0 <= j < len(values):
                    probe = Shell(0, 0, values[j], rank)
                    if _edge(probe, n, radius):
                        out.add(n)
                        break
            if n in out:
                break
    return out


def _check(cutoff, cores, radius, certificate, include_certificate):
    if not isinstance(cores, list) or not 1 <= len(cores) <= 64:
        _bad("Check mode requires 1 through 64 cores.")
    if (certificate is not None or include_certificate) and cutoff > 50_000:
        _bad("Identity-level certificate I/O supports cutoffs through 50,000. Count-level checks support larger cutoffs.")
    positives, negatives, boundary = _band(cutoff)
    all_p = [shell.product for shell in positives]
    all_n = [shell.product for shell in negatives]
    low_p, low_pc = _stream_by_rank(positives, LOW_RANKS)
    low_n, low_nc = _stream_by_rank(negatives, LOW_RANKS)
    p6, p6c = _stream_by_rank(positives, (6,))
    n6, n6c = _stream_by_rank(negatives, (6,))
    anchors = _stream_by_rank(positives, (4,))[1]
    allowed_ranks = {*LOW_RANKS, *(rank for group in HIGH_GROUPS for rank in group)}
    if any(s.rank not in allowed_ranks for stream in (positives, negatives) for s in stream):
        _bad("The regenerated band contains a rank outside the supported charge decomposition.")

    rows, witnesses = [], []
    seen_cores = set()
    selected_counts, neighbor_counts = Counter(), Counter()
    all_selected, all_neighbors = set(), set()
    per_core_neighbors = []
    order = lambda shells: [s.encode() for s in sorted(shells, key=lambda s: s.product)]
    for core in cores:
        if type(core) is not dict or set(core) != {"startProduct", "endProduct"}:
            _bad("Each core requires startProduct and endProduct.")
        a = _product(core["startProduct"], cutoff)
        b = _product(core["endProduct"], cutoff)
        i, j = bisect_left(anchors, a), bisect_right(anchors, b)
        if a >= b or i >= j or anchors[i] != a or anchors[j - 1] != b:
            _bad("Core endpoints must be increasing positive rank-4 shell products.")
        if (a, b) in seen_cores:
            _bad("Duplicate core intervals are not allowed.")
        seen_cores.add((a, b))
        if any(not _near(anchors[k - 1], anchors[k], 4 * radius) for k in range(i + 1, j)):
            _bad("Core anchors contain a gap greater than two radii.")
        p_inside = positives[bisect_left(all_p, a):bisect_right(all_p, b)]
        n_inside = negatives[bisect_left(all_n, a):bisect_right(all_n, b)]
        base = low_p[bisect_left(low_pc, a):bisect_right(low_pc, b)]
        base_targets = low_n[_limits(low_nc, a, radius)[0]:_limits(low_nc, b, radius)[1]]
        n_low_inside = bisect_right(low_nc, b) - bisect_left(low_nc, a)
        left, left_p, left_n = _collar(p6, p6c, n6, n6c, a, radius, True)
        right, right_p, right_n = _collar(p6, p6c, n6, n6c, b, radius, False)
        selected, matching_targets = [*base, *left_p, *right_p], []
        groups = []
        high_witnesses = []
        neg_lo = _limits(all_n, a, radius)[0]
        neg_hi = _limits(all_n, b, radius)[1]
        candidates = negatives[neg_lo:neg_hi]
        for ranks in HIGH_GROUPS:
            demand = _stream_by_rank(p_inside, ranks)[0]
            supply = _stream_by_rank(candidates, ranks)[0]
            matching, hall_p, hall_n = _matching(demand, supply, radius)
            groups.append({"ranks": list(ranks), "positives": len(demand),
                           "candidateNegatives": len(supply), "matched": len(matching),
                           "deficit": len(demand) - len(matching)})
            selected.extend(hall_p)
            matching_targets.extend(hall_n)
            if include_certificate or certificate is not None:
                high_witnesses.append({
                    "ranks": list(ranks),
                    "matching": [[p.encode(), n.encode()] for p, n in matching],
                    "hallPositives": [s.encode() for s in hall_p],
                    "hallNeighbors": [s.encode() for s in hall_n],
                })
        expected = [*base_targets, *left_n, *right_n, *matching_targets]
        neighbors = _neighbors(selected, candidates, radius)
        # The two collars can extend beyond the core's one-radius candidate range.
        broad_lo = _limits(all_n, a, 4 * radius)[0]
        broad_hi = _limits(all_n, b, 4 * radius)[1]
        neighbors.update(_neighbors(left_p + right_p, negatives[broad_lo:broad_hi], radius))
        if neighbors != set(expected) or len(neighbors) != len(expected):
            _bad("The exact union disagrees with the disjoint payment ledger.", "HALL_CERTIFICATE")
        selected_counts.update(selected)
        neighbor_counts.update(neighbors)
        all_selected.update(selected)
        all_neighbors.update(neighbors)
        per_core_neighbors.append(neighbors)
        terms = _charge(len(p_inside) - len(n_inside), len(base_targets) - n_low_inside,
                        len(n_inside) - n_low_inside, sum(g["matched"] for g in groups),
                        left, right)
        if terms["fixedCoreCharge"] != len(selected) - len(neighbors):
            _bad("The direct Hall witness disagrees with the decomposed charge.", "HALL_CERTIFICATE")
        row = {"startProduct": str(a), "endProduct": str(b), **terms, "highGroups": groups,
               "positiveWitnessSize": len(selected), "neighborUnionSize": len(neighbors)}
        rows.append(row)
        if include_certificate or certificate is not None:
            witnesses.append({"startProduct": str(a), "endProduct": str(b),
                              "selected": order(selected), "neighbors": order(neighbors),
                              "highGroups": high_witnesses})
    shared_neighbors = {n for n, count in neighbor_counts.items() if count > 1}
    for row, core_neighbors in zip(rows, per_core_neighbors):
        row["sharedNeighborCount"] = sum(1 for n in core_neighbors if neighbor_counts[n] > 1)
    neighbor_overlap_excess = sum(neighbor_counts.values()) - len(all_neighbors)
    selected_overlap_excess = sum(selected_counts.values()) - len(all_selected)
    sum_individual = sum(row["fixedCoreCharge"] for row in rows)
    joint_charge = len(all_selected) - len(all_neighbors)
    joint_bound = sum_individual + neighbor_overlap_excess
    joint = {
        "positiveWitnessSize": len(all_selected),
        "neighborUnionSize": len(all_neighbors),
        "fixedCoreCharge": joint_charge,
        "sumIndividualCharge": sum_individual,
        "sharedNeighborCount": len(shared_neighbors),
        "neighborOverlapExcess": neighbor_overlap_excess,
        "selectedOverlapExcess": selected_overlap_excess,
        "bound": joint_bound,
        "boundSlack": joint_bound - joint_charge,
        "boundCheck": ("passed" if joint_charge <= joint_bound
                       and joint_bound - joint_charge == selected_overlap_excess else "failed"),
    }
    result = {"source": "fresh finite Möbius-band computation", "boundaryPayment": boundary,
              "cores": rows, "totals": _totals(rows), "neighborIdentityCheck": "passed",
              "neighborOverlapCheck": ("disjoint" if not shared_neighbors
                                       else "shared_counted_once"),
              "sharedNeighborCount": len(shared_neighbors),
              "sharedNeighborExamples": order(shared_neighbors)[:16],
              "joint": joint}
    if include_certificate or certificate is not None:
        generated = {"version": 1, "cutoff": cutoff, "cores": witnesses}
        if certificate is not None:
            if not isinstance(certificate, dict) or json.dumps(certificate, sort_keys=True) != (
                    json.dumps(generated, sort_keys=True)):
                _bad("The supplied canonical certificate disagrees with the regenerated witness.",
                     "HALL_CERTIFICATE")
            result["suppliedCertificateCheck"] = "passed"
        if include_certificate:
            result["certificate"] = generated
    return result


def _collar_peaks(anchors, positives, negatives, radius, direction):
    """Rolling prefix maxima, in an outward-oriented coordinate."""
    if direction == -1:
        anchors = [-a for a in reversed(anchors)]
        positives = [-p for p in reversed(positives)]
        negatives = [-n for n in reversed(negatives)]

    def reaches(n, c):
        return n <= c or _near(abs(n), abs(c), radius)

    objective = []
    n = 0
    for p in positives:
        while n < len(negatives) and reaches(negatives[n], p):
            n += 1
        objective.append(len(objective) + 1 - n)
    start = finish = n = 0
    queue = deque()
    peaks = []
    for anchor in anchors:
        while start < len(positives) and positives[start] <= anchor:
            start += 1
        while n < len(negatives) and reaches(negatives[n], anchor):
            n += 1
        while finish < len(positives) and reaches(positives[finish], anchor):
            while queue and objective[queue[-1]] <= objective[finish]:
                queue.pop()
            queue.append(finish)
            finish += 1
        while queue and queue[0] < start:
            queue.popleft()
        peaks.append(max(0, objective[queue[0]] - start + n) if queue else 0)
    return peaks if direction == 1 else peaks[::-1]


def _search(cutoff, radius, minimum_width):
    positives, negatives, boundary = _band(cutoff)
    # Match the evidence scan's two-radius buffer at the exact band ends.
    anchors = [s.product for s in positives if s.rank == 4
               and not _near(4 * s.product, cutoff**2, 16 * radius)
               and not _near(s.product, cutoff**2, 4 * radius)]
    p = _stream_by_rank(positives, LOW_RANKS)[1]
    n = _stream_by_rank(negatives, LOW_RANKS)[1]
    p6 = _stream_by_rank(positives, (6,))[1]
    n6 = _stream_by_rank(negatives, (6,))[1]
    left = _collar_peaks(anchors, p6, n6, radius, -1)
    right = _collar_peaks(anchors, p6, n6, radius, 1)
    bounds = [(bisect_left(p, a), bisect_right(p, a), *_limits(n, a, radius)) for a in anchors]
    best_core = best_joint = best_open = best_joint_open = None
    enter = eligible = core_positive = joint_positive = changed = 0
    threshold = minimum_width**2 * radius
    for j, b in enumerate(anchors):
        if j and not _near(anchors[j - 1], b, 4 * radius):
            enter = j
            best_open = best_joint_open = None
        while enter < j and not _near(anchors[enter], b, threshold):
            p0, _, n0, _ = bounds[enter]
            opening = n0 - p0
            if best_open is None or opening > best_open[0]:
                best_open = (opening, enter)
            if best_joint_open is None or opening + left[enter] > best_joint_open[0]:
                best_joint_open = (opening + left[enter], enter)
            enter += 1
        if best_open is None:
            continue
        _, p1, _, n1 = bounds[j]
        raw = best_open[0] + p1 - n1
        joint = best_joint_open[0] + p1 - n1 + right[j]
        if best_core is None or raw > best_core[0]:
            best_core = raw, best_open[1], j
        if best_joint is None or joint > best_joint[0]:
            best_joint = joint, best_joint_open[1], j
        eligible += 1
        core_positive += raw > 0
        joint_positive += joint > 0
        changed += raw <= 0 < joint

    def describe(witness):
        if witness is None:
            return None
        score, i, j = witness
        return {"charge": score, "startProduct": str(anchors[i]), "endProduct": str(anchors[j]),
                "lowPositivesInside": bounds[j][1] - bounds[i][0],
                "lowNeighbors": bounds[j][3] - bounds[i][2], "leftCollar": left[i],
                "rightCollar": right[j]}

    return {"source": "fresh finite Möbius-band computation",
            "scope": "one saturated rank-2/4/6 core with optional rank-6 collars",
            "boundaryPayment": boundary, "minimumWidthOverRadius": minimum_width,
            "positiveRankFourEndpoints": len(anchors), "eligibleCloses": eligible,
            "corePositiveCloses": core_positive, "jointPositiveCloses": joint_positive,
            "collarSignChanges": changed, "bestCore": describe(best_core),
            "bestJoint": describe(best_joint)}


def long_core_charge(mode="saved", cutoff=None, cores=None, minimumWidthOverRadius=8,
                     certificate=None, includeCertificate=False):
    """Replay saved counts, check a fixed core family, or scan low-rank endpoints."""
    if mode not in ("saved", "check", "search"):
        _bad("Mode must be saved, check, or search.")
    if type(includeCertificate) is not bool:
        _bad("includeCertificate must be a boolean.")
    if cutoff is None:
        cutoff = 259_573_633 if mode == "saved" else MAX_CUTOFF if mode == "search" else None
    cutoff = _int(cutoff, 1, 1_000_000_000 if mode == "saved" else MAX_CUTOFF, "Cutoff")
    width = _int(minimumWidthOverRadius, 1, 1024, "minimumWidthOverRadius")
    if mode != "check" and (cores is not None or certificate is not None or includeCertificate):
        _bad("Cores and certificate options require check mode.")
    if mode != "search" and width != 8:
        _bad("minimumWidthOverRadius applies to search mode.")
    radius = cutoff * 1151**2
    result = {"mode": mode, "cutoff": cutoff, "policy": 3,
              "radiusSquared": {"numerator": radius, "denominator": DENOMINATOR},
              "units": "Hall shells", "unresolvedTerms": list(UNRESOLVED)}
    if mode == "saved":
        detail = _saved(cutoff)
    elif mode == "check":
        detail = _check(cutoff, cores, radius, certificate, includeCertificate)
    else:
        detail = _search(cutoff, radius, width)
    return {**result, **detail}
