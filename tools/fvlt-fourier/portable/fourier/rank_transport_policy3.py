"""Load pinned policy-3 point receipts and invoke the archived native solver."""

import gzip
from hashlib import sha256
from math import isqrt
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from engine import ToolError


PROFILES = {
    "checkpoints.tsv": "4d856dbf75ef44e8b743b553db36bfe76e4566fc0bbb0bf8903b4a1e8e75dd58",
    "tight-points.tsv": "49e445d6de3db9edcb53fecc00dbbfad2812d7973f5b232e20ed4b814bd098a2",
    "sweep-witnesses.tsv": "fac2b95b56c309857953f774e37417e89022a80db9522882e196f108dcda1ff1",
}
INDEPENDENT = "41a7c65945bac1d2a5a72a86676a42c919aed6a879a00b9e7e4b24f5b275a1b4"
ROOT = Path(__file__).resolve().parent


def _read_receipt(name, expected_sha256):
    path = ROOT / f"rank_transport_policy3_{name}.gz"
    try:
        raw = gzip.decompress(path.read_bytes())
    except (OSError, EOFError) as exc:
        raise ToolError("TRANSPORT_ERROR", f"Could not read policy-3 receipt {path.name}.") from exc
    if sha256(raw).hexdigest() != expected_sha256:
        raise ToolError("TRANSPORT_ERROR", f"Policy-3 receipt digest mismatch for {path.name}.")
    return raw.decode("ascii")


def _allowed(positive, negative):
    return positive == negative or (positive, negative) in {(4, 2), (4, 6), (8, 6), (8, 10), (10, 8)}


def _parse_point(profile, cutoff):
    point = signed = None
    done = False
    ranks, hall, flows = {}, {}, {}
    for line in profile.splitlines():
        kind, x, *row = line.split()
        if int(x) != cutoff:
            continue
        if kind == "point":
            point = list(map(int, row))
        elif kind == "signed":
            signed = list(map(int, row))
        elif kind == "rank":
            rank, p, n, reachable, neighbors, *_ = map(int, row)
            ranks[rank] = {"positive": p, "negative": n}
            hall[rank] = {"positive_reachable": reachable, "negative_neighbors": neighbors}
        elif kind == "flow":
            p_rank, n_rank, amount = map(int, row)
            flows[p_rank, n_rank] = amount
        elif kind == "done":
            done = True
    if point is None:
        return None
    if not done or signed is None:
        raise ToolError("TRANSPORT_ERROR", "Incomplete policy-3 point profile.")
    p, n, absolute_boundary, matching, weight, budget, defect, allowance, unrestricted_defect, _, rank4_defect = point
    signed_remainder, boundary = signed
    if not (
        0 <= matching <= min(p, n)
        and 0 <= unrestricted_defect <= defect and 0 <= rank4_defect <= defect
        and budget == isqrt(cutoff) and absolute_boundary == abs(boundary)
        and signed_remainder == 2 * (p - n) + boundary
        and defect == p - matching
        and allowance == min(p, (budget - 2 * (n - p) - absolute_boundary) // 4)
        and weight == 2 * (p + n - 2 * matching) + absolute_boundary
        and sum(amount for amount in flows.values()) == matching
        and all(k in ranks and l in ranks and _allowed(k, l) and amount > 0 for (k, l), amount in flows.items())
        and sum(values["positive"] for values in ranks.values()) == p
        and sum(values["negative"] for values in ranks.values()) == n
        and sum(values["positive_reachable"] - values["negative_neighbors"] for values in hall.values()) == defect
        and all(0 <= hall[k]["positive_reachable"] <= v["positive"]
                and 0 <= hall[k]["negative_neighbors"] <= v["negative"] for k, v in ranks.items())
    ):
        raise ToolError("TRANSPORT_ERROR", "Policy-3 point certificate totals disagree.")
    return {
        "boundary": boundary,
        "signed_remainder": signed_remainder,
        "sqrt_budget_floor": budget,
        "within_sqrt": weight <= budget,
        "unrestricted": {
            "signed_excess": {str(k): v["positive"] - v["negative"] for k, v in ranks.items()},
            "absolute_unmatched": 2 * (n - p) + 4 * unrestricted_defect + absolute_boundary,
        },
        "optimum": {
            "matched_pairs": matching,
            "min_vertex_cover": matching,
            "unmatched_positive": p - matching,
            "unmatched_negative": n - matching,
            "absolute_unmatched": weight,
            "hall_deficiency": defect,
            "hall_allowance": allowance,
            "hall_by_rank": {str(k): v for k, v in hall.items()},
            "rank_counts": {str(k): v for k, v in ranks.items()},
            "rank4_only_hall_deficiency": rank4_defect,
            "matching_by_rank": {f"{k}->{l}": v for (k, l), v in flows.items()},
        },
    }


def saved_point(cutoff):
    for filename, digest in PROFILES.items():
        point = _parse_point(_read_receipt(filename, digest), cutoff)
        if point is None:
            continue
        verification = {"point_profile": filename, "sha256": digest}
        for line in _read_receipt("independent.replay", INDEPENDENT).splitlines():
            kind, at, *row = line.split()
            if kind != "replay" or int(at) != cutoff:
                continue
            fields = {k: int(v) for k, v in zip(row[:-1:2], row[1:-1:2])}
            optimum = point["optimum"]
            if (row[-1], fields["delta"], fields["allowance"], fields["weight"], fields["budget"], fields["signed_band"]) != (
                "PASS", optimum["hall_deficiency"], optimum["hall_allowance"], optimum["absolute_unmatched"],
                point["sqrt_budget_floor"], point["signed_remainder"],
            ):
                raise ToolError("TRANSPORT_ERROR", "Independent policy-3 replay disagrees with point profile.")
            verification["independent_segmented_hall_replay"] = {"status": "PASS", "sha256": INDEPENDENT}
        return {**point, "source": "packaged verified policy-3 receipt", "verification": verification}
    return None


def fresh_point(cutoff, numerator, denominator):
    compiler = shutil.which("g++") or shutil.which("clang++")
    if not compiler:
        raise ToolError("MISSING_DEPENDENCY", "Fresh policy-3 runs above 80 million require g++ or clang++ with 128-bit integer support and C++20.")
    with TemporaryDirectory(prefix="fvlt-rank-transport-") as path:
        executable = str(Path(path) / "point.exe")
        source = str(ROOT / "rank_transport_policy3_point.cpp")
        try:
            build = subprocess.run([compiler, "-O3", "-std=c++20", source, "-o", executable],
                                   capture_output=True, text=True, timeout=120)
            if build.returncode:
                raise ToolError("TRANSPORT_ERROR", f"Could not build policy-3 point solver: {build.stderr.strip()}")
            run = subprocess.run([executable, str(numerator), str(denominator), str(cutoff)],
                                 capture_output=True, text=True, timeout=3600)
        except subprocess.TimeoutExpired as exc:
            raise ToolError("COMPUTATION_TIMEOUT", "The native policy-3 build or point computation timed out.") from exc
        except OSError as exc:
            raise ToolError("TRANSPORT_ERROR", f"Could not launch policy-3 build or point solver: {exc}") from exc
    if run.returncode:
        raise ToolError("TRANSPORT_ERROR", run.stderr.strip() or "The native policy-3 point solver failed.")
    point = _parse_point(run.stdout, cutoff)
    if point is None:
        raise ToolError("TRANSPORT_ERROR", "The native policy-3 solver omitted the requested point.")
    return {**point, "source": "fresh finite computation", "backend": "archived policy-3 C++ point solver"}
