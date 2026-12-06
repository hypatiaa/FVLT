"""Enclose the finite DFT budget using the midpoints of the recorded boxes."""

import json
from pathlib import Path

from sage.all import ComplexBallField, QQ, RealBallField


def check(data):
    C = ComplexBallField(144)
    R = RealBallField(144)
    scale = data["scale"]
    delta = QQ(1) / scale
    centres = []
    for j, sample in enumerate(data["samples"]):
        assert sample["index"] == j
        lo_re, hi_re = map(QQ, sample["re"])
        lo_im, hi_im = map(QQ, sample["im"])
        assert (hi_re-lo_re)+(hi_im-lo_im) <= 2
        centres.append(C((lo_re+hi_re)/(2*scale), (lo_im+hi_im)/(2*scale)))
    assert len(centres) == 36
    root = C(0, 2*R.pi()/36).exp()
    modes = [sum(centres[j]*root**(-(j*k) % 36) for j in range(36))/36
             for k in range(36)]
    anchor_norm = abs(modes[0])
    damped_norms = [abs(modes[k])*(QQ(19)/20)**k for k in range(1, 36)]
    damped_budget = sum(damped_norms) + 35*delta
    assert anchor_norm.lower() > QQ(7255)/10000 + delta
    assert damped_budget.upper() < QQ(137441)/10**6
    return {"node_radius": str(delta), "anchor_norm": str(anchor_norm),
            "damped_norms": list(map(str, damped_norms)),
            "damped_budget_including_sample_error": str(damped_budget),
            "scale": scale, "count": 36}


if __name__ == "__main__":
    source = Path(__file__).resolve().parent.parent / "DIRECT_MOBIUS_BAND_20261205" / "first-phase-panel-boxes.json"
    print(json.dumps(check(json.loads(source.read_text())), indent=2))
