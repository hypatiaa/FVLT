"""Bounded lookup of exact finite single-seed Rule 30 observations."""
import json
from pathlib import Path

SCAN, VISIBLE, LATER = json.loads(Path(__file__).with_name("rule30.json").read_bytes())
MODULI = (1, 2, 3, 5, 7)


def read(operation="scan", **args):
    """Rule 30 ternary derivative pen. scan a Lucas address (t, k, modulus) through age 32767. completions takes no other inputs and replays eleven missing 111 corners at (6,2,1). Finite evidence only."""
    result = dict(operation=operation, seed="single", last_start=32767,
                  scope="Finite observations only. No recurrence proof or arrival guarantee.",
                  derivative_theorem="Wan Jiawen and Gemini Neon, arbitrary-input mixed derivative",
                  source="https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-055588",
                  viewer="https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/rule30.html")
    if operation == "completions" and not args:
        cases = []
        for (background, ages, colors), (age, color) in zip(VISIBLE, LATER, strict=True):
            cases.append(dict(background=background, ages=ages, colors=colors,
                              predicted=1 ^ (sum(colors) % 2), first_111_age=age, observed=color))
        return dict(result, t=6, k=2, modulus=1, stencil=[4, 3, 1], later_last_start=131071,
                    complete=SCAN["6,2,1"][1], cases=cases,
                    method="JEPA froze deterministic XOR parity. No training or registered Comparator challenge. DivisorCAT0 checks sampled geometry only.")
    if operation != "scan" or args.keys() - {"t", "k", "modulus"}:
        raise ValueError("Use scan with t, k and modulus, or completions alone.")
    t, k, p = args.get("t", 9), args.get("k", 1), args.get("modulus", 2)
    if (any(type(n) is not int for n in (t, k, p)) or not 1 <= k <= t <= 15
            or k & t != k or p not in MODULI):
        raise ValueError("Require integers 1 <= k <= t <= 15 with k a bit subset of t and modulus in 1,2,3,5,7.")
    count, full, best, rows, word = SCAN[f"{t},{k},{p}"]
    positions = [2*k, *range(2*k-1, 0, -2)]
    return dict(result, t=t, k=k, modulus=p, stencil=positions,
                address="".join(str((t >> i & 1) + (k >> i & 1)) for i in reversed(range(4))),
                groups=count, complete=full, best_coverage=best, required=2**(k+1),
                background="".join("*" if i in positions else x for i, x in enumerate(word)),
                residue=rows[0][1] % p, truncated=len(rows) < best,
                example=[dict(corner=f"{r:0{k+1}b}"[::-1], age=a, color=o) for r, a, o in rows])


def install(wire, register):
    def invoke(**args):
        try:
            return read(**args)
        except ValueError as exc:
            raise wire.engine.ToolError("INVALID_ARGUMENT", str(exc)) from None
    invoke.__doc__ = read.__doc__
    register("Rule30TernaryPen", invoke, ["scan", "completions"],
             t=dict(type="integer", minimum=1, maximum=15),
             k=dict(type="integer", minimum=1, maximum=15),
             modulus=dict(type="integer", enum=list(MODULI)))
