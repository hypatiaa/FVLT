"""Generate and check isolated pieces of the exact next-panel integer budget."""
import argparse
from pathlib import Path
import subprocess

NS = "FVLT.PhaseAwarePanels.NextPanel.PanelBatch"


def generate(directory, size):
    blocks = []
    for start in range(0, 36, size):
        stop = min(36, start + size)
        name = f"NextPanelChebBudgetChunk{start:02d}"
        theorem = f"cheb_integer_budget_from_{start:02d}"
        text = f"""module

public import NextPanelChebData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace {NS}

public theorem {theorem} (r : Bool) (j : Fin {stop-start}) :
    chebBudgetNum r ⟨{start}+j.val, by omega⟩ * 10^7 ≤ 9 * chebBudgetDen := by
  cases r <;> fin_cases j <;> decide +kernel

end {NS}
"""
        blocks.append((name, text))
    imports = "\n".join(f"public import {name}" for name, _ in blocks)
    cases = "\n".join(
        f"  · exact cheb_integer_budget_from_{(j//size)*size:02d} r {j%size}"
        for j in range(36)
    )
    blocks.append(("NextPanelChebBudget", f"""module

{imports}

namespace {NS}

public theorem cheb_integer_budget (r : Bool) (j : Fin 36) :
    chebBudgetNum r j * 10^7 ≤ 9 * chebBudgetDen := by
  fin_cases j
{cases}

#print axioms cheb_integer_budget

end {NS}
"""))
    for name, text in blocks:
        output = directory / f"{name}.lean"
        if not output.is_file() or output.read_text(encoding="utf-8") != text:
            output.write_text(text, encoding="utf-8")
    return [name for name, _ in blocks]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dir", type=Path, required=True)
    p.add_argument("--lean", type=Path, required=True)
    p.add_argument("--size", type=int, default=3)
    args = p.parse_args()
    if args.size < 1:
        p.error("size must be positive")
    for name in generate(args.dir, args.size):
        source = args.dir / f"{name}.lean"
        file = args.dir / f"{name}.olean"
        parent = args.dir / "NextPanelChebData.olean"
        if file.is_file() and file.stat().st_mtime >= max(
                source.stat().st_mtime, parent.stat().st_mtime):
            continue
        print(f"Checking {name}", flush=True)
        subprocess.run([str(args.lean), "-j1", "-o", file.name, source.name],
                       cwd=args.dir, check=True)


if __name__ == "__main__":
    main()
