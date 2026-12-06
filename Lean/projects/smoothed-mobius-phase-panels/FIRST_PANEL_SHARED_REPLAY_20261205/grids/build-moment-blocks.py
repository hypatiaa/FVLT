"""Generate split contour-moment proof inputs from high-precision center suggestions."""
from __future__ import annotations

import json
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parent
MOMENT_COUNT = 5
BLOCK_SIZE = 32
SCALE = 10**26
BEGIN, END = 512, 1024
COMMON = """import PanelGridMomentTactic

set_option linter.defProp false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
open Complex Enclosure
"""

def calculate_blocks():
    mp.mp.dps = 85
    crossing = mp.mpf(1382017) / 2
    center = mp.mpc(mp.mpf(1) / 2, mp.mpf(12000701331193) / 4)
    records = []
    for a in range(BEGIN, END, BLOCK_SIZE):
        b = a + BLOCK_SIZE
        moments = [mp.mpc(0) for _ in range(MOMENT_COUNT)]
        for i in range(a, b):
            u = mp.mpf(i - 768) / 128
            z = crossing + (1 + 1j)*u
            log = mp.log(z)
            shift = log - mp.log(crossing)
            val = mp.exp(-center*log + mp.pi*1j*z**2)/(2j*mp.sin(mp.pi*z))
            for k in range(MOMENT_COUNT):
                moments[k] += val
                val *= shift
        nums = [(int(mp.nint(z.real*SCALE)), int(mp.nint(z.imag*SCALE))) for z in moments]
        records.append((a, b, nums))
    return records


def block_source(block, a, b, centers):
    text = COMMON + f'private def near := gridMomentBlockNear% {a} {b}\n\n'
    for k, (r, m) in enumerate(centers):
        suffix = ['.1','.2.1','.2.2.1','.2.2.2.1','.2.2.2.2'][k]
        text += f"""
def blockCenter{block}_{k} : ℂ := ⟨({r} : ℝ)/10^26, ({m} : ℝ)/10^26⟩

theorem blockDisk{block}_{k} :
    ‖gridMomentRange momentCenter.im momentCenter.re {k} {a} {b} - blockCenter{block}_{k}‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near{suffix}
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re {k} {a} {b}).re -
      ({r} : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re {k} {a} {b}).im -
      ({m} : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)
"""
    return text + '\nend FVLT.PhaseAwarePanels.FirstPanel.SharedGrid\n'


def merge_source(records):
    text = ''.join(f'import PanelGridBlock{i:02}\n' for i in range(len(records)))
    text += """
noncomputable section
namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid

open Complex

"""
    final = []
    for k in range(MOMENT_COUNT):
        rr = sum(b[2][k][0] for b in records)
        ii = sum(b[2][k][1] for b in records)
        final.append((rr, ii))
        text += f'def momentApprox{k} : ℂ := ⟨({rr} : ℝ)/10^26, ({ii} : ℝ)/10^26⟩\n\n'
        text += f'theorem momentDisk{k} : ‖gridMoment momentCenter {k} - momentApprox{k}‖ ≤ (16 / 10^24 : ℝ) := by\n'
        def tree(lo, hi):
            if lo+1 == hi:
                return f'blockDisk{lo}_{k}'
            mid = (lo+hi)//2
            left = tree(lo, mid)
            right = tree(mid, hi)
            nonlocal text
            name = f'join{lo}_{hi}'
            text += f'  have {name} := gridMomentRange_join (by decide) (by decide) {left} {right}\n'
            return name
        join = tree(0, len(records))
        text += '  have he : '
        lvl = [(f'blockCenter{i}_{k}') for i in range(len(records))]
        while len(lvl) > 1:
            lvl = [f'({lvl[i]} + {lvl[i+1]})' for i in range(0,len(lvl),2)]
        text += lvl[0]+f' = momentApprox{k} := by\n'
        text += '    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, '
        text += ', '.join(f'blockCenter{i}_{k}' for i in range(len(records)))+f', momentApprox{k}]\n'
        text += f'  rw [he] at {join}\n  unfold gridMoment\n  exact {join}.trans (by norm_num)\n\n'
    text += """
def momentApprox (k : ℕ) : ℂ :=
  match k with
  | 0 => momentApprox0
  | 1 => momentApprox1
  | 2 => momentApprox2
  | 3 => momentApprox3
  | 4 => momentApprox4
  | _ => 0

theorem momentDisk {k : ℕ} (hk : k < 5) :
    ‖gridMoment momentCenter k - momentApprox k‖ ≤ (16 / 10^24 : ℝ) := by
  interval_cases k
  · exact momentDisk0
  · exact momentDisk1
  · exact momentDisk2
  · exact momentDisk3
  · exact momentDisk4

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
"""
    return text, final


def main():
    records = calculate_blocks()
    for block, (a, b, centers) in enumerate(records):
        (ROOT / f"PanelGridBlock{block:02}.lean").write_text(
            block_source(block, a, b, centers), encoding="utf-8", newline="\n")
    text, final = merge_source(records)
    (ROOT / "PanelGridMomentBounds.lean").write_text(text, encoding="utf-8", newline="\n")
    (ROOT / "moment-centers.json").write_text(
        json.dumps({'scale': SCALE, 'moments': final}, indent=2)+'\n', encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
