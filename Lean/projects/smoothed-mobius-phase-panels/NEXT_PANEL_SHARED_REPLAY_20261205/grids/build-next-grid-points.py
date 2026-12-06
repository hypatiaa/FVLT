"""Build the exact contour polynomial comparisons at all supplied Sage reference centers."""
from __future__ import annotations

import json
import sys
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parent
COMMON = """module

public import NextPanelReferenceCenters
public import NextPanelGridModel
public import PanelGridPointTactic
public meta import PanelGridPointTactic

set_option maxHeartbeats 0
set_option maxRecDepth 100000

@[expose] public section
noncomputable section
namespace FVLT.PhaseAwarePanels.NextPanel.Grid
open Complex Enclosure PanelBatch
open FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
"""


def neg_args(x: Q):
    return f"{int(x < 0)} {abs(x.numerator)} {x.denominator}"


def sfrac(x: Q):
    return f"sfrac {'true' if x < 0 else 'false'} {abs(x.numerator)} {x.denominator}"


def poly_at(a, b, moments):
    r, i = Q(0), Q(0)
    u, v = Q(1), Q(0)
    for k, (wr, wi) in enumerate(moments):
        r += (wr*u-wi*v)/factorial(k)
        i += (wr*v+wi*u)/factorial(k)
        u, v = -a*u+b*v, -b*u-a*v
    return r, i


def point_source(row, den, moments, side, value_scale):
    j = row['sample']
    grid = side+'GridCenter'
    grid_num = side+'GridNumerators'
    anc = 'anchor' if side == 'direct' else 'reflectedAnchor'
    sigma, height = map(int, row['anchor'])
    if side == 'reflected':
        sigma = den - sigma
    dr = Q(sigma, den)-Q(1, 2)
    di = Q(height, den)-Q(12000701331193, 4)
    p, q = poly_at(dr, di, moments)
    delta_r = f"sfrac {'true' if dr < 0 else 'false'} {abs(dr*den).numerator} {den}"
    delta_i = f"sfrac {'true' if di < 0 else 'false'} {abs(di*den).numerator} {den}"
    darg = f"{int(dr < 0)} {abs(dr*den).numerator} {int(di < 0)} {abs(di*den).numerator} {den}"

    def m(x):
        return mp.mpf(x.numerator)/x.denominator

    factor = mp.exp(-mp.mpc(m(dr),m(di))*mp.log(mp.mpf(1382017)/2))
    real_ref, imag_ref = (mp.mpf(k)/value_scale for k in row[side+'_grid'])
    error = abs(factor*mp.mpc(m(p),m(q)) - 64*(1-1j)*mp.mpc(real_ref,imag_ref))
    assert error < mp.mpf('1e-14'), (j, side, error)
    return f"""
theorem {side}Numeric{j} :
    ‖approxGridModel ({anc} {j} - momentCenter) - rawGridCenter ({grid} {j})‖ ≤
      (1 / 10^14 : ℝ) := by
  have hd : {anc} {j} - momentCenter = ⟨{delta_r}, {delta_i}⟩ := by
    apply Complex.ext <;>
    norm_num [Complex.sub_re, Complex.sub_im, reflected_re, reflected_im, anchor, reNum, imNum,
      coordinates, denominator, momentCenter, sfrac]
  have hp : approxPolynomial ⟨{delta_r}, {delta_i}⟩ =
      ⟨{sfrac(p)}, {sfrac(q)}⟩ := by
    apply Complex.ext <;>
    norm_num [approxPolynomial, momentApprox, momentApprox0, momentApprox1, momentApprox2,
      momentApprox3, momentApprox4, Finset.sum_range_succ, Nat.factorial, sfrac,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_succ]
  rw [hd, approxGridModel, ← factorArg_eq, hp]
  have h := panelGridPointNear% {darg} {neg_args(p)} {neg_args(q)}
  exact grid_near_disk h (by
    norm_num [rawGridCenter, {grid}, {grid_num}, rationalCenter, sfrac, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im])
"""


def final_source(count):
    text = 'module\n\n' + ''.join(f'public import NextPanelGridPoints{i:02}\n' for i in range(count))
    text += """
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace FVLT.PhaseAwarePanels.NextPanel.Grid
open Complex PanelBatch PanelContour PanelEndpoint
open FVLT.PhaseAwarePanels.FirstPanel.SharedGrid

private theorem direct_radius (j : Fin 36) : ‖anchor j - momentCenter‖ ≤ 1 := by
  have hsq : ‖center - momentCenter‖ ^ 2 = (181 / 400 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [center, height, momentCenter, Enclosure.sfrac, Complex.sub_re, Complex.sub_im]
  have h : ‖center - momentCenter‖ ≤ (7/10 : ℝ) := by
    nlinarith [norm_nonneg (center - momentCenter)]
  rw [show anchor j - momentCenter = (anchor j - center) + (center - momentCenter) by ring]
  exact (norm_add_le _ _).trans ((add_le_add (anchor_radius j) h).trans (by norm_num))

private theorem reflected_radius (j : Fin 36) :
    ‖reflectedAnchor j - momentCenter‖ ≤ 1 := by
  have hr : reflectedAnchor j - momentCenter = -star (anchor j - momentCenter) := by
    apply Complex.ext <;>
    simp [reflected_re, reflected_im, momentCenter, Enclosure.sfrac, Complex.sub_re,
      Complex.sub_im] <;> ring
  rw [hr, norm_neg, norm_star]
  exact direct_radius j

private theorem real_offset {z : ℂ} (hl : -(1/4 : ℝ) ≤ z.re) (hu : z.re ≤ (5/4 : ℝ)) :
    |(z - momentCenter).re| ≤ (3/4 : ℝ) := by
  rw [Complex.sub_re, abs_le]
  norm_num [momentCenter, Enclosure.sfrac]
  constructor <;> linarith

"""
    for side in ['direct','reflected']:
        anc = 'anchor' if side == 'direct' else 'reflectedAnchor'
        text += f'''private theorem {side}_numeric (j : Fin 36) :
    ‖approxGridModel ({anc} j - momentCenter) - rawGridCenter ({side}GridCenter j)‖ ≤
      (1 / 10^14 : ℝ) := by
  fin_cases j
'''
        text += '\n'.join(f'  · exact {side}Numeric{j}' for j in range(36))+'\n\n'
    text += """
/-- The 36 exact direct quadratures lie in the disks at the independent reference centers. -/
theorem direct_grid_disk (j : Fin 36) :
    ‖contourGrid (anchor j) - directGridCenter j‖ ≤ (2 / 10^14 : ℝ) := by
  obtain ⟨hl, hu, htl, htu⟩ := anchor_rectangle j
  exact grid_disk_of_model_next ⟨htl, htu⟩ (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (direct_radius j) (real_offset (by linarith) (by linarith)) (direct_numeric j)

/-- The 36 exact reflected quadratures lie in the disks at the independent reference centers. -/
theorem reflected_grid_disk (j : Fin 36) :
    ‖contourGrid (reflectedAnchor j) - reflectedGridCenter j‖ ≤ (2 / 10^14 : ℝ) := by
  obtain ⟨hl, hu, htl, htu⟩ := anchor_rectangle j
  have ht : HeightOK (reflectedAnchor j).im := by
    rw [reflected_im]
    exact ⟨htl, htu⟩
  have hs : -(1/4 : ℝ) ≤ (reflectedAnchor j).re := by rw [reflected_re]; linarith
  have ha : |(reflectedAnchor j).re| ≤ 2 := by rw [reflected_re, abs_le]; constructor <;> linarith
  have hu' : (reflectedAnchor j).re ≤ (5/4 : ℝ) := by rw [reflected_re]; linarith
  exact grid_disk_of_model_next ht hs ha (reflected_radius j) (real_offset hs hu')
    (reflected_numeric j)

theorem direct_contour_grid_error (j : Fin 36) :
    ‖Zeta.RiemannSiegel.contourIntegral (anchor j) crossing - contourGrid (anchor j)‖ <
      (8 / 10^18 : ℝ) := by
  obtain ⟨hl, hu, htl, htu⟩ := anchor_rectangle j
  exact contour_grid_error ⟨htl, htu⟩ (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem reflected_contour_grid_error (j : Fin 36) :
    ‖Zeta.RiemannSiegel.contourIntegral (reflectedAnchor j) crossing -
      contourGrid (reflectedAnchor j)‖ < (8 / 10^18 : ℝ) := by
  obtain ⟨hl, hu, htl, htu⟩ := anchor_rectangle j
  have ht : HeightOK (reflectedAnchor j).im := by
    rw [reflected_im]
    exact ⟨htl, htu⟩
  have hs : -(1/4 : ℝ) ≤ (reflectedAnchor j).re := by rw [reflected_re]; linarith
  have ha : |(reflectedAnchor j).re| ≤ 2 := by rw [reflected_re, abs_le]; constructor <;> linarith
  exact contour_grid_error ht hs ha

#print axioms direct_grid_disk
#print axioms reflected_grid_disk
#print axioms direct_contour_grid_error
#print axioms reflected_contour_grid_error

end FVLT.PhaseAwarePanels.NextPanel.Grid
"""
    return text


def main():
    mp.mp.dps = 80
    first_grid = ROOT.parent.parent/'FIRST_PANEL_SHARED_REPLAY_20261205'/'grids'
    nums = json.loads((first_grid/'moment-centers.json').read_text(encoding='utf-8'))
    moments = [(Q(r, nums['scale']), Q(i, nums['scale'])) for r, i in nums['moments']]
    refpath = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT.parent/'NEXT_PANEL_REFERENCE.json'
    reference = json.loads(refpath.read_text(encoding='utf-8-sig'))
    den = int(reference['anchor_scale'])
    value_scale = int(reference['value_scale'])
    rows = reference['rows']
    chunk = 6
    for a in range(0,len(rows),chunk):
        text = COMMON
        for row in rows[a:a+chunk]:
            for side in ['direct','reflected']:
                text += point_source(row, den, moments, side, value_scale)
        text += '\nend FVLT.PhaseAwarePanels.NextPanel.Grid\n'
        (ROOT/f"NextPanelGridPoints{a//chunk:02}.lean").write_text(text,encoding='utf-8',newline='\n')
    final = final_source(len(rows)//chunk)
    a = final.index('private theorem direct_radius')
    b = final.index('private theorem direct_numeric', a)
    c = final.index('theorem direct_contour_grid_error')
    d = final.index('#print axioms', c)
    geometry = """module

public import NextPanelSampleAnchors
public import NextPanelGridModel

/-! Geometry and analytic residuals for the 36 next-height anchors. -/

@[expose] public section
noncomputable section
namespace FVLT.PhaseAwarePanels.NextPanel.Grid
open Complex PanelBatch PanelContour PanelEndpoint
open FVLT.PhaseAwarePanels.FirstPanel.SharedGrid

"""
    geometry += final[a:b].replace('private theorem', 'theorem') + final[c:d]
    geometry += 'end FVLT.PhaseAwarePanels.NextPanel.Grid\n'
    final = final[:a] + final[b:c] + final[d:]
    final = final.replace('public import Mathlib.Tactic.FinCases',
        'public import NextPanelGridGeometry\npublic import Mathlib.Tactic.FinCases')
    (ROOT/"NextPanelGridGeometry.lean").write_text(geometry,encoding="utf-8",newline="\n")
    (ROOT/"NextPanelGridFinal.lean").write_text(final,encoding="utf-8",newline="\n")


if __name__ == "__main__":
    main()
