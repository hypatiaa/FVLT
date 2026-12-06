import PanelGridMomentTactic

/-! Certified scalar evaluation for the shifted contour polynomial. -/

open Lean Elab Term Meta BSN Enclosure

noncomputable section
namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid

open Complex PanelContour

def factorArg (δ : ℂ) : ℂ :=
  ⟨-δ.re * Real.log crossing, -δ.im * Real.log crossing⟩

theorem factorArg_eq (δ : ℂ) : factorArg δ = -δ * (Real.log crossing : ℂ) := by
  apply Complex.ext <;>
    simp [factorArg, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]

meta def signedNear (sign : Bool) (n d : ℕ) : RNear :=
  { proof := mkAppN (Lean.mkConst ``Enclosure.Real.IsNear.const)
      #[toExpr sign, natLitShared n, natLitShared d]
    x := mkSfracR sign n d
    neg := sign, cn := n, cd := d, rn := 0, rd := 1 }

elab "panelGridPointNear% " drs:num dr:num dis:num di:num dd:num
    prs:num pr:num prd:num pis:num pi:num pid:num : term => do
  let r := signedNear (drs.getNat != 0) dr.getNat dd.getNat
  let i := signedNear (dis.getNat != 0) di.getNat dd.getNat
  let logCross ← nearbyLogCrossing (10^35)
  let a ← nearbyOfParts (← mulNear (← negNear r) logCross) (← mulNear (← negNear i) logCross)
  let e ← nearbyExp a (10^25)
  let p ← nearbyOfParts
    (signedNear (prs.getNat != 0) pr.getNat prd.getNat)
    (signedNear (pis.getNat != 0) pi.getNat pid.getNat)
  let z ← nearbyMul e p
  let re := z.re
  let im := z.im
  return mkAppN (Lean.mkConst ``Enclosure.Complex.IsNear.of_parts)
    #[z.value, toExpr re.neg, natLitShared re.cn, natLitShared re.cd, natLitShared re.rn, natLitShared re.rd,
      toExpr im.neg, natLitShared im.cn, natLitShared im.cd, natLitShared im.rn, natLitShared im.rd,
      re.proof, im.proof]

theorem grid_near_disk {z p : ℂ} {sr si : Bool} {nr dr er qr ni di ei qi : ℕ} {ε : ℝ}
    (h : Enclosure.Complex.IsNear z sr nr dr er qr si ni di ei qi)
    (hbound : ((er : ℝ)/qr + |sfrac sr nr dr - p.re|) +
      ((ei : ℝ)/qi + |sfrac si ni di - p.im|) ≤ ε) :
    ‖z-p‖ ≤ ε := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add
    ((abs_sub_le _ (sfrac sr nr dr) _).trans (add_le_add h.re_isNear (le_refl _)))
    ((abs_sub_le _ (sfrac si ni di) _).trans (add_le_add h.im_isNear (le_refl _)))).trans hbound

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
