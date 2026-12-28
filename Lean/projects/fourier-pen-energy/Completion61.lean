import Mathlib
open Finset ZMod
namespace Completion61
noncomputable section
variable {p : ℕ} [NeZero p]
def wilson (w : ZMod p → ℂ) (k : ZMod p) : ℂ :=
  ∑ u ∈ (univ.erase (0 : ZMod p)), w u * stdAddChar (-(k * u⁻¹))
def kl (h k : ZMod p) : ℂ :=
  ∑ u ∈ (univ.erase (0 : ZMod p)), stdAddChar (h * u - k * u⁻¹)
theorem complete (w : ZMod p → ℂ) (k : ZMod p) :
    wilson w k = (p:ℂ)⁻¹ * ∑ h, dft w h * kl h k := by
  have inv (u : ZMod p) : w u = (p:ℂ)⁻¹ * ∑ h, stdAddChar (h*u) * dft w h := by
    simpa only [LinearEquiv.symm_apply_apply, smul_eq_mul] using
      (invDFT_apply (dft w) u)
  unfold wilson kl
  simp only [Finset.mul_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro u _
  rw [inv u, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro h _
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring
theorem zero (w : ZMod p → ℂ) (hw : w 0 = 0) : wilson w 0 = dft w 0 := by
  rw [dft_apply_zero, ← sum_erase_add _ _ (mem_univ (0 : ZMod p))]
  simp [wilson, hw, AddChar.map_zero_eq_one]
omit [NeZero p] in
theorem blind {α : Type} [DecidableEq α] (s : Finset α) (a b : α)
    (ha : a ∉ s) (hb : b ∉ s) (hne : a ≠ b)
    (w : α → ℂ) (r : α → ZMod p) (h : r a = r b) (opp : w a = -w b)
    (F : ZMod p → ℂ) :
    ∑ j ∈ insert a (insert b s), w j * F (r j) = ∑ j ∈ s, w j * F (r j) := by
  rw [sum_insert (by simp [hne,ha]), sum_insert hb, h, opp]
  ring
#print axioms complete
#print axioms zero
#print axioms blind
end
end Completion61
