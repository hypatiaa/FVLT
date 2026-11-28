import PartILong12
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds

namespace AtlasLog
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

abbrev Char12 := DirichletCharacter ℂ 12

def twistPrefix (χ : Char12) (y : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊y⌋₊, χ n * (μ n : ℂ)

def Twist21 (χ : Char12) : Prop := ∃ B : ℝ, 0<B ∧ ∃ Y : ℝ, ∀ y ≥ Y,
  ‖twistPrefix χ y‖ ≤ B*y/(Real.log y)^21

theorem card_char12 : Fintype.card Char12 = 4 := by
  rw [←Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ]
  decide

private theorem unit12 {r : ℕ} (hr : r ∈ residues) : IsUnit (r : ZMod 12) := by
  apply (ZMod.isUnit_iff_coprime ..).2
  simp [residues] at hr
  rcases hr with h|h|h|h <;> subst r <;> decide

theorem fourier_recover (r : ℕ) (hr : r ∈ residues) (y : ℝ) :
    (4:ℂ)*(residuePrefix r y : ℂ) =
      ∑ χ : Char12, χ (r : ZMod 12)⁻¹ * twistPrefix χ y := by
  have small : r<12 := by simp [residues] at hr; omega
  unfold residuePrefix twistPrefix
  push_cast
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ (unit12 hr)]
  have eqv : (r:ZMod 12)=(n:ZMod 12) ↔ n%12=r := by
    rw [ZMod.natCast_eq_natCast_iff]; change r%12=n%12 ↔ _
    rw [Nat.mod_eq_of_lt small]; exact eq_comm
  simp only [eqv]
  split_ifs <;> norm_num [show Nat.totient 12=4 by decide]

theorem prefix_of_character_bounds (H : ∀ χ : Char12, Twist21 χ) : Prefix21 := by
  classical
  choose B b Y bound using H
  let C := ∑ χ : Char12, B χ
  have cp : 0<C := Finset.sum_pos (fun χ _ => b χ) univ_nonempty
  refine ⟨C,cp,max 2 (∑ χ : Char12, |Y χ|),?_⟩
  intro y hy r hr
  have yy (χ : Char12) : Y χ ≤ y := (le_abs_self _).trans
    ((single_le_sum (fun ψ _ => abs_nonneg (Y ψ)) (mem_univ χ)).trans ((le_max_right ..).trans hy))
  have main := norm_sum_le (univ : Finset Char12)
    (fun χ => χ (r:ZMod 12)⁻¹ * twistPrefix χ y)
  rw [←fourier_recover r hr y,norm_mul,Complex.norm_real,Real.norm_eq_abs] at main
  have s : ∑ χ : Char12, ‖χ (r:ZMod 12)⁻¹ * twistPrefix χ y‖ ≤ ∑ χ : Char12, B χ*y/(Real.log y)^21 := by
    apply sum_le_sum; intro χ _
    rw [norm_mul]; exact ((mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans_eq
      (one_mul _)).trans (bound χ y (yy χ))
  rw [←sum_div,←sum_mul] at s
  have m := main.trans s
  norm_num at m
  exact le_trans (by linarith [abs_nonneg (residuePrefix r y)] :
    |residuePrefix r y| ≤ 4*|residuePrefix r y|) m

end
end AtlasLog
