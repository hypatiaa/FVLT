import Trilinear12
import Mathlib.NumberTheory.Harmonic.Bounds

namespace AtlasLog.DivisorMass
open Finset LowerEdgeTrilinear
noncomputable section

private def w (k n : ℕ) : ℝ := (n.divisors.card : ℝ)^k / n
private def mass (k X : ℕ) : ℝ := ∑ n ∈ Icc 1 X, w k n

private theorem w_nonneg (k n : ℕ) : 0 ≤ w k n := by unfold w; positivity

private theorem tau_submultiplicative (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  let S := a.divisors ×ˢ b.divisors
  have hs : (a*b).divisors ⊆ S.image (fun p => p.1*p.2) := by
    intro n hn
    obtain ⟨d,e,hd,he,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hn).1
    exact mem_image.mpr ⟨(d,e), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd,ha⟩, Nat.mem_divisors.mpr ⟨he,hb⟩⟩, rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_product ..))

private theorem weight_product (k : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w k (a*b) ≤ w k a * w k b := by
  unfold w
  rw [div_mul_div_comm, Nat.cast_mul, ←mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast tau_submultiplicative a b ha hb

private theorem mass_succ (k X : ℕ) : mass (k+1) X ≤ (mass k X)^2 := by
  let A := Icc 1 X
  let S := A ×ˢ A
  let f := fun p : ℕ × ℕ => w k p.1 * w k p.2
  let g := fun p : ℕ × ℕ => p.1*p.2
  have wf (p : ℕ × ℕ) : 0 ≤ f p := mul_nonneg (w_nonneg ..) (w_nonneg ..)
  have each (n : ℕ) (hn : n ∈ A) :
      w (k+1) n ≤ ∑ p ∈ S.filter (fun p => g p=n), f p := by
    have hsub : n.divisorsAntidiagonal ⊆ S.filter (fun p => g p=n) := by
      intro p hp
      obtain ⟨he,hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      obtain ⟨h₁,h₂⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, mem_Icc.mpr ⟨by omega, ?_⟩⟩, he⟩
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
          (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hp)).1).trans (mem_Icc.mp hn).2
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
          (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hp)).1).trans (mem_Icc.mp hn).2
    calc w (k+1) n = ∑ _ ∈ n.divisorsAntidiagonal, w k n := by
           rw [sum_const, ←Nat.map_div_right_divisors, card_map, nsmul_eq_mul]
           unfold w
           rw [pow_succ]
           ring
         _ ≤ ∑ p ∈ n.divisorsAntidiagonal, f p := by
           apply sum_le_sum
           intro p hp
           obtain ⟨ha,hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
           simpa only [f, (Nat.mem_divisorsAntidiagonal.mp hp).1] using weight_product k ha hb
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => wf p
  calc mass (k+1) X ≤ ∑ n ∈ A, ∑ p ∈ S.filter (fun p => g p=n), f p := sum_le_sum each
       _ = ∑ p ∈ S.filter (fun p => g p ∈ A), f p := sum_fiberwise_eq_sum_filter S A g f
       _ ≤ ∑ p ∈ S, f p := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun p _ _ => wf p
       _ = (mass k X)^2 := by
         simp [S, f, sum_product, mass, A, pow_two, sum_mul, mul_sum]
         exact sum_comm

/-- A uniform harmonic divisor moment, proved by opening one divisor at each step. -/
theorem divisor_moment (k X : ℕ) :
    (∑ n ∈ Icc 1 X, (n.divisors.card : ℝ)^k / n) ≤ (harmonic X : ℝ)^(2^k) := by
  change mass k X ≤ _
  induction k with
  | zero => simp [mass, w, harmonic_eq_sum_Icc]
  | succ k ih =>
    calc _ ≤ _ := mass_succ k X
         _ ≤ ((harmonic X : ℝ)^(2^k))^2 :=
           pow_le_pow_left₀ (sum_nonneg fun n _ => w_nonneg k n) ih 2
         _ = _ := by rw [←pow_mul, pow_succ 2 k]

/-- Uniform critical-line coefficient mass for any character modulo 12 and
any coefficients bounded by a fixed power of the divisor function on the block. -/
theorem twisted_dyadic_mass {N : ℝ} (hN : 1 ≤ N) (C : ℕ) (a : ℕ → ℂ) (χ : Char12)
    (ha : ∀ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, ‖a n‖ ≤ (n.divisors.card : ℝ)^C) :
    (∑ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, ‖twist χ a n‖^2 / n) ≤
      (1 + Real.log (2*N))^(2^(C*2)) := by
  let X := ⌊2*N⌋₊
  have sub : Ioc ⌊N⌋₊ X ⊆ Icc 1 X := by
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, hn₂⟩
  calc _ ≤ ∑ n ∈ Ioc ⌊N⌋₊ X, w (C*2) n := by
         apply sum_le_sum
         intro n hn
         unfold w
         rw [pow_mul]
         exact div_le_div_of_nonneg_right
           (pow_le_pow_left₀ (norm_nonneg _) ((twist_norm ..).trans (ha n hn)) 2) (by positivity)
       _ ≤ mass (C*2) X := sum_le_sum_of_subset_of_nonneg sub fun n _ _ => w_nonneg .. 
       _ ≤ _ := divisor_moment (C*2) X
       _ ≤ _ := pow_le_pow_left₀ (by
         rw [harmonic_eq_sum_Icc]
         push_cast
         exact sum_nonneg fun _ _ => by positivity)
         (harmonic_floor_le_one_add_log (2*N) (by linarith)) _

end
end AtlasLog.DivisorMass
