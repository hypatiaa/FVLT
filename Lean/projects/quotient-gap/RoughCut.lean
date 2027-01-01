import Mathlib
namespace RoughCut
open Finset
variable {ι : Type} (s : Finset ι)

theorem majorant (a f : ι → ℝ) (u : ∀ i ∈ s, a i = 0 ∨ (a i = 1 ∧ f i = 1)) :
    ∑ i ∈ s, a i ≤ ∑ i ∈ s, (f i)^2 := by
  apply sum_le_sum
  intro i hi
  rcases u i hi with h|⟨h,k⟩
  · rw [h]; positivity
  · rw [h,k]; norm_num

theorem diagonal (x : ι → ℝ) (w : ι → ℝ) (B : ι → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, x i * x j * (∑ r ∈ s, w r * B r i * B r j)) =
    ∑ r ∈ s, w r * (∑ i ∈ s, B r i * x i)^2 := by
  simp only [sq, mul_sum, sum_mul]
  rw [show (∑ i ∈ s, ∑ j ∈ s, ∑ r ∈ s, x i * x j * (w r * B r i * B r j)) =
      ∑ i ∈ s, ∑ r ∈ s, ∑ j ∈ s, x i * x j * (w r * B r i * B r j) from
      sum_congr rfl fun i _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem energy (h u : ι → ℝ) (G : ℝ) (p : ∀ i ∈ s, 0 < h i)
    (q : ∀ i ∈ s, (u i)^2 = 1) (g : ∑ i ∈ s, h i = G) (z : 0 < G) :
    (∑ i ∈ s, 1 / h i * (u i * h i / G)^2) = 1/G := by
  calc
    _ = ∑ i ∈ s, h i / G^2 := by
      apply sum_congr rfl
      intro i hi
      rw [div_pow,mul_pow,q i hi]
      have := p i hi
      field_simp
    _ = _ := by rw [← sum_div,g]; field_simp

theorem weight (g d u : ℝ) (p : 0 < g) (a : 1 ≤ d*g) (b : |u*g| ≤ 1) :
    |u| ≤ d := by
  rw [abs_mul,abs_of_pos p] at b
  exact le_of_mul_le_mul_right (b.trans a) p

theorem blockError (E : ι → ι → ℝ) (D : ℝ) (p : 0 ≤ D)
    (u : (s.card : ℝ) ≤ D) (a : ∀ i ∈ s, ∀ j ∈ s, E i j ≤ D^4) :
    ∑ i ∈ s, ∑ j ∈ s, E i j ≤ D^6 := by
  calc
    _ ≤ ∑ _i ∈ s, ∑ _j ∈ s, D^4 := sum_le_sum fun i hi => sum_le_sum (a i hi)
    _ = (s.card:ℝ) * ((s.card:ℝ) * D^4) := by simp
    _ ≤ D * (D * D^4) := by gcongr
    _ = _ := by ring

theorem window (b r t : ℝ) (a : 0 < r) (c : 0 ≤ t) :
    b/r - b/(r+t) = b*t/(r*(r+t)) := by
  have : 0 < r+t := by positivity
  field_simp
  ring

theorem slab (R r b t X : ℝ) (h : 0 < R) (a : R ≤ r) (u : b ≤ 2*X)
    (v : 0 ≤ t) (w : 0 ≤ X) : b/r - b/(r+t) ≤ 2*X*t/R^2 := by
  rw [window b r t (by linarith) v, sq]
  have : 0 < r := by linarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right u v) (by positivity)
    |>.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul a (by linarith) h.le this.le))

theorem shiftFactor (p : ℝ) (a : 3 ≤ p) :
    (p/(p-1))^2 ≤ 1+4/p := by
  have h : 0 < p-1 := by linarith
  have : 0 < p := by linarith
  field_simp
  nlinarith

theorem sparse (L T A B : ℝ) (a : 0 < B) (p : A ≤ L*T/B) (q : T ≤ B)
    (r : 0 ≤ L) : A ≤ L := by
  exact p.trans ((div_le_iff₀ a).mpr (mul_le_mul_of_nonneg_left q r))

theorem decay (a b : ℝ) (p : 0 ≤ a) (q : a^2 ≤ b) : a ≤ Real.sqrt b :=
  (Real.le_sqrt p ((sq_nonneg _).trans q)).mpr q
end RoughCut
#print axioms RoughCut.majorant
#print axioms RoughCut.diagonal
#print axioms RoughCut.energy
#print axioms RoughCut.weight
#print axioms RoughCut.blockError
#print axioms RoughCut.window
#print axioms RoughCut.slab
#print axioms RoughCut.shiftFactor
#print axioms RoughCut.sparse
#print axioms RoughCut.decay
