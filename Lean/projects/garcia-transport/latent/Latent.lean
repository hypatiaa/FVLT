import Crossing
namespace AtlasPairs
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

def lowMass (N Y : ℕ) : ℝ := ∑ z ∈ actualPairs N Y, pairWeight z

/-- A low pair must span at least one common-divisor step. -/
theorem low_span {N Y u v : ℕ} (h : (u,v) ∈ actualPairs N Y) :
    N < 2*Y*(v-u) := by
  simp only [actualPairs, mem_filter, mem_product, mem_Icc] at h
  obtain ⟨⟨⟨hu,_⟩,_⟩,hN,huv,_,hy⟩ := h
  have hd : u.gcd v ∣ v-u := Nat.dvd_sub (Nat.gcd_dvd_right u v) (Nat.gcd_dvd_left u v)
  have hg := Nat.le_of_dvd (by omega : 0 < v-u) hd
  have hv : v ≤ Y*(v-u) := calc
    v = v / u.gcd v * u.gcd v := (Nat.div_mul_cancel (Nat.gcd_dvd_right u v)).symm
    _ ≤ Y*(v-u) := Nat.mul_le_mul hy hg
  rw [mul_assoc]
  omega

/-- E holds pairs left out by the walker. R contains complete low-low orbits.
The remaining low pairs map injectively into the high population. -/
structure Ledger (N Y : ℕ) where
  E : Finset (ℕ × ℕ)
  R : Finset (ℕ × ℕ)
  flip : ℕ × ℕ → ℕ × ℕ
  exc : E ⊆ actualPairs N Y
  closed : R ⊆ actualPairs N Y \ E
  perm : Set.BijOn flip ↑R ↑R
  inject : Set.InjOn flip ↑((actualPairs N Y \ E) \ R)
  high : ∀ z ∈ (actualPairs N Y \ E) \ R, flip z ∈ highPairs N Y
  neg : ∀ z ∈ actualPairs N Y \ E, pairWeight (flip z) = -pairWeight z

variable {N Y : ℕ} (d : Ledger N Y)
def crossingSet := (((actualPairs N Y \ d.E) \ d.R).image d.flip)
def crossingNet : ℝ := ∑ z ∈ crossingSet d, pairWeight z

theorem crossing_high : crossingSet d ⊆ highPairs N Y := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact d.high x hx

theorem closed_zero : (∑ z ∈ d.R, pairWeight z) = 0 := by
  have h : (∑ z ∈ d.R, pairWeight z) = ∑ z ∈ d.R, -pairWeight z := by
    calc
      _ = ∑ z ∈ d.R.image d.flip, pairWeight z := by
        have e : d.R.image d.flip = d.R := by
          exact Finset.coe_injective (by rw [Finset.coe_image]; exact d.perm.image_eq)
        rw [e]
      _ = _ := by
        rw [sum_image d.perm.injOn]
        exact sum_congr rfl fun z hz => d.neg z (d.closed hz)
  rw [sum_neg_distrib] at h
  linarith

theorem hidden_balance :
    crossingNet d = -lowMass N Y + ∑ z ∈ d.E, pairWeight z := by
  unfold crossingNet crossingSet lowMass
  rw [sum_image d.inject]
  have h := sum_sdiff d.exc (f := pairWeight)
  have k := sum_sdiff d.closed (f := pairWeight)
  rw [closed_zero d] at k
  have e : (∑ z ∈ (actualPairs N Y \ d.E) \ d.R, pairWeight (d.flip z)) =
      ∑ z ∈ (actualPairs N Y \ d.E) \ d.R, -pairWeight z :=
    sum_congr rfl fun z hz => d.neg z (mem_sdiff.mp hz).1
  rw [e, sum_neg_distrib]
  linarith

/-- Only nonzero exceptional pairs need the span bound. -/
def Short : Prop := ∀ z ∈ d.E, pairWeight z ≠ 0 → 2*Y*(z.2-z.1) ≤ N

theorem masked_prediction (hs : Short d) : crossingNet d = -lowMass N Y := by
  rw [hidden_balance]
  have e : (∑ z ∈ d.E, pairWeight z) = 0 := by
    apply sum_eq_zero
    rintro ⟨u,v⟩ hz
    by_contra h
    exact (Nat.not_lt_of_ge (hs (u,v) hz h)) (low_span (d.exc hz))
  rw [e,add_zero]

theorem sign_test (hs : Short d) : crossingNet d < 0 ↔ 0 < lowMass N Y := by
  rw [masked_prediction d hs, neg_lt_zero]

theorem density_test (hs : Short d) {err : ℝ}
    (he : |lowMass N Y - N * pairCoefficient Y| ≤ err)
    (hp : err < N * pairCoefficient Y) : crossingNet d < 0 := by
  apply (sign_test d hs).mpr
  linarith [(abs_le.mp he).1]

theorem remaining_square (hs : Short d) :
    (∑ z ∈ highPairs N Y \ crossingSet d, pairWeight z) =
      bandSum N ^ 2 - bandDiagonal N := by
  have h := sum_sdiff (crossing_high d) (f := pairWeight)
  have k := masked_prediction d hs
  unfold crossingNet lowMass at k
  linarith [cube_root_balance_identity N Y]
/-- Under the span test, the net can be evaluated on reduced rows alone. -/
theorem reduced_prediction (hs : Short d) :
    crossingNet d = -lowPairs N Y := by
  rw [masked_prediction d hs]
  exact congrArg Neg.neg (actual_reindex N Y)

/-- A uniform sufficient test. For fixed Y with positive coefficient this
applies to every sufficiently large N satisfying the ledger conditions. -/
theorem force_negative {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n y : ℕ) (l : Ledger n y), Short l →
      2*y ≤ n → 0 < n →
      A * (y:ℝ)^(3/2+e:ℝ) < Real.sqrt n * pairCoefficient y →
      crossingNet l < 0 := by
  obtain ⟨A,hA,h⟩ := height_error he
  refine ⟨A,hA,?_⟩
  intro n y l hs hy hn ht
  apply density_test l hs (err := A * Real.sqrt n * (y:ℝ)^(3/2+e:ℝ))
  · unfold lowMass
    change |(∑ z ∈ actualPairs n y, 2*(μ z.1:ℝ)*(μ z.2:ℝ)) - _| ≤ _
    rw [actual_reindex]
    exact h n y (by exact_mod_cast hy)
  · have hp : 0 < Real.sqrt n := by positivity
    have h' := mul_lt_mul_of_pos_left ht hp
    rw [← mul_assoc, mul_comm (Real.sqrt n) A, ← mul_assoc, Real.mul_self_sqrt (by positivity)] at h'
    exact h'

/-- Under the same condition the corrected crossing contribution is already
within the permitted error scale at the cube-root cutoff. -/
theorem corrected_crossings {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ l : Ledger n (Nat.nthRoot 3 n), Short l →
      |crossingNet l + (n:ℝ)*pairCoefficient (Nat.nthRoot 3 n)| ≤
        A * (n:ℝ)^(1+e) := by
  obtain ⟨A,hA,h⟩ := actual_cube_root_error he
  refine ⟨A,hA,?_⟩
  intro n hn l hs
  rw [masked_prediction l hs, show -lowMass n (Nat.nthRoot 3 n) + (n:ℝ)*pairCoefficient (Nat.nthRoot 3 n) = -(lowMass n (Nat.nthRoot 3 n) - (n:ℝ)*pairCoefficient (Nat.nthRoot 3 n)) by ring, abs_neg]
  exact h n hn

end
end AtlasPairs

