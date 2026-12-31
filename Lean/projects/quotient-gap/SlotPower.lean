import SixGrid
import TailPower
open MeasureTheory PartnerBand SixGrid TailPower
noncomputable section
namespace SlotPower

theorem reach (U p : ℕ) (X R H : ℝ) (x : 0 ≤ X) (r : 0 < R)
    (h : R^9 ≤ H) (scale : R^21 ≤ X) (cap : X ≤ (U:ℝ)^p) :
    X*R^30/H ≤ (U:ℝ)^(2*p) := by
  have hp : 0 < H := lt_of_lt_of_le (by positivity) h
  rw [div_le_iff₀ hp, Nat.mul_comm 2 p, pow_mul]
  calc
    X*R^30 = X*R^21*R^9 := by ring
    _ ≤ X*X*H := by gcongr
    _ ≤ ((U:ℝ)^p)^2*H := by rw [sq]; gcongr

def Fine (U N p : ℕ) (E : ℝ) :=
  ∀ t : ℝ, |t| ≤ (U:ℝ)^(2*p) → ∀ a b : ℕ, U ≤ a → b ≤ N → a < b → b ≤ 2*a →
    ∀ r : ℕ, r = 1 ∨ r = 5 → ∀ c ∈ Finset.range 7560,
      ‖PrimeLanes.cell (Finset.Ioc a b) (LaneFold.signal r t) 7560 c‖ ≤ E

theorem cover (U N p : ℕ) (E : ℝ) (f : Fine U N p E)
    (t : ℝ) (ht : |t| ≤ (U:ℝ)^(2*p)) : Source U N t (7560*E) := by
  intro a b ua bn ab cap r hr
  rw [disjointSum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range 1260, ∑ _j ∈ Finset.range 6, E := by
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      have u := Finset.mem_range.mp hi
      have v := Finset.mem_range.mp hj
      rw [fine _ _ _ _ u v]
      exact f t ht a b ua bn ab cap r hr _ (Finset.mem_range.mpr (by omega))
    _ = 7560*E := by simp; ring

theorem budget (R F E : ℝ) (s : 15120*R^10*F^2*E ≤ 1) :
    R^10*(2*F^2*(7560*E)) ≤ 1 := by
  convert s using 1
  ring


theorem product (sw odd : Bool) (U a b l r c d v w : ℕ) (n L R M X H : ℝ)
    (hl : 2 ≤ L) (hr : L^3 ≤ R)
    (m : 1 ≤ M) (x : M ≤ X)
    (left : ∀ k ∈ Finset.Ioc a b, M ≤ k ∧ (k:ℝ) ≤ 2*M)
    (right : ∀ k ∈ Finset.Ioc c d, X/M ≤ 3*k ∧ (k:ℝ) ≤ 3*(X/M))
    (xx : X ≤ 2*n) (h : R^9 ≤ H) (base : Real.sqrt n ≤ 64*H*L^24)
    (scaleM : M ≤ Real.sqrt X)
    (N J : ℕ) (F E : ℝ) (hv : 0 ≤ E) (fl : 1 ≤ F)
    (hj : (J:ℝ) ≤ F) (hf : 1+Real.log (N/(U+1) : ℕ) ≤ F)
    (cap : N ≤ 2^J*U) (p : ℕ) (sc : R^21 ≤ X) (up : X ≤ (U:ℝ)^p) (src : Fine U N p E)
    (hb : b ≤ N) (save : 15120*R^10*F^2*E ≤ 1) :
    let A := fun t => FreqGate.first sw odd U a b l r t * FreqGate.first (!sw) odd U c d v w t
    Integrable (density (X/H) A) ∧ R^9*(∫ t, density (X/H) A t) ≤ 6*LogMean.constant X := by
  have xp : 0 ≤ X := by linarith
  have rp : 0 < R := lt_of_lt_of_le (by positivity) hr
  exact TailPower.product sw odd U a b l r c d v w n L R M X H hl hr m x left right xx h base
    scaleM N J F (7560*E) (by positivity) fl hj hf cap
    (fun t ht => cover U N p E src t (ht.trans (reach U p X R H xp rp h sc up)))
    hb (budget R F E save)

end SlotPower
#print axioms SlotPower.reach
#print axioms SlotPower.cover
#print axioms SlotPower.budget
#print axioms SlotPower.product
