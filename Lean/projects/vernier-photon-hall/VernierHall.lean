import VernierPhoton
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace FVLT.VernierPhoton

open Finset
noncomputable section

/-- Compare two tooth addresses on one integer clock. Reversing the pair
handles the other ordering. Both weights start at phase one at tick zero. -/
theorem pair_return_iff {q r a b : ℕ} (hq : 0 < q) (hr : 0 < r)
    (h : b * q ≤ a * r) (n : ℕ) :
    beat q a n = beat r b n ↔ q * r ∣ n * (a * r - b * q) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have ratio : beat q a n / beat r b n = beat (q*r) (a*r-b*q) n := by
    unfold beat
    rw [← Complex.exp_sub]
    congr 1
    push_cast [Nat.cast_sub h]
    field_simp
  rw [← beat_nat_eq_one_iff (Nat.mul_pos hq hr), ← ratio]
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).symm

def activeDenoms (X : ℕ) : Finset ℕ :=
  (Ioc (X / 2) X).filter (fun q => q.Coprime 6 ∧ ArithmeticFunction.moebius q ≠ 0)

def signedWeight (w : ℕ → ℂ) (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℤ) * w q

/-- A Hall shell match expands to two opposite-sign denominator matches.
Any injection on these endpoints has this exact decomposition, regardless
of the choice of edges. The complement includes boundary and mixed pairs
unless their endpoints have also been matched. -/
theorem signed_band_decomposition (X : ℕ) (w : ℕ → ℂ) (P : Finset ℕ) (f : ℕ → ℕ)
    (hinj : Set.InjOn f P) (hp : P ⊆ activeDenoms X) (hn : P.image f ⊆ activeDenoms X)
    (pos : ∀ p ∈ P, ArithmeticFunction.moebius p = 1)
    (neg : ∀ p ∈ P, ArithmeticFunction.moebius (f p) = -1) :
    ∑ q ∈ activeDenoms X, signedWeight w q =
      (∑ p ∈ P, (w p - w (f p))) +
      ∑ q ∈ activeDenoms X \ (P ∪ P.image f), signedWeight w q := by
  classical
  have hd : Disjoint P (P.image f) := by
    rw [Finset.disjoint_left]
    intro p hpos hneg
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hneg
    have h1 := pos _ hpos
    have h2 := neg _ hj
    omega
  have hsub : P ∪ P.image f ⊆ activeDenoms X := union_subset hp hn
  have hsplit := sum_sdiff hsub (f := signedWeight w)
  rw [sum_union hd, sum_image hinj] at hsplit
  have pp : ∑ p ∈ P, signedWeight w p = ∑ p ∈ P, w p := by
    apply sum_congr rfl
    intro p h
    simp [signedWeight, pos p h]
  have nn : ∑ p ∈ P, signedWeight w (f p) = -(∑ p ∈ P, w (f p)) := by
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro p h
    simp [signedWeight, neg p h]
  rw [pp, nn] at hsplit
  rw [Finset.sum_sub_distrib]
  linear_combination -hsplit

/-- Removing matched denominators at tick n is valid if their actual
increments agree there. The two differences avoid any choice of ordering. -/
theorem band_at_common_ticks (X n : ℕ) (tooth : ℕ → ℕ)
    (P : Finset ℕ) (f : ℕ → ℕ) (hinj : Set.InjOn f P)
    (hp : P ⊆ activeDenoms X) (hn : P.image f ⊆ activeDenoms X)
    (pos : ∀ p ∈ P, ArithmeticFunction.moebius p = 1)
    (neg : ∀ p ∈ P, ArithmeticFunction.moebius (f p) = -1)
    (clock : ∀ p ∈ P, p * f p ∣ n *
      ((tooth p * f p - tooth (f p) * p) + (tooth (f p) * p - tooth p * f p))) :
    let w := fun q => beat q (tooth q) n
    ∑ q ∈ activeDenoms X, signedWeight w q =
      ∑ q ∈ activeDenoms X \ (P ∪ P.image f), signedWeight w q := by
  dsimp only
  rw [signed_band_decomposition X _ P f hinj hp hn pos neg]
  suffices hz : ∀ p ∈ P, beat p (tooth p) n = beat (f p) (tooth (f p)) n by
    simp [sum_eq_zero (fun p h => sub_eq_zero.mpr (hz p h))]
  intro p h
  have hpos (j : ℕ) (hj : j ∈ activeDenoms X) : 0 < j :=
    Nat.zero_lt_of_lt ((mem_Ioc.mp (mem_filter.mp hj).1).1)
  have h1 := hpos _ (hp h)
  have h2 := hpos _ (hn (mem_image_of_mem f h))
  rcases le_total (tooth (f p) * p) (tooth p * f p) with hle | hle
  · exact (pair_return_iff h1 h2 hle n).2 (by simpa [Nat.sub_eq_zero_of_le hle] using clock p h)
  · symm
    apply (pair_return_iff h2 h1 hle n).2
    rw [mul_comm (f p) p]
    simpa [Nat.sub_eq_zero_of_le hle] using clock p h

/-- A real policy-3 shell edge at X=395, with the unit tooth on each
denominator. At this tick three endpoints return and the fourth does not. -/
theorem example_395_phase_leak :
    let n : ℕ := 391 * 395 * 389
    beat 391 1 n + beat 395 1 n - (beat 385 1 n + beat 389 1 n) ≠ 0 := by
  dsimp only
  have h (q n : ℕ) (hq : 0 < q) : beat q 1 n = 1 ↔ q ∣ n := by
    simpa only [mul_one] using beat_nat_eq_one_iff hq 1 n
  rw [(h 391 _ (by decide)).2 (by decide), (h 395 _ (by decide)).2 (by decide),
    (h 389 _ (by decide)).2 (by decide)]
  intro hz
  have hh : beat 385 1 (391 * 395 * 389 : ℕ) = 1 := by linear_combination -hz
  exact (by decide : ¬ 385 ∣ 391 * 395 * 389) ((h 385 _ (by decide)).1 hh)

#print axioms pair_return_iff
#print axioms signed_band_decomposition
#print axioms band_at_common_ticks
#print axioms example_395_phase_leak

/-- The exact residual on the four endpoints, retaining its rational phase. -/
theorem example_395_exact_residual :
    let n : ℕ := 391 * 395 * 389
    beat 391 1 n + beat 395 1 n - (beat 385 1 n + beat 389 1 n) =
      1 - beat 77 48 1 := by
  dsimp only
  have returned (q : ℕ) (hq : 0 < q) (hd : q ∣ 391 * 395 * 389) :
      beat q 1 (391 * 395 * 389 : ℕ) = 1 :=
    (beat_nat_eq_one_iff hq 1 _).2 (by simpa using hd)
  rw [returned 391 (by decide) (by decide), returned 395 (by decide) (by decide),
      returned 389 (by decide) (by decide)]
  have hr := (relativePhase_shift_iff 0 240 (by decide : 0 < (385 : ℕ)) 1 60078865).2
    (by decide)
  simp only [relativePhase_vernierKet] at hr
  have hr' : beat 385 1 (391 * 395 * 389 : ℕ) = beat 77 48 1 := by
    convert hr using 1 <;> unfold beat <;> norm_num
  rw [hr']
  ring

#print axioms example_395_exact_residual

end
end FVLT.VernierPhoton
