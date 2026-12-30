import ShiftMean
import Mathlib.Basic.Complex.Basic

namespace LateFold

theorem filterRoot (z : ℂ) (q : ℕ) (hz : z^q = 1) :
    (∑ r ∈ Finset.range q, z^r) = if z = 1 then (q : ℂ) else 0 := by
  split
  · subst z
    simp
  next h =>
    have u := geom_sum_mul z q
    rw [hz, sub_self] at u
    exact (mul_eq_zero.mp u).resolve_right (sub_ne_zero.mpr h)

theorem harmonic (m : ℕ) (v : ℕ → ℝ) (U : ℝ)
    (hv : ∀ i < m, |v i| ≤ U * (1 / ((i:ℝ)+1))) :
    |∑ i ∈ Finset.range m, v i| ≤
      U*(∑ i ∈ Finset.range m, 1/((i:ℝ)+1)) := by
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i hi => hv i (Finset.mem_range.mp hi)

theorem boundary (q : ℕ) (v : ℕ → ℝ) (D : ℝ)
    (h : ∀ i < q, |v i| ≤ 3*D) :
    |∑ i ∈ Finset.range q, v i| ≤ (q:ℝ)*(3*D) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := Finset.range q)
    (fun i hi => h i (Finset.mem_range.mp hi)))

theorem estimate (m : ℕ) (v : ℕ → ℝ) (U R J T E : ℝ)
    (hv : ∀ i < m, |v i| ≤ U * (1 / ((i:ℝ)+1)))
    (hr : R = (∑ i ∈ Finset.range m, v i) + J + T)
    (he : |J| + |T| ≤ E) :
    |R| ≤ U*(∑ i ∈ Finset.range m, 1/((i:ℝ)+1)) + E := by
  rw [hr, add_assoc]
  apply (abs_add_le _ _).trans
  exact add_le_add (harmonic m v U hv) ((abs_add_le _ _).trans he)

theorem survivors (F B P E N : ℝ)
    (hf : |F| ≤ E) (hb : |B| ≤ E) (hp : |P| ≤ 96*N) :
    |F - 2*B + P| ≤ 3*E + 96*N := by
  rw [abs_le] at *
  constructor <;> linarith

theorem transfer (F B P G C R E N : ℝ)
    (hf : |F| ≤ E) (hb : |B| ≤ E) (hp : |P| ≤ 96*N)
    (hg : |G| ≤ E) (hc : |C| ≤ E) (hr : |R| ≤ 96*N) :
    |(F - 2*B + P) - (G - 2*C + R)| ≤ 6*E + 192*N := by
  apply (abs_sub _ _).trans
  linarith [survivors F B P E N hf hb hp, survivors G C R E N hg hc hr]

end LateFold
#print axioms LateFold.filterRoot
#print axioms LateFold.harmonic
#print axioms LateFold.boundary
#print axioms LateFold.estimate
#print axioms LateFold.survivors
#print axioms LateFold.transfer
