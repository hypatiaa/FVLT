import VacuumOperators

/-! Pointwise stabilization of the ambient normal-ordered modes on polynomial states. -/
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
namespace FVLT.VacuumOperators

def truncMode (z : ℤ) (c : ℕ) : Fock →ₗ[ℚ] Fock :=
  if z < 0 then negativeMode c z.natAbs (fun _ => True)
  else positiveMode c z.natAbs (fun _ => True)

private theorem tail_annihilate (v : Fock) {j : ℕ} (h : v.vars.sup id < j) :
    annihilate j v = 0 := by
  have hn : j ∉ v.vars := fun hj => (not_le_of_gt h) (Finset.le_sup (f := id) hj)
  simp [annihilate_apply, pderiv_eq_zero_of_notMem_vars hn]

private theorem mixed_sum_stable (m c d : ℕ) (hcd : c ≤ d) (f : ℕ → Fock)
    (ht : ∀ i, c ≤ i → f i = 0) :
    ∑ i ∈ mixedLabels c m (fun _ => True), f i =
    ∑ i ∈ mixedLabels d m (fun _ => True), f i := by
  simp only [mixedLabels, and_self]
  apply Finset.sum_subset
  · intro i hi
    simp_all [Finset.mem_Ioo]
    omega
  · intro i hi hn
    apply ht
    simp_all [Finset.mem_Ioo]

theorem truncMode_stable (z : ℤ) (v : Fock) {c d : ℕ}
    (h : v.vars.sup id < c) (hcd : c ≤ d) :
    truncMode z c v = truncMode z d v := by
  unfold truncMode
  split
  · simp only [negativeMode, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    congr 1
    apply mixed_sum_stable _ _ _ hcd
    intro i hi
    rw [tail_annihilate v (lt_of_lt_of_le h hi), map_zero]
  · simp only [positiveMode, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    congr 1
    apply mixed_sum_stable _ _ _ hcd
    intro i hi
    rw [tail_annihilate v (j := z.natAbs + i) (by omega), map_zero]

private def act (z : ℤ) (v : Fock) : Fock := truncMode z (v.vars.sup id + 1) v

private theorem act_eq (z : ℤ) (v : Fock) {c : ℕ} (h : v.vars.sup id < c) :
    act z v = truncMode z c v := truncMode_stable z v (by omega) (by omega)

def mode (z : ℤ) : Fock →ₗ[ℚ] Fock where
  toFun := act z
  map_add' u v := by
    let c := max ((u + v).vars.sup id) (max (u.vars.sup id) (v.vars.sup id)) + 1
    rw [act_eq z (u+v) (c := c) (by dsimp [c]; omega),
      act_eq z u (c := c) (by dsimp [c]; omega), act_eq z v (c := c) (by dsimp [c]; omega), map_add]
  map_smul' r v := by
    let c := max ((r • v).vars.sup id) (v.vars.sup id) + 1
    rw [act_eq z (r • v) (c := c) (by dsimp [c]; omega), act_eq z v (c := c) (by dsimp [c]; omega),
      map_smul]
    rfl

theorem mode_eq_truncMode (z : ℤ) (v : Fock) {c : ℕ} (h : v.vars.sup id < c) :
    mode z v = truncMode z c v := act_eq z v h

end FVLT.VacuumOperators
