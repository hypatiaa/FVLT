import VacuumCharge
import VacuumOperators

/-!
# Normal-ordered vacuum commutator scalars

The constant coefficient of the polynomial Fock vacuum commutator agrees with
the finite contraction at every cutoff for the mixed terms.
-/

namespace FVLT.VirasoroReadout

open Finset FVLT.VacuumOperators

/-- The vacuum coefficient of the commutator of opposite normal-ordered modes. -/
noncomputable def vacuumCommutatorReadout (cutoff m : ℕ) (keep : ℕ → Prop)
    [DecidablePred keep] : ℚ :=
  MvPolynomial.constantCoeff
    (positiveMode cutoff m keep (negativeMode cutoff m keep vacuum) -
     negativeMode cutoff m keep (positiveMode cutoff m keep vacuum))

private theorem pair_weight_sum_eq (m : ℕ) (keep : ℕ → Prop) [DecidablePred keep] :
    (∑ j ∈ pairs m keep, (j : ℚ) * (m - j : ℕ)) =
      ∑ j ∈ range m, if keep j ∧ keep (m - j) then (j : ℚ) * ((m : ℚ) - j) else 0 := by
  rw [pairs, sum_filter]
  calc
    _ = ∑ j ∈ Ioo 0 m,
        if keep j ∧ keep (m - j) then (j : ℚ) * ((m : ℚ) - j) else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [Nat.cast_sub (mem_Ioo.mp hj).2.le]
    _ = _ := by
      apply sum_subset
      · intro j hj
        exact mem_range.mpr (mem_Ioo.mp hj).2
      · intro j hj hnot
        have hjzero : j = 0 := by
          by_contra h
          exact hnot (mem_Ioo.mpr ⟨Nat.pos_of_ne_zero h, mem_range.mp hj⟩)
        subst j
        simp

theorem ambient_vacuum_commutator (cutoff m : ℕ) :
    vacuumCommutatorReadout cutoff m (fun _ => True) = ((m : ℚ) ^ 3 - m) / 12 := by
  rw [vacuumCommutatorReadout, vacuum_commutator, pair_weight_sum_eq, ← ambientVacuum_eq]
  simp [ambientVacuum, div_eq_mul_inv, mul_comm]

theorem coprime_vacuum_commutator (N cutoff m : ℕ) :
    vacuumCommutatorReadout cutoff m (fun j => Nat.Coprime j N) = coprimeVacuum N m := by
  rw [vacuumCommutatorReadout, vacuum_commutator, pair_weight_sum_eq]
  simp [coprimeVacuum, div_eq_mul_inv, mul_comm]

theorem no_uniform_coprime_vacuum_commutator_charge {N : ℕ} (hN : Even N) (cutoff : ℕ) :
    ¬ ∃ c : ℚ, ∀ m : ℕ,
      vacuumCommutatorReadout cutoff m (fun j => Nat.Coprime j N) =
        c * (((m : ℚ) ^ 3 - m) / 12) := by
  rintro ⟨c, hc⟩
  apply no_uniform_coprime_charge hN
  exact ⟨c, fun m => by simpa only [coprime_vacuum_commutator] using hc m⟩

end FVLT.VirasoroReadout
