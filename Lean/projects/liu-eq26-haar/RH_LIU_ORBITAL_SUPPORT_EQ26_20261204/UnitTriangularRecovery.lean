import OrbitalTriangularRecovery
import Mathlib.Topology.Algebra.Group.Units

/-! Recover the unitriangular factors of an orbital block over a commutative
topological ring, allowing the head to vary in the topological space of units. -/

namespace LiuOrbitalStep

/-- Eliminate the first pivot using the inverse coordinate of the first head unit. -/
theorem orbital_first_unit_pivot {R : Type*} [CommRing R] {n : ℕ}
    (E A : Block R (n+1)) (p : Fin (n+1) → Rˣ)
    (hE00 : E 0 0 = 1) (hA00 : A 0 0 = 1)
    (hEtri : ∀ a : Fin n, E 0 a.succ = 0) (hAtri : ∀ a : Fin n, A a.succ 0 = 0) :
    let M := lowerLeftEntry E A (fun i => (p i : R))
    M 0 0 = (p 0 : R) ∧
      (∀ i, M i 0 * (↑((p 0)⁻¹) : R) = E i 0) ∧
      (∀ j, M 0 j * (↑((p 0)⁻¹) : R) = A 0 j) ∧
      ∀ i j : Fin n,
        M i.succ j.succ - M i.succ 0 * M 0 j.succ * (↑((p 0)⁻¹) : R) =
          lowerLeftEntry (fun a b => E a.succ b.succ) (fun a b => A a.succ b.succ)
            (fun a => (p a.succ : R)) i j := by
  let M := lowerLeftEntry E A (fun i => (p i : R))
  change M 0 0 = (p 0 : R) ∧ _ ∧ _ ∧ _
  have hcol (i : Fin (n+1)) : M i 0 = E i 0 * (p 0 : R) := by
    simp [M, lowerLeftEntry, Fin.sum_univ_succ, hA00, hAtri]
  have hrow (j : Fin (n+1)) : M 0 j = A 0 j * (p 0 : R) := by
    simp [M, lowerLeftEntry, Fin.sum_univ_succ, hE00, hEtri, mul_comm]
  refine ⟨by rw [hcol, hE00, one_mul], ?_, ?_, ?_⟩
  · intro i
    change M i 0 * (↑((p 0)⁻¹) : R) = E i 0
    simp [hcol, mul_assoc]
  · intro j
    change M 0 j * (↑((p 0)⁻¹) : R) = A 0 j
    simp [hrow, mul_assoc]
  · intro i j
    have hremove : M i.succ 0 * M 0 j.succ * (↑((p 0)⁻¹) : R) =
        E i.succ 0 * (p 0 : R) * A 0 j.succ := by
      rw [hcol, hrow, mul_assoc (E i.succ 0 * (p 0 : R))]
      simp [mul_assoc]
    rw [hremove]
    simp only [lowerLeftEntry]
    rw [Fin.sum_univ_succ]
    ring

private def unitSchur {R : Type*} [CommRing R] {n : ℕ} (p : Rˣ)
    (M : Block R (n+1)) : Block R n :=
  fun i j => M i.succ j.succ - M i.succ 0 * M 0 j.succ * (↑(p⁻¹) : R)

/-- Recover both factors continuously in the head and in the input block. The head
has the product topology of the unit group and the block can be an arbitrary matrix. -/
theorem exists_joint_continuous_unit_triangular_recovery {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (n : ℕ) :
    ∃ recoverL recoverU : ((Fin n → Rˣ) × Block R n) → Block R n,
      Continuous recoverL ∧ Continuous recoverU ∧
      ∀ (p : Fin n → Rˣ) (E A : Block R n), LowerUnitriangular E → UpperUnitriangular A →
        recoverL (p, lowerLeftEntry E A (fun i => (p i : R))) = E ∧
        recoverU (p, lowerLeftEntry E A (fun i => (p i : R))) = A := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const, fun p E A _ _ => ⟨?_, ?_⟩⟩
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨rL, rU, hrL, hrU, hrec⟩ := ih
    let tail (X : (Fin (n+1) → Rˣ) × Block R (n+1)) : (Fin n → Rˣ) × Block R n :=
      (fun i => X.1 i.succ, unitSchur (X.1 0) X.2)
    let recoverL (X : (Fin (n+1) → Rˣ) × Block R (n+1)) : Block R (n+1) := fun i j =>
      Fin.cases (X.2 i 0 * (↑((X.1 0)⁻¹) : R))
        (fun b => Fin.cases 0 (fun a => rL (tail X) a b) i) j
    let recoverU (X : (Fin (n+1) → Rˣ) × Block R (n+1)) : Block R (n+1) := fun i j =>
      Fin.cases (X.2 0 j * (↑((X.1 0)⁻¹) : R))
        (fun a => Fin.cases 0 (fun b => rU (tail X) a b) j) i
    have hInv : Continuous
        (fun X : (Fin (n+1) → Rˣ) × Block R (n+1) => (↑((X.1 0)⁻¹) : R)) :=
      Units.continuous_coe_inv.comp ((continuous_apply 0).comp continuous_fst)
    have hEntry (i j : Fin (n+1)) : Continuous
        (fun X : (Fin (n+1) → Rˣ) × Block R (n+1) => X.2 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    have hTail : Continuous tail := by
      refine (continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk ?_
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact (hEntry i.succ j.succ).sub (((hEntry i.succ 0).mul (hEntry 0 j.succ)).mul hInv)
    have hL : Continuous recoverL := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      cases j using Fin.cases with
      | zero =>
        simp only [recoverL, Fin.cases_zero]
        exact (hEntry i 0).mul hInv
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa only [recoverL, Fin.cases_succ, Fin.cases_zero] using continuous_const
        | succ i =>
          exact (continuous_apply j).comp ((continuous_apply i).comp (hrL.comp hTail))
    have hU : Continuous recoverU := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      cases i using Fin.cases with
      | zero =>
        simp only [recoverU, Fin.cases_zero]
        exact (hEntry 0 j).mul hInv
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa only [recoverU, Fin.cases_succ, Fin.cases_zero] using continuous_const
        | succ j =>
          exact (continuous_apply j).comp ((continuous_apply i).comp (hrU.comp hTail))
    refine ⟨recoverL, recoverU, hL, hU, ?_⟩
    intro p E A hE hA
    have leftZero (j : Fin n) : E 0 j.succ = 0 := hE.2 0 _ (Fin.succ_pos j)
    have rightZero (i : Fin n) : A i.succ 0 = 0 := hA.2 _ 0 (Fin.succ_pos i)
    obtain ⟨-, hcol, hrow, htail⟩ :=
      orbital_first_unit_pivot E A p (hE.1 0) (hA.1 0) leftZero rightZero
    have hschur : unitSchur (p 0) (lowerLeftEntry E A (fun i => (p i : R))) =
        lowerLeftEntry (fun i j => E i.succ j.succ) (fun i j => A i.succ j.succ)
          (fun i => (p i.succ : R)) := funext fun i => funext (htail i)
    have hEtail : LowerUnitriangular (fun i j : Fin n => E i.succ j.succ) :=
      ⟨fun i => hE.1 i.succ, fun i j hij => hE.2 _ _ (Fin.succ_lt_succ_iff.mpr hij)⟩
    have hAtail : UpperUnitriangular (fun i j : Fin n => A i.succ j.succ) :=
      ⟨fun i => hA.1 i.succ, fun i j hji => hA.2 _ _ (Fin.succ_lt_succ_iff.mpr hji)⟩
    obtain ⟨eL, eU⟩ := hrec (fun i => p i.succ) _ _ hEtail hAtail
    constructor
    · funext i j
      cases j using Fin.cases with
      | zero => exact hcol i
      | succ j =>
        cases i using Fin.cases with
        | zero => exact (leftZero j).symm
        | succ i => simp only [recoverL, Fin.cases_succ, tail, hschur, eL]
    · funext i j
      cases i using Fin.cases with
      | zero => exact hrow j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (rightZero i).symm
        | succ j => simp only [recoverU, Fin.cases_succ, tail, hschur, eU]

/-- The fixed-head specialization gives continuous recovery on the entire block space. -/
theorem exists_continuous_unit_triangular_recovery {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (n : ℕ) (p : Fin n → Rˣ) :
    ∃ recoverL recoverU : Block R n → Block R n, Continuous recoverL ∧ Continuous recoverU ∧
      ∀ E A : Block R n, LowerUnitriangular E → UpperUnitriangular A →
        recoverL (lowerLeftEntry E A (fun i => (p i : R))) = E ∧
        recoverU (lowerLeftEntry E A (fun i => (p i : R))) = A := by
  obtain ⟨rL, rU, hL, hU, hrec⟩ := exists_joint_continuous_unit_triangular_recovery (R := R) n
  have hPair : Continuous (fun M : Block R n => (p, M)) := continuous_const.prodMk continuous_id
  exact ⟨fun M => rL (p, M), fun M => rU (p, M), hL.comp hPair, hU.comp hPair, hrec p⟩

#print axioms orbital_first_unit_pivot
#print axioms exists_joint_continuous_unit_triangular_recovery
#print axioms exists_continuous_unit_triangular_recovery

end LiuOrbitalStep
