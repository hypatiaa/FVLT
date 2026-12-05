import OrbitalFirstPivot
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.FunProp

/-! Recover both unitriangular factors of the active lower-left block continuously
when the head is fixed and every pivot is nonzero. -/

open Set Topology

namespace LiuOrbitalStep

abbrev Block (F : Type*) (n : ℕ) := Fin n → Fin n → F

def LowerUnitriangular {F : Type*} [Zero F] [One F] {n : ℕ} (E : Block F n) : Prop :=
  (∀ i, E i i = 1) ∧ ∀ i j, i < j → E i j = 0

def UpperUnitriangular {F : Type*} [Zero F] [One F] {n : ℕ} (A : Block F n) : Prop :=
  (∀ i, A i i = 1) ∧ ∀ i j, j < i → A i j = 0

private def schur {F : Type*} [Field F] {n : ℕ} (p0 : F) (M : Block F (n+1)) : Block F n :=
  fun i j => M i.succ j.succ - M i.succ 0 * M 0 j.succ / p0

private theorem continuous_schur {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] {n : ℕ} (p0 : F) : Continuous (schur (n := n) p0) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [schur, div_eq_mul_inv]
  fun_prop

/-- Over a fixed nonzero head, reading `E` and `A` from `E diag(p) A` is a continuous operation.
The recovery maps are defined on the entire matrix space. -/
theorem exists_continuous_triangular_recovery {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (n : ℕ) (p : Fin n → F) (hp : ∀ i, p i ≠ 0) :
    ∃ recoverL recoverU : Block F n → Block F n, Continuous recoverL ∧ Continuous recoverU ∧
      ∀ E A : Block F n, LowerUnitriangular E → UpperUnitriangular A →
        recoverL (lowerLeftEntry E A p) = E ∧ recoverU (lowerLeftEntry E A p) = A := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const, fun E A _ _ => ⟨?_, ?_⟩⟩
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨rL, rU, hrL, hrU, hrec⟩ := ih (fun i => p i.succ) (fun i => hp i.succ)
    let recoverL (M : Block F (n+1)) : Block F (n+1) := fun i j =>
      Fin.cases (M i 0 / p 0) (fun b => Fin.cases 0 (fun a => rL (schur (p 0) M) a b) i) j
    let recoverU (M : Block F (n+1)) : Block F (n+1) := fun i j =>
      Fin.cases (M 0 j / p 0) (fun a => Fin.cases 0 (fun b => rU (schur (p 0) M) a b) j) i
    have hL : Continuous recoverL := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      cases j using Fin.cases with
      | zero => simp only [recoverL, Fin.cases_zero, div_eq_mul_inv]; fun_prop
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa only [recoverL, Fin.cases_succ, Fin.cases_zero] using continuous_const
        | succ i =>
          exact
            (continuous_apply j).comp ((continuous_apply i).comp (hrL.comp (continuous_schur (p 0))))
    have hU : Continuous recoverU := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      cases i using Fin.cases with
      | zero => simp only [recoverU, Fin.cases_zero, div_eq_mul_inv]; fun_prop
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa only [recoverU, Fin.cases_succ, Fin.cases_zero] using continuous_const
        | succ j =>
          exact
            (continuous_apply j).comp ((continuous_apply i).comp (hrU.comp (continuous_schur (p 0))))
    refine ⟨recoverL, recoverU, hL, hU, ?_⟩
    intro E A hE hA
    have leftZero (j : Fin n) : E 0 j.succ = 0 := hE.2 0 _ (Fin.succ_pos j)
    have rightZero (i : Fin n) : A i.succ 0 = 0 := hA.2 _ 0 (Fin.succ_pos i)
    obtain ⟨-, hcol, hrow, htail⟩ :=
      orbital_first_pivot E A p (hE.1 0) (hA.1 0) leftZero rightZero (hp 0)
    have hschur : schur (p 0) (lowerLeftEntry E A p) =
        lowerLeftEntry (fun i j => E i.succ j.succ) (fun i j => A i.succ j.succ)
          (fun i => p i.succ) := funext fun i => funext (htail i)
    have hEtail : LowerUnitriangular (fun i j : Fin n => E i.succ j.succ) :=
      ⟨fun i => hE.1 i.succ, fun i j hij => hE.2 _ _ (Fin.succ_lt_succ_iff.mpr hij)⟩
    have hAtail : UpperUnitriangular (fun i j : Fin n => A i.succ j.succ) :=
      ⟨fun i => hA.1 i.succ, fun i j hji => hA.2 _ _ (Fin.succ_lt_succ_iff.mpr hji)⟩
    obtain ⟨eL, eU⟩ := hrec _ _ hEtail hAtail
    constructor
    · funext i j
      cases j using Fin.cases with
      | zero => exact hcol i
      | succ j =>
        cases i using Fin.cases with
        | zero => exact (leftZero j).symm
        | succ i => simp only [recoverL, Fin.cases_succ, hschur, eL]
    · funext i j
      cases i using Fin.cases with
      | zero => exact hrow j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (rightZero i).symm
        | succ j => simp only [recoverU, Fin.cases_succ, hschur, eU]

/-- The unitriangular factors of every active block in a compact input family lie in common
compact sets. These bounds concern the lower-left block of §10.4 at a fixed head. -/
theorem compact_triangular_factors {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] {n : ℕ} (p : Fin n → F) (hp : ∀ i, p i ≠ 0)
    {C : Set (Block F n)} (hc : IsCompact C) :
    ∃ L U : Set (Block F n), IsCompact L ∧ IsCompact U ∧
      ∀ E A : Block F n, LowerUnitriangular E → UpperUnitriangular A →
        lowerLeftEntry E A p ∈ C → E ∈ L ∧ A ∈ U := by
  obtain ⟨rL, rU, hL, hU, heq⟩ := exists_continuous_triangular_recovery n p hp
  refine ⟨rL '' C, rU '' C, hc.image hL, hc.image hU, ?_⟩
  intro E A hE hA hm
  obtain ⟨eL, eU⟩ := heq E A hE hA
  exact ⟨⟨_, hm, eL⟩, ⟨_, hm, eU⟩⟩

#print axioms exists_continuous_triangular_recovery
#print axioms compact_triangular_factors

end LiuOrbitalStep
