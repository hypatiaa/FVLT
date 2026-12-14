import FVLT.PrimeStage
import FVLT.HFPurity

/-! Finite stages of the hereditarily finite Ackermann model and their
prime-selection real sections. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open Set MeasureTheory
open FVLT.PrimeBoundary
open FVLT.PrimeBoundary.Hierarchy
open FVLT.PrimeBoundary.Hierarchy.Arith
open FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline

set_option linter.style.haveILetI false

/-- The cumulative finite stages of HF, represented by finite sets of codes. -/
def stage : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => (stage n).powerset.image pack

lemma mem_stage_succ {n x : ℕ} :
    x ∈ stage (n + 1) ↔ ∃ s : Finset ℕ, s ⊆ stage n ∧ pack s = x := by
  simp [stage, Finset.mem_powerset, eq_comm]

lemma stage_transitive_and_mono (n : ℕ) :
    (∀ x ∈ stage n, ∀ y, hfMem y x → y ∈ stage n) ∧
      stage n ⊆ stage (n + 1) := by
  induction n with
  | zero =>
      constructor
      · intro x hx
        simp [stage] at hx
      · intro x hx
        simp [stage] at hx
  | succ n ih =>
      have hmono : stage n ⊆ stage (n + 1) := ih.2
      have htrans : ∀ x ∈ stage (n + 1), ∀ y, hfMem y x → y ∈ stage (n + 1) := by
        intro x hx y hy
        obtain ⟨s, hs, rfl⟩ := mem_stage_succ.mp hx
        exact hmono (hs ((mem_pack y s).mp hy))
      refine ⟨htrans, ?_⟩
      intro x hx
      apply mem_stage_succ.mpr
      refine ⟨Finset.equivBitIndices x, ?_, ?_⟩
      · intro y hy
        exact htrans x hx y hy
      · exact Equiv.symm_apply_apply _ _

lemma stage_transitive (n : ℕ) {x : ℕ} (hx : x ∈ stage n)
    {y : ℕ} (hy : hfMem y x) : y ∈ stage n :=
  (stage_transitive_and_mono n).1 x hx y hy

lemma stage_subset_succ (n : ℕ) : stage n ⊆ stage (n + 1) :=
  (stage_transitive_and_mono n).2

lemma stage_mono {m n : ℕ} (h : m ≤ n) : stage m ⊆ stage n := by
  induction n, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih => exact ih.trans (stage_subset_succ n)

lemma exists_stage_of_finset (s : Finset ℕ)
    (h : ∀ y ∈ s, ∃ n, y ∈ stage n) :
    ∃ n, s ⊆ stage n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [stage]⟩
  | @insert y s hy ih =>
      obtain ⟨ny, hny⟩ := h y (by simp)
      obtain ⟨ns, hns⟩ := ih (fun z hz => h z (by simp [hz]))
      refine ⟨max ny ns, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact stage_mono (Nat.le_max_left _ _) hny
      · exact stage_mono (Nat.le_max_right _ _) (hns hz)

lemma exists_stage (x : HFCode) : ∃ n, x ∈ stage n := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
      obtain ⟨N, hN⟩ := exists_stage_of_finset
        (Finset.equivBitIndices x) (fun y hy => ih y (hfMem_lt hy))
      refine ⟨N + 1, mem_stage_succ.mpr ⟨_, hN, ?_⟩⟩
      exact Equiv.symm_apply_apply _ _

/-- The index sets whose ordinal-coded elements form a member of stage `n`. -/
def stageSelection (n : ℕ) : Set (Set ℕ) :=
  {A | ∃ x ∈ stage n, ∀ m, m ∈ A ↔ hfMem (ordinalCode m) x}

lemma stageSelection_mono {m n : ℕ} (h : m ≤ n) :
    stageSelection m ⊆ stageSelection n := by
  rintro A ⟨x, hx, hA⟩
  exact ⟨x, stage_mono h hx, hA⟩

lemma stageSelection_finite {n : ℕ} {A : Set ℕ}
    (hA : A ∈ stageSelection n) : A.Finite := by
  rcases hA with ⟨x, _, hA⟩
  have hsub : ordinalCode '' A ⊆ (Finset.equivBitIndices x : Set ℕ) := by
    rintro _ ⟨m, hm, rfl⟩
    exact (hA m).mp hm
  have hfin : (ordinalCode '' A).Finite :=
    (Finset.finite_toSet _).subset hsub
  exact (Set.finite_image_iff ordinalCode_injective.injOn).mp hfin

/-- The union of the finite-stage real sections, on index sets. -/
def Sω : Set (Set ℕ) := ⋃ n, stageSelection n

/-- Finite index selections. -/
def finiteIndexSelections : Set (Set ℕ) := {A | A.Finite}

lemma Sω_eq_finiteIndexSelections : Sω = finiteIndexSelections := by
  apply Set.Subset.antisymm
  · intro A hA
    rw [Sω, Set.mem_iUnion] at hA
    obtain ⟨n, hn⟩ := hA
    exact stageSelection_finite hn
  · intro A hA
    let s : Finset ℕ := hA.toFinset.image ordinalCode
    let x := pack s
    have hxA : ∀ m, hfMem (ordinalCode m) x ↔ m ∈ A := by
      intro m
      rw [show hfMem (ordinalCode m) x ↔ ordinalCode m ∈ s from mem_pack _ _]
      simp [s, Finset.mem_image, ordinalCode_injective.eq_iff,
        Set.Finite.mem_toFinset hA]
    obtain ⟨n, hn⟩ := exists_stage x
    apply Set.mem_iUnion.mpr
    exact ⟨n, x, hn, fun m => (hxA m).symm⟩

/-- Finite-stage real sections transported to prime selections. -/
def Sω_prime (e : ℕ ≃ Nat.Primes) : Family :=
  indexImage e '' Sω

lemma indexImage_finiteIndexSelections (e : ℕ ≃ Nat.Primes) :
    indexImage e '' finiteIndexSelections = finiteSelections := by
  ext S
  constructor
  · rintro ⟨A, hA, rfl⟩
    have himg : indexImage e A = e '' A := by
      ext p
      constructor
      · intro hp
        exact ⟨e.symm p, hp, by simp⟩
      · rintro ⟨n, hn, rfl⟩
        simpa [indexImage] using hn
    rw [himg]
    exact hA.image _
  · intro hS
    have himg : e '' indexPreimage e S = S := by
      ext p
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact hn
      · intro hp
        exact ⟨e.symm p, by simpa [indexPreimage] using hp, by simp⟩
    have hfin : (indexPreimage e S).Finite := by
      apply (Set.finite_image_iff (s := indexPreimage e S) (f := e)
        (fun x _ y _ h => e.injective h)).mp
      rwa [himg]
    exact ⟨indexPreimage e S, hfin, indexImage_preimage e S⟩

lemma Sω_prime_eq_finiteSelections (e : ℕ ≃ Nat.Primes) :
    Sω_prime e = finiteSelections := by
  unfold Sω_prime
  rw [Sω_eq_finiteIndexSelections]
  exact indexImage_finiteIndexSelections e

/-- Boolean closure at stage `ω`. -/
def Bω (e : ℕ ≃ Nat.Primes) : Family :=
  generateSetAlgebra (finiteSelections ∪ Sω_prime e)

/-- Boolean closure of a finite stage. -/
def Bstage (e : ℕ ≃ Nat.Primes) (n : ℕ) : Family :=
  generateSetAlgebra (finiteSelections ∪ indexImage e '' stageSelection n)

lemma indexImage_stageSelection_subset (e : ℕ ≃ Nat.Primes) (n : ℕ) :
    indexImage e '' stageSelection n ⊆ finiteSelections := by
  rintro _ ⟨A, hA, rfl⟩
  have hfin : A ∈ finiteIndexSelections := stageSelection_finite hA
  have hmem : indexImage e A ∈ indexImage e '' finiteIndexSelections :=
    ⟨A, hfin, rfl⟩
  rwa [indexImage_finiteIndexSelections] at hmem

lemma Bstage_eq_finiteCofinite (e : ℕ ≃ Nat.Primes) (n : ℕ) :
    Bstage e n = finiteCofinite := by
  unfold Bstage
  rw [Set.union_eq_left.mpr (indexImage_stageSelection_subset e n)]
  exact finite_boolean_closure

lemma Bω_eq_finiteCofinite (e : ℕ ≃ Nat.Primes) :
    Bω e = finiteCofinite := by
  unfold Bω
  rw [Sω_prime_eq_finiteSelections, Set.union_self]
  exact finite_boolean_closure

lemma Sω_subset_Sω1 (e : ℕ ≃ Nat.Primes) :
    Sω_prime e ⊆ primeRealSection e := by
  rw [Sω_prime_eq_finiteSelections, primeRealSection_eq_total]
  exact (arithmetic e).total_base

lemma Bω_subset_Bω1 (e : ℕ ≃ Nat.Primes) : Bω e ⊆ Bω1 e := by
  rw [Bω_eq_finiteCofinite, Bω1_eq_total, ← zero_level e]
  exact (arithmetic e).into_total 0

end FVLT.PrimeBoundary.Hierarchy.Constructible