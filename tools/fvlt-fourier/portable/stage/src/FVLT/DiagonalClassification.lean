import FVLT.ArithmeticSelections
import Mathlib.Order.SymmDiff

/-! Converse of the diagonal-omission theorem: every nonarithmetical selection
is the diagonal of some (not necessarily computable) surjective listing. -/
open Set MeasureTheory
namespace FVLT.PrimeBoundary.Hierarchy.Arith

open Formula
open scoped Classical symmDiff

set_option linter.style.haveILetI false

/-- A formula whose meaning is empty. -/
def falseF : Formula := neg (equal 0 0)

/-- A formula whose meaning is universal. -/
def trueF : Formula := equal 0 0

lemma mem_meaning_iff (e : ℕ ≃ Nat.Primes) (a : Formula) (n : ℕ) :
    e n ∈ meaning e a ↔ holds a (fun _ => n) := by
  simp [meaning]

lemma mem_anti_iff (e : ℕ ≃ Nat.Primes) (f : ℕ → Formula) (n : ℕ) :
    e n ∈ anti e f ↔ ¬ holds (f n) (fun _ => n) := by
  simp [anti, meaning]

lemma isSetAlgebra_symmDiff_mem {α : Type*} {F : Set (Set α)}
    (hF : IsSetAlgebra F) {s t : Set α} (hs : s ∈ F) (ht : t ∈ F) :
    s ∆ t ∈ F := by
  rw [symmDiff_def]
  exact hF.union_mem (hF.sdiff_mem hs ht) (hF.sdiff_mem ht hs)

/-- If a selection differs only finitely from an arithmetical selection, it is
arithmetical. -/
theorem mem_total_of_finite_symmDiff (e : ℕ ≃ Nat.Primes) (a : Formula)
    {A : Selection} (hA : (A ∆ meaning e a).Finite) :
    A ∈ (arithmetic e).total := by
  have hM : meaning e a ∈ (arithmetic e).total := by
    rw [all_formulas e]
    exact ⟨a, rfl⟩
  have hD : A ∆ meaning e a ∈ (arithmetic e).total :=
    (arithmetic e).total_base hA
  have hEq : A = meaning e a ∆ (A ∆ meaning e a) := by
    calc
      A = meaning e a ∆ (meaning e a ∆ A) :=
        (symmDiff_symmDiff_cancel_left _ _).symm
      _ = meaning e a ∆ (A ∆ meaning e a) := by
        rw [symmDiff_comm (meaning e a) A]
  rw [hEq]
  exact isSetAlgebra_symmDiff_mem (Tower.total_algebra _) hM hD

/-- Every formula has infinitely many indices at which it disagrees with any
fixed nonarithmetical selection. -/
lemma infinite_disagreement (e : ℕ ≃ Nat.Primes) {A : Selection}
    (hA : A ∉ (arithmetic e).total) (a : Formula) :
    ((fun n => (e n : Nat.Primes)) ⁻¹' (A ∆ meaning e a)).Infinite := by
  intro hfin
  exact hA (mem_total_of_finite_symmDiff e a
    (hfin.of_preimage e.surjective))

lemma exists_formula_surjection : ∃ ψ : ℕ → Formula, Function.Surjective ψ := by
  letI : Nonempty Formula := ⟨equal 0 0⟩
  obtain ⟨ψ, hψ⟩ :=
    (Set.countable_univ (α := Formula)).exists_surjective Set.univ_nonempty
  refine ⟨fun n => (ψ n : Formula), ?_⟩
  intro a
  obtain ⟨n, hn⟩ := hψ ⟨a, Set.mem_univ a⟩
  exact ⟨n, congrArg Subtype.val hn⟩

/-- Finite sets of indices already used when choosing disagreement witnesses. -/
noncomputable def avoid (D : ℕ → Set ℕ) (hD : ∀ j, (D j).Infinite) :
    ℕ → Finset ℕ
  | 0 => ∅
  | j + 1 =>
      let u := avoid D hD j
      let n := Nat.find ((hD j).exists_notMem_finite (Finset.finite_toSet u))
      insert n u

/-- Choose a disagreement index outside all previously used indices. -/
noncomputable def pick (D : ℕ → Set ℕ) (hD : ∀ j, (D j).Infinite) (j : ℕ) : ℕ :=
  Nat.find ((hD j).exists_notMem_finite
    (Finset.finite_toSet (avoid D hD j)))

lemma avoid_succ (D : ℕ → Set ℕ) (hD : ∀ j, (D j).Infinite) (j : ℕ) :
    avoid D hD (j + 1) = insert (pick D hD j) (avoid D hD j) := rfl

lemma pick_mem (D : ℕ → Set ℕ) (hD : ∀ j, (D j).Infinite) (j : ℕ) :
    pick D hD j ∈ D j := by
  exact (Nat.find_spec ((hD j).exists_notMem_finite
    (Finset.finite_toSet (avoid D hD j)))).1

lemma pick_not_mem_avoid (D : ℕ → Set ℕ) (hD : ∀ j, (D j).Infinite) (j : ℕ) :
    pick D hD j ∉ avoid D hD j := by
  exact (Nat.find_spec ((hD j).exists_notMem_finite
    (Finset.finite_toSet (avoid D hD j)))).2

lemma avoid_mono (D : ℕ → Set ℕ) (hD : ∀ j, (D j).Infinite) :
    Monotone (avoid D hD) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [avoid_succ]
  exact Finset.subset_insert _ _

lemma pick_injective (D : ℕ → Set ℕ) (hD : ∀ j, (D j).Infinite) :
    Function.Injective (pick D hD) := by
  have hne : ∀ {i j : ℕ}, i < j → pick D hD i ≠ pick D hD j := by
    intro i j hij heq
    have hi' : pick D hD i ∈ avoid D hD (i + 1) := by
      rw [avoid_succ]
      exact Finset.mem_insert_self _ _
    have hi : pick D hD i ∈ avoid D hD j :=
      avoid_mono D hD (Nat.succ_le_of_lt hij) hi'
    apply pick_not_mem_avoid D hD j
    rwa [← heq]
  intro i j heq
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact (hne hij heq).elim
  · exact hij
  · exact (hne hij heq.symm).elim

/-- Fill all unused indices by a formula agreeing with `A` at that index. -/
noncomputable def fill (e : ℕ ≃ Nat.Primes) (A : Selection) (n : ℕ) : Formula :=
  if e n ∈ A then falseF else trueF

/-- Every nonarithmetical selection is the diagonal of a surjective listing. -/
theorem exists_surjective_anti_eq (e : ℕ ≃ Nat.Primes) {A : Selection}
    (hA : A ∉ (arithmetic e).total) :
    ∃ f : ℕ → Formula, Function.Surjective f ∧ anti e f = A := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_formula_surjection
  let D : ℕ → Set ℕ := fun j =>
    (fun n => (e n : Nat.Primes)) ⁻¹' (A ∆ meaning e (ψ j))
  have hD : ∀ j, (D j).Infinite := fun j =>
    infinite_disagreement e hA (ψ j)
  let p := pick D hD
  have hp : Function.Injective p := pick_injective D hD
  let g := fill e A
  let f : ℕ → Formula := Function.extend p ψ g
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨j, rfl⟩ := hψ a
    exact ⟨p j, hp.extend_apply ψ g j⟩
  refine ⟨f, hf, ?_⟩
  ext q
  let n := e.symm q
  have hq : e n = q := e.apply_symm_apply q
  rw [← hq, mem_anti_iff]
  by_cases hn : ∃ j, p j = n
  · obtain ⟨j, hj⟩ := hn
    rw [← hj]
    change (¬ holds (Function.extend p ψ g (p j)) (fun _ => p j) ↔ _)
    rw [hp.extend_apply]
    have hd := pick_mem D hD j
    change e (p j) ∈ A ∆ meaning e (ψ j) at hd
    rw [mem_symmDiff] at hd
    rcases hd with hd | hd
    · have hA' : e (p j) ∈ A := hd.1
      have hn' : ¬ holds (ψ j) (fun _ => p j) :=
        (mem_meaning_iff e (ψ j) (p j)).not.mp hd.2
      simp [hA', hn']
    · have hy' : holds (ψ j) (fun _ => p j) :=
        (mem_meaning_iff e (ψ j) (p j)).mp hd.1
      have hA' : e (p j) ∉ A := hd.2
      simp [hA', hy']
  · have hf' : f n = g n := Function.extend_apply' ψ g n hn
    rw [hf']
    by_cases hAn : e n ∈ A
    · simp [g, fill, hAn, falseF, holds]
    · simp [g, fill, hAn, trueF, holds]

/-- The diagonals of all surjective formula listings are exactly the
nonarithmetical selections. -/
theorem anti_surjective_image (e : ℕ ≃ Nat.Primes) :
    anti e '' {f : ℕ → Formula | Function.Surjective f} =
      (arithmetic e).totalᶜ := by
  ext A
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact anti_omitted e f hf
  · intro hA
    obtain ⟨f, hf, heq⟩ := exists_surjective_anti_eq e hA
    exact ⟨f, hf, heq⟩

end FVLT.PrimeBoundary.Hierarchy.Arith