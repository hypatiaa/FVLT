import FVLT.ArithmeticSelections

/-! Section 4. Listings range over all surjections, without an effectiveness condition.
The construction reserves strictly increasing indices and fills gaps with constant formulas. -/
open Set Function
namespace FVLT.PrimeBoundary.Hierarchy.Arith

variable (e : ℕ ≃ Nat.Primes) {A : Selection}

/-- A nondefinable selection must disagree with each formula arbitrarily far out. -/
theorem unbounded_disagreement (h : A ∉ (arithmetic e).total) (a : Formula) (b : ℕ) :
    ∃ n > b, (e n ∈ A ↔ e n ∉ meaning e a) := by
  classical
  by_contra bad
  let F := e '' Iic b
  have fin : F.Finite := (finite_Iic b).image e
  have ha : meaning e a ∈ (arithmetic e).total := by
    rw [all_formulas]
    exact mem_range_self a
  have eq : A = (meaning e a \ F) ∪ (A ∩ F) := by
    ext p
    by_cases hp : p ∈ F
    · simp [hp]
    · have hb : b < e.symm p := lt_of_not_ge fun le => hp ⟨e.symm p,le,e.apply_symm_apply p⟩
      have hn : ¬ (e (e.symm p) ∈ A ↔ e (e.symm p) ∉ meaning e a) :=
        fun hh => bad ⟨_,hb,hh⟩
      rw [e.apply_symm_apply] at hn
      simp only [mem_union, mem_sdiff, mem_inter_iff]
      tauto
  have alg := (arithmetic e).total_algebra
  apply h
  rw [eq]
  exact alg.union_mem (alg.sdiff_mem ha ((arithmetic e).total_base fin))
    ((arithmetic e).total_base (fin.inter_of_right A))

/-- Assign a separate disagreement coordinate to each entry of any sequence. -/
theorem reserve_indices (h : A ∉ (arithmetic e).total) (g : ℕ → Formula) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i, (e (k i) ∈ A ↔ e (k i) ∉ meaning e (g i)) := by
  choose next step disagree using fun i b => unbounded_disagreement e h (g i) b
  let k : ℕ → ℕ := Nat.rec (next 0 0) (fun i prev => next (i+1) prev)
  refine ⟨k,strictMono_nat_of_lt_succ (fun i => step (i+1) (k i)),?_⟩
  rintro (_ | i)
  · exact disagree 0 0
  · exact disagree (i+1) (k i)

/-- Realize A while retaining any prescribed enumeration as a subsequence. -/
theorem realize_with_subsequence (h : A ∉ (arithmetic e).total) (g : ℕ → Formula) :
    ∃ f k, StrictMono k ∧ (∀ i, f (k i) = g i) ∧ anti e f = A := by
  classical
  obtain ⟨k,hk,hd⟩ := reserve_indices e h g
  let t := Formula.equal 0 0
  let fill := fun n => if e n ∈ A then Formula.neg t else t
  let f := Function.extend k g fill
  have keep (i : ℕ) : f (k i) = g i := hk.injective.extend_apply g fill i
  refine ⟨f,k,hk,keep,?_⟩
  ext p
  obtain ⟨n,rfl⟩ := e.surjective p
  change (e n ∉ meaning e (f (e.symm (e n)))) ↔ e n ∈ A
  rw [e.symm_apply_apply]
  by_cases hit : ∃ i, k i = n
  · obtain ⟨i,rfl⟩ := hit
    rw [keep]
    exact (hd i).symm
  · rw [show f n = fill n from Function.extend_apply' g fill n hit]
    by_cases hn : e n ∈ A <;> simp [fill,hn,t,meaning,holds]

theorem realize_diagonal (h : A ∉ (arithmetic e).total) :
    ∃ f : ℕ → Formula, Surjective f ∧ anti e f = A := by
  let _ : Nonempty Formula := ⟨.equal 0 0⟩
  obtain ⟨g,hg⟩ := (countable_univ : (univ : Set Formula).Countable).exists_eq_range univ_nonempty
  obtain ⟨f,k,_,keep,he⟩ := realize_with_subsequence e h g
  refine ⟨f,?_,he⟩
  intro a
  obtain ⟨i,hi⟩ := (show a ∈ range g from hg ▸ mem_univ a)
  exact ⟨k i,(keep i).trans hi⟩

/-- Exact range of the diagonal operation on surjective listings. -/
theorem diagonal_spectrum :
    {A | ∃ f : ℕ → Formula, Surjective f ∧ anti e f = A} = ((arithmetic e).total)ᶜ := by
  ext A
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact anti_omitted e f hf
  · exact realize_diagonal e

end FVLT.PrimeBoundary.Hierarchy.Arith
