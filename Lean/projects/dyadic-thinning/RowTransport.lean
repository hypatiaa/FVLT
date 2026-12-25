import Potential

/- Candidate for Lean 4.35.0. Import the dyadic-thinning chain ending
   in Potential, without Signed (which also declares WindCap.excess). -/
open Finset
namespace WindCap.RowTransport
noncomputable section
open scoped Classical

variable {D A I J : Type} [Fintype D] [Fintype A] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

def fiber (p : D → I) (i : I) : Finset D := univ.filter (fun a => p a = i)
def block (p : D → I) (s : Finset I) : Finset D := univ.filter (fun a => p a ∈ s)

theorem partitionCount (p : D → I) (s : Finset D) (u : Finset I) :
    (∑ i ∈ u, (s.filter (fun a => p a = i)).card) =
      (s.filter (fun a => p a ∈ u)).card := by
  calc
    _ = ∑ i ∈ u, ∑ a ∈ s, (if p a = i then (1 : ℕ) else 0) := by
      apply sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ a ∈ s, (if p a ∈ u then (1 : ℕ) else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      simp [eq_comm]
    _ = _ := by rw [← Finset.sum_filter]; simp

structure RowFlow (p : D → I) (q : A → J) (E : I → J → Prop)
    (F : I → J → ℕ) : Prop where
  support : ∀ i j, F i j ≠ 0 → E i j
  bill : ∀ i, ∑ j, F i j = (fiber p i).card
  bank : ∀ j, ∑ i, F i j ≤ (fiber q j).card

def RowCuts (p : D → I) (q : A → J) (E : I → J → Prop) : Prop :=
  ∀ u : Finset I, ∀ v : Finset J, (∀ i ∈ u, ∀ j, E i j → j ∈ v) →
    (block p u).card ≤ (block q v).card

theorem flowCuts {p : D → I} {q : A → J} {E : I → J → Prop} {F : I → J → ℕ}
    (h : RowFlow p q E F) : RowCuts p q E := by
  intro u v closed
  calc
    (block p u).card = ∑ i ∈ u, (fiber p i).card := (partitionCount p univ u).symm
    _ = ∑ i ∈ u, ∑ j ∈ v, F i j := by
      apply sum_congr rfl
      intro i hi
      rw [← h.bill i]
      symm
      apply sum_subset (subset_univ v)
      intro j _ hj
      by_contra nz
      exact hj (closed i hi j (h.support i j nz))
    _ = ∑ j ∈ v, ∑ i ∈ u, F i j := sum_comm
    _ ≤ ∑ j ∈ v, (fiber q j).card := by
      apply sum_le_sum
      intro j _
      exact (Finset.sum_le_sum_of_subset (subset_univ u)).trans (h.bank j)
    _ = (block q v).card := partitionCount q univ v

theorem cutsMatch {p : D → I} {q : A → J} {E : I → J → Prop}
    (h : RowCuts p q E) :
    ∃ f : D → A, Function.Injective f ∧ ∀ a, E (p a) (q (f a)) := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun a : D => fun b : A => E (p a) (q b))).mp
  intro s
  let u := s.image p
  let v : Finset J := univ.filter (fun j => ∃ i ∈ u, E i j)
  have left : s ⊆ block p u := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ ha⟩
  have mid := h u v (fun i hi j e => mem_filter.mpr ⟨mem_univ _,i,hi,e⟩)
  refine (card_le_card left).trans (mid.trans (card_le_card ?_))
  intro b hb
  have hv : q b ∈ v := (mem_filter.mp hb).2
  obtain ⟨i,hi,e⟩ := (mem_filter.mp hv).2
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,a,ha,e⟩

theorem matchFlow (p : D → I) (q : A → J) (E : I → J → Prop)
    (f : D → A) (inj : Function.Injective f) (ok : ∀ a, E (p a) (q (f a))) :
    ∃ F, RowFlow p q E F := by
  let g := fun a => q (f a)
  let F := fun i j => ((fiber p i).filter (fun a => g a = j)).card
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i j nz
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero nz :
      0 < ((fiber p i).filter (fun a => g a = j)).card)
    obtain ⟨hi,hj⟩ := mem_filter.mp ha
    rw [← (mem_filter.mp hi).2, ← hj]
    exact ok a
  · intro i
    simpa [F] using partitionCount g (fiber p i) univ
  · intro j
    calc
      (∑ i, F i j) = ∑ i, ((fiber g j).filter (fun a => p a = i)).card := by
        apply sum_congr rfl
        intro i _
        simp only [F,fiber,filter_filter,and_comm]
      _ = (fiber g j).card := by simpa using partitionCount p (fiber g j) univ
      _ ≤ (fiber q j).card := by
        refine card_le_card_of_injOn f ?_ inj.injOn
        intro a ha
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩

theorem compressed_iff (p : D → I) (q : A → J) (E : I → J → Prop) :
    (∃ F, RowFlow p q E F) ↔
    ∃ f : D → A, Function.Injective f ∧ ∀ a, E (p a) (q (f a)) := by
  constructor
  · rintro ⟨F,h⟩
    exact cutsMatch (flowCuts h)
  · rintro ⟨f,hf,e⟩
    exact matchFlow p q E f hf e

-- A closed pair of row sets gives a lower bound even without column bounds.
theorem rowExcess (p : D → I) (q : A → J) (E : I → J → Prop)
    (u : Finset I) (v : Finset J) (closed : ∀ i ∈ u, ∀ b : A, E i (q b) → q b ∈ v)
    (w : D → A → ℚ) (pos : ∀ a b, 0 ≤ w a b)
    (ok : ∀ a b, w a b ≠ 0 → E (p a) (q b)) (pay : ∀ a, 1 ≤ ∑ b, w a b) :
    ((block p u).card : ℚ) - (block q v).card ≤ excess w := by
  classical
  have sub : (univ.filter (fun b : A => ∃ a ∈ block p u, E (p a) (q b))) ⊆
      block q v := by
    intro b hb
    obtain ⟨a,ha,e⟩ := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_univ _,closed _ (mem_filter.mp ha).2 b e⟩
  have h := cutExcess (fun a b => E (p a) (q b)) w pos ok pay (block p u)
  have c := (Nat.cast_le (α := ℚ)).mpr (card_le_card sub)
  linarith

end
end WindCap.RowTransport

#print axioms WindCap.RowTransport.compressed_iff
#print axioms WindCap.RowTransport.rowExcess
