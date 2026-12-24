import SignedRecovery
open Finset
namespace WindCap.Polygon
open Recovery
noncomputable section
theorem closedFamily (x : ℕ) (F : Finset (Finset ℕ))
    (dis : Set.PairwiseDisjoint (↑F : Set (Finset ℕ)) id)
    (closed : ∀ T ∈ F, part x T = 0)
    (sub : F.biUnion id ⊆ Icc 1 (ht x)) :
    part x (Icc 1 (ht x) \ F.biUnion id) = part x (Icc 1 (ht x)) := by
  have z : part x (F.biUnion id) = 0 := by
    unfold part
    rw [sum_biUnion dis]
    exact sum_eq_zero closed
  have a := corrected x _ sub
  rwa [z,add_zero] at a

variable {D J : Type} [Finite D] [DecidableEq J]
def keptEdges (e : D → Finset J) (P : Finset J) (i : D) := e i \ P
theorem exactSlack (e : D → Finset J) (P : Finset J) :
    SingleBill.CanAssign (keptEdges e P) 1 ↔
    ∀ s : Finset D, s.card + ((s.biUnion e) ∩ P).card ≤ (s.biUnion e).card := by
  have edges (s : Finset D) : s.biUnion (keptEdges e P) = s.biUnion e \ P := by
    ext j
    simp only [keptEdges,mem_biUnion,mem_sdiff]
    grind
  rw [SingleBill.capacity]
  apply forall_congr'
  intro s
  rw [edges,mul_one]
  have a := card_sdiff_add_card_inter (s.biUnion e) P
  omega

-- A single reservation of distinct slots with no overlap with removed slots.
omit [Finite D] in
theorem spare (e : D → Finset J) (P : Finset J)
    (f : D → J) (inj : Function.Injective f) (usable : ∀ i, f i ∈ e i)
    (clear : ∀ i, f i ∉ P) :
    SingleBill.CanAssign (keptEdges e P) 1 := by
  refine ⟨fun i => (f i,0),?_,fun i => mem_sdiff.mpr ⟨usable i,clear i⟩⟩
  exact fun _ _ h => inj (congrArg Prod.fst h)

-- If each removed slot reachable by i has an unused replacement reachable by i,
-- a simultaneous reassignment exists without checking every subset of bills.
omit [Finite D] in
theorem replaceUsed (e : D → Finset J) (P : Finset J)
    (f : D → J) (inj : Function.Injective f) (usable : ∀ i, f i ∈ e i)
    (g : D → J)
    (fresh : ∀ i, f i ∈ P → g i ∈ e i ∧ g i ∉ P ∧ ∀ k, g i ≠ f k)
    (distinct : ∀ i k, f i ∈ P → f k ∈ P → g i = g k → i = k) :
    SingleBill.CanAssign (keptEdges e P) 1 := by
  apply spare e P (fun i => if f i ∈ P then g i else f i)
  · intro i k
    dsimp only
    split_ifs with hi hk hk
    · exact distinct i k hi hk
    · exact fun eq => False.elim ((fresh i hi).2.2 k eq)
    · exact fun eq => False.elim ((fresh k hk).2.2 i eq.symm)
    · exact fun eq => inj eq
  · intro i
    split
    · exact (fresh i ‹_›).1
    · exact usable i
  · intro i
    split
    · exact (fresh i ‹_›).2.1
    · assumption

-- Robustness against *any* deletion restricted to donors of packet count at most two.
omit [Finite D] in
theorem thickCore (e : D → Finset J) (packets : J → ℕ)
    (h : SingleBill.CanAssign (fun d => (e d).filter (fun j => 2 < packets j)) 1)
    (P : Finset J) (thin : ∀ j ∈ P, packets j ≤ 2) :
    SingleBill.CanAssign (keptEdges e P) 1 := by
  obtain ⟨f,inj,valid⟩ := h
  refine ⟨f,inj,fun d => ?_⟩
  obtain ⟨mem,big⟩ := mem_filter.mp (valid d)
  exact mem_sdiff.mpr ⟨mem,fun bad => (not_lt.mpr (thin _ bad)) big⟩

theorem combined (x : ℕ) (F : Finset (Finset ℕ))
    (dis : Set.PairwiseDisjoint (↑F : Set (Finset ℕ)) id)
    (closed : ∀ T ∈ F, part x T = 0)
    (sub : F.biUnion id ⊆ Icc 1 (ht x))
    (thin : ∀ d ∈ F.biUnion id, (layer x d 4).card ≤ 2)
    (e : D → Finset J) (row : J → ℕ)
    (h : SingleBill.CanAssign (fun d => (e d).filter (fun j => 2 < (layer x (row j) 4).card)) 1) :
    part x (Icc 1 (ht x) \ F.biUnion id) = part x (Icc 1 (ht x)) ∧
    ∀ P : Finset J, (∀ j ∈ P, row j ∈ F.biUnion id) →
      SingleBill.CanAssign (keptEdges e P) 1 := by
  exact ⟨closedFamily x F dis closed sub, fun P hp =>
    thickCore e (fun j => (layer x (row j) 4).card) h P
      (fun j hj => thin _ (hp j hj))⟩

def pooled (x : ℕ) : ℝ :=
  ∑ j ∈ Ico 5 (depth x), (4:ℝ)^(j-4) * Q x j

-- Convert a restricted assignment into the full weighted inequality, without
-- using any budget from rows containing one or two packets.
omit [Finite D] in
theorem pooledBound [Fintype D] [Fintype J] (x : ℕ) (e : D → Finset J)
    (row : J → ℕ) (demand : (Fintype.card D : ℝ) = pooled x)
    (slots : (Fintype.card J : ℝ) = Q x 4)
    (a : SingleBill.CanAssign
      (fun d => (e d).filter (fun j => 2 < (layer x (row j) 4).card)) 1) :
    pooled x + ((univ.filter (fun j : J => (layer x (row j) 4).card ≤ 2)).card : ℝ)
      ≤ Q x 4 := by
  obtain ⟨f,inj,ok⟩ := a
  let R := univ.filter (fun j : J => 2 < (layer x (row j) 4).card)
  let g : D → J := fun d => (f d).1
  have gi : Function.Injective g := by
    intro i j h
    exact inj (Prod.ext h (Subsingleton.elim _ _))
  have le : Fintype.card D ≤ R.card := by
    have sub : univ.image g ⊆ R := by
      intro j hj
      obtain ⟨d,_,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (ok d)).2⟩
    simpa [card_image_of_injective _ gi] using card_le_card sub
  have c := card_filter_add_card_filter_not
    (s := (univ : Finset J)) (fun j => 2 < (layer x (row j) 4).card)
  simp only [not_lt,card_univ] at c
  rw [← demand,← slots]
  unfold R at le
  exact_mod_cast (Nat.add_le_add_right le _).trans c.le

-- Abstract triangle with independent axes, one bill and three available unit slots.
theorem failure (u v : Space) :
    -(u+v)+u+v = 0 ∧
    SingleBill.CanAssign (fun _ : Unit => (univ : Finset (Fin 3))) 1 ∧
    ¬ SingleBill.CanAssign (keptEdges (fun _ : Unit => (univ : Finset (Fin 3))) univ) 1 := by
  refine ⟨by abel, ⟨fun _ => (0,0),fun _ _ _ => Subsingleton.elim _ _,by simp⟩,?_⟩
  rintro ⟨f,_,hf⟩
  simpa [keptEdges] using hf ()
end
end WindCap.Polygon
open WindCap.Polygon
#print axioms closedFamily
#print axioms exactSlack
#print axioms spare
#print axioms WindCap.Polygon.failure
#print axioms replaceUsed
#print axioms thickCore
#print axioms combined
#print axioms pooledBound
