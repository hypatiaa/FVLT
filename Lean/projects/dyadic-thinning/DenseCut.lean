import PolygonHall
open Finset
namespace WindCap.Dense
variable {D J : Type} [DecidableEq J]

-- D indexes demand units, J indexes physical slots, with repeated row labels allowed.
theorem reserveCut (s : Finset D) (bill : D → ℕ) (donor : J → ℕ)
    (packets : J → ℕ) (r : ℕ) (available : Finset J)
    (cover : ∀ j, donor j % 6 = r → 3 ≤ packets j → j ∈ available)
    (classS : ∀ i ∈ s, bill i % 6 = r)
    (f : D → J) (inj : Function.Injective f)
    (congr : ∀ i, bill i % 6 = donor (f i) % 6) :
    s.card ≤ available.card + ((s.image f).filter (fun j => packets j < 3)).card := by
  have hs : s.image f ⊆ available ∪ ((s.image f).filter (fun j => packets j < 3)) := by
    intro j hj
    by_cases h : packets j < 3
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,h⟩)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_union_left _ (cover _ ((congr i).symm.trans (classS i hi)) (by omega))
  have b := (card_le_card hs).trans (card_union_le _ _)
  rwa [card_image_of_injective _ inj] at b

theorem at300482 (s : Finset D) (bill : D → ℕ) (donor : J → ℕ)
    (packets : J → ℕ) (available : Finset J)
    (cover : ∀ j, donor j % 6 = 1 → 3 ≤ packets j → j ∈ available)
    (classS : ∀ i ∈ s, bill i % 6 = 1)
    (dem : s.card = 9987620) (cap : available.card = 9984889)
    (f : D → J) (inj : Function.Injective f)
    (congr : ∀ i, bill i % 6 = donor (f i) % 6) :
    2731 ≤ ((s.image f).filter (fun j => packets j < 3)).card := by
  have h := reserveCut s bill donor packets 1 available cover classS f inj congr
  omega

theorem noDense (s : Finset D) (bill : D → ℕ) (donor : J → ℕ)
    (packets : J → ℕ) (available : Finset J)
    (cover : ∀ j, donor j % 6 = 1 → 3 ≤ packets j → j ∈ available)
    (classS : ∀ i ∈ s, bill i % 6 = 1)
    (dem : s.card = 9987620) (cap : available.card = 9984889)
    (e : D → Finset J) (congr : ∀ i, ∀ j ∈ e i, bill i % 6 = donor j % 6) :
    ¬ SingleBill.CanAssign (fun i => (e i).filter (fun j => 3 ≤ packets j)) 1 := by
  rintro ⟨g,hg,h⟩
  let f : D → J := fun i => (g i).1
  have hi : Function.Injective f := fun i j eq => hg (Prod.ext eq (Subsingleton.elim _ _))
  have hc : ∀ i, bill i % 6 = donor (f i) % 6 :=
    fun i => congr i _ (mem_filter.mp (h i)).1
  have lb := at300482 s bill donor packets available cover classS dem cap f hi hc
  have empty : (s.image f).filter (fun j => packets j < 3) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hm,lt⟩ := mem_filter.mp hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact (not_lt.mpr (mem_filter.mp (h i)).2) lt
  rw [empty,card_empty] at lb
  omega

theorem pooledFailure (x : ℕ) (demand supply : ℕ)
    (dem : Polygon.pooled x = demand) (cap : Q x 4 = supply)
    (short : supply < demand) :
    ¬ Polygon.pooled x ≤ Q x 4 := by
  rw [dem,cap]
  exact not_le.mpr (by exact_mod_cast short)

theorem shortfalls :
    9987620 - 9984889 = (2731 : ℕ) ∧
    10008306 - 9977772 = (30534 : ℕ) ∧
    19993195 - 19965392 = (27803 : ℕ) ∧
    26412852 - 24877366 = (1535486 : ℕ) ∧
    39181608 - 37545325 = (1636283 : ℕ) ∧
    97915076 - 73571000 = (24344076 : ℕ) := by decide
-- Slots on a row with fewer than three packets have local numbers 0..3.
-- The assignment supplies an injective address (row, local number).
theorem donorMinimum {T : Type} [Fintype T] (addr : T → ℕ × Fin 4)
    (inj : Function.Injective addr) (cost : 2731 ≤ Fintype.card T) :
    683 ≤ (univ.image (fun t => (addr t).1)).card := by
  have sub : univ.image addr ⊆
      (univ.image (fun t => (addr t).1)) ×ˢ (univ : Finset (Fin 4)) := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image.mpr ⟨t,mem_univ _,rfl⟩,mem_univ _⟩
  have c := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,card_product,card_univ,Fintype.card_fin] at c
  omega
end WindCap.Dense
open WindCap.Dense
#print axioms reserveCut
#print axioms at300482
#print axioms noDense
#print axioms pooledFailure
#print axioms shortfalls
#print axioms donorMinimum
