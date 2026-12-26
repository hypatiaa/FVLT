import Init
namespace Hub42
variable {A B C : Type}
def Boundary (E : A → A → Prop) (q : A → B) (i j : B) : Prop :=
  i ≠ j ∧ ∃ x y, q x = i ∧ q y = j ∧ E x y

theorem project (E : A → A → Prop) (q : A → B) {x y : A} (e : E x y) :
    q x = q y ∨ Boundary E q (q x) (q y) := by
  by_cases h : q x = q y
  · exact .inl h
  · exact .inr ⟨h,x,y,rfl,rfl,e⟩

def Grid (E : A → A → Prop) (F : B → B → Prop) (x y : A × B) : Prop :=
  (E x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ F x.2 y.2)

-- Connectedness via propagation of every predicate closed under adjacency.
def Connected (E : A → A → Prop) : Prop :=
  ∀ P : A → Prop, (∀ x y, E x y → P x → P y) → ∀ x y, P x → P y

theorem noCut (E : A → A → Prop) (F : B → B → Prop)
    (e : Connected E) (f : Connected F) (u : A) (v : B)
    (a : A) (b : B) (ha : a ≠ u) (hb : b ≠ v) :
    Connected (fun x y : {z : A × B // z ≠ (u,v)} => Grid E F x.val y.val) := by
  intro P step x y px
  let Q := fun i j => ∀ h : (i,j) ≠ (u,v), P ⟨(i,j),h⟩
  have row (j) (hj : j ≠ v) : ∀ i k, Q i j → Q k j := by
    apply e (fun i => Q i j)
    intro i k hik hi hk
    have h : (i,j) ≠ (u,v) := fun he => hj (congrArg Prod.snd he)
    exact step ⟨(i,j),h⟩ ⟨(k,j),hk⟩ (.inl ⟨hik,rfl⟩) (hi h)
  have col (i) (hi : i ≠ u) : ∀ j k, Q i j → Q i k := by
    apply f (Q i)
    intro j k hjk hj hk
    have h : (i,j) ≠ (u,v) := fun he => hi (congrArg Prod.fst he)
    exact step ⟨(i,j),h⟩ ⟨(i,k),hk⟩ (.inr ⟨rfl,hjk⟩) (hj h)
  obtain ⟨⟨i,j⟩,hx⟩ := x
  obtain ⟨⟨k,l⟩,hy⟩ := y
  have hq : Q i j := fun _ => px
  have mid : Q a b := by
    by_cases H : i = u
    · have J : j ≠ v := fun h => hx (Prod.ext H h)
      exact col a ha j b (row j J i a hq)
    · exact row b hb i a (col i H j b hq)
  by_cases K : k = u
  · have L : l ≠ v := fun h => hy (Prod.ext K h)
    exact row l L a k (col a ha b l mid) hy
  · exact col k K b l (row b hb a k mid) hy
#print axioms project
#print axioms noCut
end Hub42
