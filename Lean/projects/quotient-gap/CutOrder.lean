import CutCore
open Finset CutTwin CutCore
namespace CutOrder
variable {n x y a : ℕ} {V U : Finset ℕ}

theorem outer (h : Twin n V x y) (hx : x ∈ V) (hy : y ∈ V) (hle : x ≤ y) :
    2*x*x ≤ 3*n*n ∧ 4*n*n < 2*y*y ∧ K n x y = 2 := by
  have p := h x hx
  have q := h y hy
  rw [symmetry n y x] at p
  have f := Nat.mul_le_mul_left (2*x) hle
  have g := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 2 hle)
  unfold K at *
  split_ifs at * <;> omega

theorem prune (r : Reach n V U) (ha : a ∈ U) :
    Reach n (V.erase a) (U.erase a) := by
  induction r with
  | start => exact Reach.start
  | @drop T i j p hi hj ne ht ih =>
    obtain ⟨aj,h'⟩ := mem_erase.mp ha
    obtain ⟨ai,at'⟩ := mem_erase.mp h'
    have t : Twin n (T.erase a) i j := fun b h => ht b (mem_of_mem_erase h)
    have z : ((T.erase i).erase j).erase a = ((T.erase a).erase i).erase j := by
      ext b
      simp only [mem_erase]
      tauto
    rw [z]
    exact Reach.drop (ih at') (mem_erase.mpr ⟨ai.symm,hi⟩) (mem_erase.mpr ⟨aj.symm,hj⟩) ne t

inductive Mixed (n : ℕ) (V : Finset ℕ) : Finset ℕ → ℕ → Prop
  | start : Mixed n V V 0
  | paid {T : Finset ℕ} {p b : ℕ} (prev : Mixed n V T p) (hb : b ∈ T) :
      Mixed n V (T.erase b) (p+1)
  | free {T : Finset ℕ} {p i j : ℕ} (prev : Mixed n V T p) (hi : i ∈ T) (hj : j ∈ T)
      (ne : i ≠ j) (ht : Twin n T i j) : Mixed n V ((T.erase i).erase j) p

theorem reorder {p : ℕ} (h : Mixed n V U p) :
    ∃ T ⊆ V, V.card = T.card+p ∧ Reach n T U := by
  induction h with
  | start => exact ⟨V,Subset.rfl,by simp,Reach.start⟩
  | @paid S k b _ hb ih =>
    obtain ⟨T,hs,hc,r⟩ := ih
    have e := card_erase_add_one (smaller r hb)
    exact ⟨T.erase b,(erase_subset _ _).trans hs,by omega,prune r hb⟩
  | free _ hi hj ne ht ih =>
    obtain ⟨T,hs,hc,r⟩ := ih
    exact ⟨T,hs,hc,Reach.drop r hi hj ne ht⟩

def low (n : ℕ) (V : Finset ℕ) := V.filter fun b => 2*b*b ≤ 3*n*n

theorem side (h : Twin n V x y) (hx : x ∈ V) (hy : y ∈ V) :
    (x ∈ low n V ∧ y ∉ low n V) ∨ (y ∈ low n V ∧ x ∉ low n V) := by
  simp only [low,mem_filter,hx,hy,true_and]
  have e : 3*n*n ≤ 4*n*n := by gcongr; decide
  rcases le_total x y with t|t
  · have := outer h hx hy t
    omega
  · have s : Twin n V y x := fun b hb => by rw [add_comm]; exact h b hb
    have := outer s hy hx t
    omega

theorem count (r : Reach n V U) :
    V.card + 2*(U ∩ low n V).card = U.card + 2*(low n V).card := by
  induction r with
  | start => rw [inter_eq_right.mpr (show low n V ⊆ V from filter_subset _ _)]
  | @drop T i j q hi hj ne ht ih =>
    have m := side ht hi hj
    simp only [low,mem_filter,hi,hj,true_and] at m
    have f := accounting T (low n V) hi hj ne (by
      simp only [low,mem_filter,smaller q hi,smaller q hj,true_and]
      exact m)
    omega

theorem price {p : ℕ} (h : Mixed n V U p) :
    V.card ≤ p + U.card + 2*(low n V).card := by
  obtain ⟨T,hs,hc,r⟩ := reorder h
  have e := count r
  have t : (low n T).card ≤ (low n V).card :=
    card_le_card (filter_subset_filter _ hs)
  omega

def zone (n b : ℕ) (lo mid hi : ℤ) :=
  if 2*b*b ≤ 3*n*n then lo else if 4*n*n < 2*b*b then hi else mid

theorem zones (h : Twin n V x y) (hx : x ∈ V) (hy : y ∈ V) (lo mid hi : ℤ) :
    zone n x lo mid hi + zone n y lo mid hi = lo + hi := by
  have e : 3*n*n ≤ 4*n*n := by gcongr; decide
  rcases le_total x y with t|t
  · have := outer h hx hy t
    unfold zone
    split_ifs <;> omega
  · have s : Twin n V y x := fun b hb => by rw [add_comm]; exact h b hb
    have := outer s hy hx t
    unfold zone
    split_ifs <;> omega

theorem balance {c d : ℕ} (h : Twin n V x y) (k : Twin n V c d)
    (hx : x ∈ V) (hy : y ∈ V) (hc : c ∈ V) (hd : d ∈ V) (lo mid hi : ℤ) :
    zone n x lo mid hi + zone n y lo mid hi - (zone n c lo mid hi + zone n d lo mid hi) = 0 := by
  rw [zones h hx hy,zones k hc hd,sub_self]

end CutOrder
#print axioms CutOrder.outer
#print axioms CutOrder.prune
#print axioms CutOrder.reorder
#print axioms CutOrder.side
#print axioms CutOrder.count
#print axioms CutOrder.price
#print axioms CutOrder.zones
#print axioms CutOrder.balance
