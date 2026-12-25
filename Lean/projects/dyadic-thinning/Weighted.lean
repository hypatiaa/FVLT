import Center
open Finset
namespace WindCap.Weighted
open Center
def closes (q : ℕ) (z : ℤ) (s : Finset ℕ) (r : ℕ → ℕ) (y : ℕ → ℤ) :=
  oriented q z + ∑ i ∈ s, oriented (r i) (y i) = 0

theorem exactWeight (q : ℕ) (z : ℤ) (s : Finset ℕ) (r : ℕ → ℕ) (y : ℕ → ℤ)
    (h : ∀ i ∈ s, reflected q (r i)) :
    closes q z s r y ↔ z = ∑ i ∈ s, y i := by
  unfold closes
  have e : ∑ i ∈ s, oriented (r i) (y i) = - oriented q (∑ i ∈ s, y i) := by
    unfold oriented
    by_cases a : q%72 < 36
    · rw [ite_eq_left a, ← sum_neg_distrib]
      exact sum_congr rfl fun i hi => ite_eq_right ((fold q _ (h i hi)).2.mp a)
    · rw [ite_eq_right a, neg_neg]
      exact sum_congr rfl fun i hi => ite_eq_left (by have := (fold q _ (h i hi)).2; omega)
  rw [e]
  unfold oriented
  split <;> omega

theorem massRange (s : Finset ℕ) (y : ℕ → ℤ)
    (hy : ∀ i ∈ s, 17 ≤ y i ∧ y i ≤ 32) :
    17 * (s.card : ℤ) ≤ ∑ i ∈ s, y i ∧ ∑ i ∈ s, y i ≤ 32 * (s.card : ℤ) := by
  constructor
  · simpa [mul_comm] using sum_le_sum (s := s) (f := fun _ => (17:ℤ)) (g := y) (fun i hi => (hy i hi).1)
  · simpa [mul_comm] using sum_le_sum (s := s) (f := y) (g := fun _ => (32:ℤ)) (fun i hi => (hy i hi).2)

theorem gap33 (s : Finset ℕ) (y : ℕ → ℤ)
    (hy : ∀ i ∈ s, 17 ≤ y i ∧ y i ≤ 32) : (∑ i ∈ s, y i) ≠ 33 := by
  have := massRange s y hy
  omega

theorem never33 (q : ℕ) (z : ℤ) (s : Finset ℕ) (r : ℕ → ℕ) (y : ℕ → ℤ)
    (h : ∀ i ∈ s, reflected q (r i)) (hz : |z| = 33)
    (hy : ∀ i ∈ s, 17 ≤ |y i| ∧ |y i| ≤ 32 ∧ z*y i > 0) :
    ¬ closes q z s r y := by
  rw [exactWeight q z s r y h]
  intro a
  rcases le_total 0 z with p|p
  · rw [abs_of_nonneg p] at hz
    apply gap33 s y _ (a.symm.trans hz)
    intro i hi
    obtain ⟨u,v,w⟩ := hy i hi
    rw [hz] at w
    rw [abs_of_pos (show 0 < y i by omega)] at u v
    exact ⟨u,v⟩
  · rw [abs_of_nonpos p] at hz
    apply gap33 s (fun i => -y i) _ (by rw [sum_neg_distrib, ← a, hz])
    intro i hi
    obtain ⟨u,v,w⟩ := hy i hi
    rw [show z = -33 by omega] at w
    rw [abs_of_neg (show y i < 0 by omega)] at u v
    exact ⟨u,v⟩
#print axioms exactWeight
#print axioms massRange
#print axioms gap33
#print axioms never33
end WindCap.Weighted

namespace WindCap.Weighted
open Finset
theorem pooledFloor {ι : Type} (A T : Finset ι) (sub : T ⊆ A)
    (y : ι → ℤ) (B : ℤ) :
    (∑ j ∈ A, min (y j) 0) - B ≤ |B - ∑ j ∈ T, y j| := by
  have a : ∑ j ∈ A, min (y j) 0 ≤ ∑ j ∈ T, min (y j) 0 := by
    classical
    rw [← sum_sdiff sub (f := fun j => min (y j) 0)]
    exact add_le_of_nonpos_left (sum_nonpos fun i _ => min_le_right _ _)
  have b : ∑ j ∈ T, min (y j) 0 ≤ ∑ j ∈ T, y j := sum_le_sum fun i _ => min_le_left _ _
  exact le_trans (by linarith : (∑ j ∈ A, min (y j) 0) - B ≤ -(B - ∑ j ∈ T, y j)) (neg_le_abs _)
theorem at405071 {ι : Type} (A T : Finset ι) (sub : T ⊆ A)
    (y : ι → ℤ) (h : ∑ j ∈ A, min (y j) 0 = -19471) :
    577094 ≤ |(-596565:ℤ) - ∑ j ∈ T, y j| := by
  have a := pooledFloor A T sub y (-596565)
  rw [h] at a
  exact a
#print axioms pooledFloor
#print axioms at405071
end WindCap.Weighted
namespace WindCap.Weighted
open Finset
variable {ι : Type} [DecidableEq ι]
def covers (s : Finset ι) (v : ι → ℤ) (l u : ℤ) :=
  ∀ t : ℤ, l ≤ t → t ≤ u → ∃ a ⊆ s, ∑ i ∈ a, v i = t

theorem extend (s : Finset ι) (v : ι → ℤ) (l u : ℤ)
    (seed : covers s v l u) (wide : l+31 ≤ u)
    (i : ι) (fresh : i ∉ s) (small : |v i| ≤ 32) :
    covers (insert i s) v (l + min (v i) 0) (u + max (v i) 0) := by
  intro t lo hi
  rw [abs_le] at small
  by_cases h : l ≤ t ∧ t ≤ u
  · obtain ⟨a,ha,e⟩ := seed t h.1 h.2
    exact ⟨a,ha.trans (subset_insert _ _),e⟩
  · obtain ⟨a,ha,e⟩ := seed (t-v i) (by omega) (by omega)
    refine ⟨insert i a,insert_subset_insert i ha,?_⟩
    rw [sum_insert (fun h => fresh (ha h)), e]
    ring

theorem fill (s : Finset ι) (v : ι → ℤ) (l u : ℤ)
    (seed : covers s v l u) (wide : l+31 ≤ u)
    (rest : Finset ι) (dis : Disjoint s rest) (small : ∀ i ∈ rest, |v i| ≤ 32) :
    covers (s ∪ rest) v (l + ∑ i ∈ rest, min (v i) 0) (u + ∑ i ∈ rest, max (v i) 0) := by
  induction rest using Finset.induction_on with
  | empty => simpa using seed
  | @insert i t hi ih =>
    rw [disjoint_insert_right] at dis
    have old := ih dis.2 (fun j h => small j (mem_insert_of_mem h))
    have a : ∑ j ∈ t, min (v j) 0 ≤ 0 := sum_nonpos fun j _ => min_le_right _ _
    have b : 0 ≤ ∑ j ∈ t, max (v j) 0 := sum_nonneg fun j _ => le_max_right _ _
    have x := extend _ _ _ _ old (by omega) i (by simp [hi,dis.1]) (small i (by simp))
    rw [union_insert, sum_insert hi, sum_insert hi]
    simpa only [add_assoc,add_comm,add_left_comm] using x
#print axioms extend
#print axioms fill
end WindCap.Weighted
