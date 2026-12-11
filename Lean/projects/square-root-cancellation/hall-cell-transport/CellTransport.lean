import Policy3BandHall

/-! Weighted Hall cuts for an exact quotient by groups of interchangeable vertices. -/

namespace FVLT.CellTransport

open Finset

variable {P N I J : Type*} [Fintype P] [Fintype N] [DecidableEq P] [DecidableEq N]
  [DecidableEq I] [DecidableEq J]

def expand {α ι : Type*} [Fintype α] [DecidableEq ι] (f : α → ι) (S : Finset ι) : Finset α :=
  univ.filter fun a => f a ∈ S

def capacity {α ι : Type*} [Fintype α] [DecidableEq ι] (f : α → ι) (i : ι) : ℕ :=
  (expand f {i}).card

theorem card_expand {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (f : α → ι) (S : Finset ι) : (expand f S).card = ∑ i ∈ S, capacity f i := by
  classical
  have h : expand f S = S.biUnion (fun i => expand f {i}) := by
    ext a
    simp [expand]
  have hd : (S : Set ι).PairwiseDisjoint (fun i => expand f {i}) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro a hi hj
    simp [expand] at hi hj
    exact hij (hi.symm.trans hj)
  rw [h, card_biUnion hd]
  rfl

def quotientNeighbors (p : P → I) (n : N → J) (E : I → Finset J) (v : P) : Finset N :=
  expand n (E (p v))

omit [Fintype P] [DecidableEq P] in
theorem quotient_neighborhood (p : P → I) (n : N → J) (E : I → Finset J) (A : Finset P) :
    A.biUnion (quotientNeighbors p n E) = expand n ((A.image p).biUnion E) := by
  ext b
  simp only [quotientNeighbors, expand, mem_biUnion, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨a, ha, hb⟩
    exact ⟨p a, ⟨a, ha, rfl⟩, hb⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, hb⟩
    exact ⟨a, ha, hb⟩

def weightedCap (p : P → I) (n : N → J) (E : I → Finset J) (k : ℕ) : Prop :=
  ∀ S : Finset I, (∑ i ∈ S, capacity p i) ≤ (∑ j ∈ S.biUnion E, capacity n j) + k

omit [DecidableEq P] in
theorem cut_cap_of_weighted (p : P → I) (n : N → J) (E : I → Finset J) {k : ℕ}
    (hn : weightedCap p n E k) (A : Finset P) :
    A.card ≤ (A.biUnion (quotientNeighbors p n E)).card + k := by
  have hs : A ⊆ expand p (A.image p) := fun a ha => mem_filter.mpr
    ⟨mem_univ _, mem_image_of_mem p ha⟩
  classical
  rw [quotient_neighborhood, card_expand]
  exact (card_le_card hs).trans (by rw [card_expand]; exact hn (A.image p))

theorem weighted_cap_iff (p : P → I) (n : N → J) (E : I → Finset J) {k : ℕ}
    (hp : Function.Surjective p) : weightedCap p n E k ↔
      ∀ A : Finset P, A.card ≤ (A.biUnion (quotientNeighbors p n E)).card + k := by
  refine ⟨fun h => cut_cap_of_weighted p n E h, fun h S => ?_⟩
  have hi : (expand p S).image p = S := by
    ext i
    simp only [mem_image, expand, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hi
      obtain ⟨a, rfl⟩ := hp i
      exact ⟨a, hi, rfl⟩
  have hc := h (expand p S)
  rw [quotient_neighborhood, hi, card_expand, card_expand] at hc
  exact hc

omit [DecidableEq P] in
/-- Any weighted cap for complete group edges bounds the original graph if
every grouped edge is an original edge. -/
theorem original_cut_cap (p : P → I) (n : N → J) (E : I → Finset J)
    (edge : P → Finset N) (hsub : ∀ a, quotientNeighbors p n E a ⊆ edge a)
    {k : ℕ} (hk : weightedCap p n E k) (A : Finset P) :
    A.card ≤ (A.biUnion edge).card + k := by
  apply (cut_cap_of_weighted p n E hk A).trans
  apply Nat.add_le_add_right (card_le_card _)
  intro b hb
  obtain ⟨a, ha, hab⟩ := mem_biUnion.mp hb
  exact mem_biUnion.mpr ⟨a, ha, hsub a hab⟩

/-- Adjacent cells of width at most half the radius give complete edges. -/
theorem adjacent_cells_within {a b x y w : ℝ} (hw : 0 ≤ w) (hab : |a-b| ≤ 1)
    (hx₀ : w*a ≤ x) (hx₁ : x ≤ w*(a+1)) (hy₀ : w*b ≤ y) (hy₁ : y ≤ w*(b+1)) :
    |x-y| ≤ 2*w := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hab
  have h₀ := mul_le_mul_of_nonneg_left hlo hw
  have h₁ := mul_le_mul_of_nonneg_left hhi hw
  rw [mul_sub, mul_neg, mul_one] at h₀
  rw [mul_sub, mul_one] at h₁
  rw [mul_add, mul_one] at hx₁ hy₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The exact loss in the geometric edge guarantee is at most the sum of
the two cell diameters. -/
theorem complete_of_shrunken_radius {x y x' y' w₁ w₂ R : ℝ}
    (hx : |x'-x| ≤ w₁) (hy : |y-y'| ≤ w₂) (hxy : |x-y| ≤ R-w₁-w₂) :
    |x'-y'| ≤ R := by
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hy
  obtain ⟨hxy₀,hxy₁⟩ := abs_le.mp hxy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms card_expand
#print axioms quotient_neighborhood
#print axioms weighted_cap_iff
#print axioms original_cut_cap
#print axioms adjacent_cells_within
#print axioms complete_of_shrunken_radius

end FVLT.CellTransport
