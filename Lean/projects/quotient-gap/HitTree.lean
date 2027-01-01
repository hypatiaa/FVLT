import Mathlib
open Finset
namespace HitTree

theorem separate (a b c d m : ℕ) (sep : b ≤ c ∨ d ≤ a)
    (l : a < m) (r : m ≤ b) (s : c < m) (t : m ≤ d) : False := by
  omega

theorem oscillation (low high x y : ℤ) (h : ℕ)
    (lx : low ≤ x) (ly : low ≤ y) (ux : x ≤ high) (uy : y ≤ high)
    (hit : (h : ℤ) ≤ |x-y|) : (h : ℤ) ≤ high-low := by
  rcases le_abs.mp hit with he | he <;> omega

theorem count (s t : Finset ℕ) (a b block mark : ℕ → ℕ)
    (low high P : ℕ → ℤ) (h : ℕ)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (own : ∀ i ∈ s, block i ∈ t ∧ a i < mark (block i) ∧ mark (block i) ≤ b i)
    (bounds : ∀ i ∈ s, low (block i) ≤ P (a i) ∧ low (block i) ≤ P (b i) ∧
      P (a i) ≤ high (block i) ∧ P (b i) ≤ high (block i))
    (hit : ∀ i ∈ s, (h : ℤ) ≤ |P (a i) - P (b i)|) :
    s.card ≤ (t.filter fun k => (h : ℤ) ≤ high k - low k).card := by
  apply card_le_card_of_injOn block
  · intro i hi
    obtain ⟨l,r,u,v⟩ := bounds i hi
    exact mem_filter.mpr ⟨(own i hi).1, oscillation _ _ _ _ _ l r u v (hit i hi)⟩
  · intro i hi j hj eq
    by_contra ne
    have x := (own i hi).2
    rw [eq] at x
    exact separate _ _ _ _ _ (sep i hi j hj ne) x.1 x.2 (own j hj).2.1 (own j hj).2.2

theorem tail (B L h C n : ℝ) (hh : 0 < h)
    (budget : B*h^4 ≤ C*n*L) : B*h^2 ≤ C*n*(L/h^2) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < h^2)]
  simpa [← mul_assoc, show h^4 = h^2*h^2 by ring] using budget

theorem family (v r t : ℝ) (hv : |v| ≤ r) (hr : r ≤ 2*t) :
    v^4 ≤ 8*t^3*r := by
  have h := le_trans (abs_nonneg v) hv
  calc
    v^4 = |v|^3 * |v| := by rw [← pow_succ, show (3:ℕ)+1 = 4 by decide, show |v|^4 = v^4 by rw [show (4:ℕ)=2*2 by decide, pow_mul, sq_abs, pow_mul]]
    _ ≤ (2*t)^3*r := mul_le_mul (pow_le_pow_left₀ (abs_nonneg v) (hv.trans hr) 3)
      hv (abs_nonneg v) (pow_nonneg (h.trans hr) 3)
    _ = _ := by ring

theorem families (s : Finset ℕ) (v r : ℕ → ℝ) (t L : ℝ)
    (ht : 0 ≤ t) (htL : t^3 = L) (own : ∑ i ∈ s, r i ≤ L)
    (cap : ∀ i ∈ s, |v i| ≤ r i ∧ r i ≤ 2*t) :
    ∑ i ∈ s, (v i)^4 ≤ 8*L^2 := by
  refine (sum_le_sum (s := s) (fun i hi => family (v i) (r i) t (cap i hi).1 (cap i hi).2)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left own (by positivity : 0 ≤ 8*t^3)).trans (by rw [htL]; exact le_of_eq (by ring))

theorem mixed (M D R B C : ℝ) (split : M = D+R) (lo : 0 ≤ D)
    (hi : D ≤ 8*B) : (R ≤ C*B → M ≤ (C+8)*B) ∧ (M ≤ C*B → R ≤ C*B) := by
  constructor <;> intro h <;> nlinarith

theorem absorb (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    16*x*y^3 ≤ x^4/2 + 64*y^4 := by
  rcases le_total x (4*y) with h|h
  · have a := mul_le_mul_of_nonneg_right h (pow_nonneg hy 3)
    nlinarith [show 0 ≤ x^4 by positivity]
  · have a := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ 4*y) h 3) hx
    nlinarith [show 0 ≤ x^4 by positivity, show 0 ≤ y^4 by positivity]

theorem residual (M D T R B C : ℝ) (split : M = 4*T-3*D+R)
    (lo : 0 ≤ D) (hi : D ≤ 8*B) (cap : |4*T| ≤ M/2+64*B) :
    (R ≤ C*B → M ≤ (2*C+128)*B) ∧ (M ≤ C*B → R ≤ (3*C/2+88)*B) := by
  obtain ⟨left,right⟩ := abs_le.mp cap
  constructor <;> intro h <;> nlinarith
end HitTree
#print axioms HitTree.separate
#print axioms HitTree.oscillation
#print axioms HitTree.count
#print axioms HitTree.tail
#print axioms HitTree.family
#print axioms HitTree.families
#print axioms HitTree.mixed
#print axioms HitTree.absorb
#print axioms HitTree.residual
