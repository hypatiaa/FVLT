import Mathlib

namespace Mirror21

theorem sorted_cuts (a b c d e f g h : ℕ)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hef : e < f) (hfg : f < g) (hgh : g < h)
    (same : ({a,b,c,d} : Finset ℕ) = {e,f,g,h}) :
    a = e ∧ b = f ∧ c = g ∧ d = h := by
  have A : a ∈ ({e,f,g,h} : Finset ℕ) := by rw [← same]; simp
  have B : b ∈ ({e,f,g,h} : Finset ℕ) := by rw [← same]; simp
  have C : c ∈ ({e,f,g,h} : Finset ℕ) := by rw [← same]; simp
  have D : d ∈ ({e,f,g,h} : Finset ℕ) := by rw [← same]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at A B C D
  rcases A with ha|ha|ha|ha <;> rcases B with hb|hb|hb|hb <;>
    rcases C with hc|hc|hc|hc <;> rcases D with hd|hd|hd|hd <;> omega

theorem repeated_weight (s : Finset ℕ) (w : ℤ) :
    |∑ _i ∈ s, w| = ∑ _i ∈ s, |w| := by
  simp [abs_mul]

theorem reflection (a b c d e : ℤ) :
    (a+b+c+d+e) + (a-b+c-d+e) = 2*(a+c+e) ∧
    (a+b+c+d+e) - (a-b+c-d+e) = 2*(b+d) := by
  constructor <;> ring

theorem both_orders (a b c d e : ℤ) :
    (0 ≤ a+b+c+d+e ∧ 0 ≤ a-b+c-d+e) ↔ |b+d| ≤ a+c+e := by
  rw [abs_le]
  omega

theorem packet_expansion (a b c d x y : ℤ) (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) :
    a+b+c+d + (a+b-c-d)*x + (a-b+c-d)*y + (a-b-c+d)*x*y =
      4 * (if x=1 then (if y=1 then a else b) else (if y=1 then c else d)) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num <;> ring

theorem ordered_product (s : Finset ℕ) (f g : ℕ → ℤ) :
    (∑ i ∈ s, f i)^2 - 4*(∑ i ∈ s, g i)^2 =
      ∑ i ∈ s, ∑ j ∈ s, (f i*f j - 4*g i*g j) := by
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem all_orders (s : Finset ℕ) (w sign : ℕ → ℤ) (base : ℤ)
    (unit : ∀ i ∈ s, |sign i| = 1)
    (budget : ∑ i ∈ s, |w i| ≤ base) :
    0 ≤ base + ∑ i ∈ s, w i * sign i := by
  have h : ∑ i ∈ s, -( |w i| ) ≤ ∑ i ∈ s, w i * sign i := by
    apply Finset.sum_le_sum
    intro i hi
    have t := neg_abs_le (w i * sign i)
    rw [abs_mul, unit i hi, mul_one] at t
    exact t
  rw [Finset.sum_neg_distrib] at h
  omega

theorem quartic_rigidity (s : Finset ℕ)
    (l r u v : ℕ → ℕ) (A B : ℕ → ℕ → ℤ)
    (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ordered : ∀ i ∈ s, l i < r i ∧ r i < u i ∧ u i < v i)
    (support : ∀ i ∈ s, ({l i,r i,u i,v i} : Finset ℕ) = {a,b,c,d}) :
    let F := fun i => 2*(A (l i) (r i) * A (u i) (v i) -
      4*B (l i) (r i) * B (u i) (v i))
    |∑ i ∈ s, F i| = ∑ i ∈ s, |F i| := by
  intro F
  let w := 2*(A a b * A c d - 4*B a b * B c d)
  have e : ∀ i ∈ s, F i = w := by
    intro i hi
    obtain ⟨p,q,t⟩ := ordered i hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := sorted_cuts _ _ _ _ _ _ _ _ p q t hab hbc hcd (support i hi)
    dsimp [F,w]
    rw [h₁,h₂,h₃,h₄]
  rw [Finset.sum_congr rfl e]
  refine (repeated_weight s w).trans ?_
  exact Finset.sum_congr rfl fun i hi => congrArg abs (e i hi).symm

end Mirror21

#print axioms Mirror21.sorted_cuts
#print axioms Mirror21.repeated_weight
#print axioms Mirror21.reflection
#print axioms Mirror21.both_orders
#print axioms Mirror21.packet_expansion
#print axioms Mirror21.ordered_product
#print axioms Mirror21.all_orders
#print axioms Mirror21.quartic_rigidity
