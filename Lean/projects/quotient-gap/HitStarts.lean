import Mathlib
namespace HitStarts
open Finset

theorem separated (a b h i j : ℕ) (s : a+h ≤ b) (hi : i<h) :
    a+i < b+j := by omega

theorem fit (a b h D i : ℕ) (ha : h ≤ a) (hi : i<h) (u : b ≤ a+D) :
    a+i-h ≤ a ∧ b ≤ a+i-h+(D+h) := by omega

theorem lane (u v h : ℝ) (t : h ≤ |u+v|) :
    h ≤ 2*|u| ∨ h ≤ 2*|v| := by
  by_contra! e
  linarith [abs_add_le u v]

theorem slots (s bad : Finset ℕ) (h : ℕ)
    (ha : ∀ a ∈ s, h ≤ a)
    (sep : ∀ a ∈ s, ∀ b ∈ s, a < b → a+h ≤ b)
    (hit : ∀ a ∈ s, ∀ i < h, a+i-h ∈ bad) :
    s.card*h ≤ bad.card := by
  let f : ℕ × ℕ → ℕ := fun t => t.1+t.2-h
  have sub : (s ×ˢ range h).image f ⊆ bad := by
    intro y hy
    obtain ⟨⟨a,i⟩,hm,rfl⟩ := mem_image.mp hy
    simp only [mem_product, mem_range] at hm
    exact hit a hm.1 i hm.2
  have inj : Set.InjOn f (↑(s ×ˢ range h) : Set (ℕ × ℕ)) := by
    rintro ⟨a,i⟩ hai ⟨b,j⟩ hbj eq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hai hbj
    simp only [f] at eq
    have l := ha a hai.1
    have r := ha b hbj.1
    have x := sep a hai.1 b hbj.1
    have y := sep b hbj.1 a hai.1
    have hi := hai.2
    have hj := hbj.2
    exact Prod.ext (by simp; omega) (by simp; omega)
  have k := card_le_card sub
  rw [card_image_of_injOn inj, card_product, card_range] at k
  exact k

theorem longCost (s : Finset ℕ) (len : ℕ → ℕ) (D X : ℕ)
    (lo : ∀ i ∈ s, D ≤ len i) (total : ∑ i ∈ s, len i ≤ X) :
    s.card*D ≤ X := by
  calc
    _ = ∑ _i ∈ s, D := by simp
    _ ≤ _ := le_trans (sum_le_sum lo) total

theorem transfer (p q h D E X : ℕ) (short : p*h ≤ E) (long : q*D ≤ X) :
    (p+q)*h*D ≤ E*D + X*h := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm q h D]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ short) (Nat.mul_le_mul_right _ long)

theorem scaled (p q h D E X B : ℝ) (u : p*h ≤ E) (v : q*D ≤ X)
    (w : h*B ≤ D) (b : 0 ≤ B) (z : 0 ≤ q) (e : E*B ≤ X) :
    (p+q)*h*B ≤ 2*X := by
  nlinarith [mul_le_mul_of_nonneg_right u b, mul_le_mul_of_nonneg_left w z]

theorem goal (p q h E X C : ℝ) (u : p*h ≤ E) (v : q*h^2 ≤ X)
    (w : E*h ≤ C*X) (b : 0 ≤ h) :
    (p+q)*h^2 ≤ (C+1)*X := by
  nlinarith [mul_le_mul_of_nonneg_right u b]

theorem budget (h B : ℝ) (a : 0<h) (b : 8 ≤ B) :
    2*(h*B+h) < h*B^2 := by
  have z : 2*(B+1)<B^2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left z a]

theorem moment (good bad cap t b E : ℝ)
    (u : good ≤ b*t^4) (v : bad ≤ cap^4*E) :
    good+bad ≤ b*t^4 + cap^4*E := by linarith

theorem dyadic (s bad : Finset ℕ) (d : ℕ) (stop : ℕ → ℕ)
    (ha : ∀ a ∈ s, d ≤ a)
    (len : ∀ a ∈ s, a+d < stop a ∧ stop a ≤ a+2*d)
    (disjoint : ∀ a ∈ s, ∀ b ∈ s, a < b → stop a ≤ b)
    (detect : ∀ a ∈ s, ∀ y : ℕ, y ≤ a → stop a ≤ y+4*d → y ∈ bad) :
    s.card*d ≤ bad.card := by
  apply slots s bad d ha
  · intro a u b v lt
    have := disjoint a u b v lt
    have := (len a u).1
    omega
  · intro a u i hi
    have := ha a u
    have := (len a u).2
    apply detect a u <;> omega

theorem tails {ι : Type} (s : Finset ι) (hits D E : ι → ℝ)
    (h : ℝ) (pos : ∀ i ∈ s, 0 < D i)
    (bounds : ∀ i ∈ s, hits i * D i ≤ 2*E i) :
    (∑ i ∈ s, hits i)*h^2 ≤ ∑ i ∈ s, 2*E i*h^2/D i := by
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  rw [le_div_iff₀ (pos i hi), mul_right_comm]
  exact mul_le_mul_of_nonneg_right (bounds i hi) (sq_nonneg _)

theorem reverseGap (h : ℤ) (a : 2 ≤ h) :
    |h-1| < h ∧ |1-h| < h ∧ h ≤ |(h-1)-(1-h)| := by
  rw [abs_lt, abs_lt, abs_of_nonneg (by omega : 0 ≤ (h-1)-(1-h))]
  omega

theorem geometric (r : ℝ) (m : ℕ) (r0 : 0 ≤ r)  :
    (∑ i ∈ range m, r^i)*(1-r) ≤ 1 := by
  have e := geom_sum_mul r m
  nlinarith [pow_nonneg r0 m]
end HitStarts
#print axioms HitStarts.separated
#print axioms HitStarts.fit
#print axioms HitStarts.lane
#print axioms HitStarts.slots
#print axioms HitStarts.longCost
#print axioms HitStarts.transfer
#print axioms HitStarts.scaled
#print axioms HitStarts.goal
#print axioms HitStarts.budget
#print axioms HitStarts.moment
#print axioms HitStarts.dyadic
#print axioms HitStarts.tails
#print axioms HitStarts.reverseGap
#print axioms HitStarts.geometric
