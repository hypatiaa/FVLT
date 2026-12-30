import RatioCycle

namespace FirstContact

theorem span (h d l : ℤ) (hd : h < d) (hl : l ≤ 2*h) : l ≤ 2*d := by omega

theorem separate (x y d e : ℤ) (hx : d ≤ y-x) (hy : e ≤ y-x) :
    2*x+d ≤ 2*y-e := by omega

theorem pack (a b l x d : ℤ) (he : b-a = l) (hx : a-l ≤ x ∧ x ≤ b+l)
    (hd : d ≤ l) : 2*a-3*l ≤ 2*x-d ∧ 2*x+d ≤ 2*b+3*l ∧
    (2*b+3*l)-(2*a-3*l) = 8*l := by omega

theorem width {α : Type} (I : Finset α) (l d : α → ℤ) (n : ℤ)
    (hs : ∀ i ∈ I, l i ≤ 2*d i) (hp : ∑ i ∈ I, d i ≤ 2*n) :
    ∑ i ∈ I, l i ≤ 4*n := by
  have h := Finset.sum_le_sum hs
  rw [← Finset.mul_sum] at h
  omega

theorem energy {α : Type} (I : Finset α) (l : α → ℤ) (c : α → α → ℤ)
    (n : ℤ) (hs : ∀ i j, c i j = c j i)
    (hp : ∀ i ∈ I, (∑ j ∈ I, if l j ≤ l i then c i j else 0) ≤ 8*l i)
    (hn : ∀ i j, 0 ≤ c i j) (hw : ∑ i ∈ I, l i ≤ 4*n) :
    (∑ i ∈ I, ∑ j ∈ I, c i j) ≤ 64*n := by
  let f := fun i j => if l j ≤ l i then c i j else 0
  have h : ∀ i j, c i j ≤ f i j + f j i := by
    intro i j
    unfold f
    rw [hs j i]
    split_ifs <;> have := hn i j <;> omega
  have h1 : (∑ i ∈ I, ∑ j ∈ I, f i j) ≤ 32*n := by
    have b := Finset.sum_le_sum hp
    rw [← Finset.mul_sum] at b
    exact b.trans (by omega)
  have h2 : (∑ i ∈ I, ∑ j ∈ I, f j i) ≤ 32*n := by
    rw [Finset.sum_comm]
    exact h1
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (f i j + f j i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ ≤ _ := by simp only [Finset.sum_add_distrib]; omega

theorem twice (x y a b t : ℝ) (hs : 2 ≤ b-a)
    (h : b-a ≤ 2*(x-y)) (hx : x < t+1) (hy : t ≤ y) : False := by linarith

theorem square (x y : ℤ) : (x-y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith [sq_nonneg (x+y)]

theorem readings (lo hi e S n : ℤ) (hl : lo ≤ 2*S) (hu : hi ≤ 2*S)
    (he : e ≤ 2*(lo+hi)) (hp : S ≤ 64*n) : e ≤ 512*n := by omega

theorem cost (W G T n : ℤ) (ht : T ≤ 16*n) (hc : |W-G| ≤ 2*T) :
    |W-G| ≤ 32*n ∧ |G| ≤ |W|+32*n ∧ |W| ≤ |G|+32*n := by
  have h := WindowGate.residual W G T hc
  omega

theorem odd (p s : ℤ) (hs : 0 ≤ s) (h : 2*p+s = 3) :
    1 ≤ s := by omega

theorem tail (m H n : ℤ) (hm : 0 ≤ m) (_hw : 0 ≤ H)
    (h : m*H^2 ≤ 4608*n) (hn : n ≤ H^4) : 2*m^2 ≤ 2*4608^2*n ∨ H = 0 := by
  by_cases he : H = 0
  · exact Or.inr he
  left
  have t : m ≤ 4608*H^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < H^2 by positivity)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left t hm]

theorem signFloor (M P : ℤ) (h : 0 ≤ P) : M^2 ≤ M^2 + P := by omega

end FirstContact
#print axioms FirstContact.span
#print axioms FirstContact.separate
#print axioms FirstContact.pack
#print axioms FirstContact.width
#print axioms FirstContact.energy
#print axioms FirstContact.twice
#print axioms FirstContact.square
#print axioms FirstContact.readings
#print axioms FirstContact.cost
#print axioms FirstContact.odd
#print axioms FirstContact.tail
#print axioms FirstContact.signFloor
