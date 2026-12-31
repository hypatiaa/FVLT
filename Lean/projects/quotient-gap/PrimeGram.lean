import PrimeCube
open Finset CutTwin
namespace PrimeGram

theorem block (n a b l u v w : ℕ) (ha : l*n < 100*a ∧ 100*a ≤ u*n)
    (hb : v*n < 100*b ∧ 100*b ≤ w*n) (h : u*w ≤ 15000 ∨ 20000 < l*v ∨
    (15000 ≤ l*v ∧ u*w ≤ 20000)) :
    K n a b = if 15000 ≤ l*v ∧ u*w ≤ 20000 then 2 else 1 := by
  have hi : 10000*(a*b) ≤ u*w*(n*n) := by
    nlinarith [Nat.mul_le_mul ha.2 hb.2]
  have lo : l*v*(n*n) < 10000*(a*b) := by
    nlinarith [Nat.mul_lt_mul_of_lt_of_lt ha.1 hb.1]
  unfold K
  split_ifs with f g g
  · rfl
  · rcases h with h|h|h
    · nlinarith [Nat.mul_le_mul_right (n*n) h]
    · nlinarith [Nat.mul_le_mul_right (n*n) h.le]
    · exact (g h).elim
  · exact (f ⟨by nlinarith [Nat.mul_le_mul_right (n*n) g.1],
      by nlinarith [Nat.mul_le_mul_right (n*n) g.2]⟩).elim
  · rfl

theorem layout (n a b p a' b' p' : ℕ)
    (ha : 105*n < 100*a ∧ 100*a ≤ 106*n) (hb : 145*n < 100*b ∧ 100*b ≤ 152*n)
    (hp : 138*n < 100*p ∧ 100*p ≤ 141*n)
    (ha' : 105*n < 100*a' ∧ 100*a' ≤ 106*n) (hb' : 145*n < 100*b' ∧ 100*b' ≤ 152*n)
    (hp' : 138*n < 100*p' ∧ 100*p' ≤ 141*n) :
    K n a a' = 1 ∧ K n b b' = 1 ∧ K n p p' = 2 ∧
    K n a b = 2 ∧ K n a p = 1 ∧ K n b p = 1 := by
  exact ⟨block n a a' _ _ _ _ ha ha' (by decide), block n b b' _ _ _ _ hb hb' (by decide),
    block n p p' _ _ _ _ hp hp' (by decide), block n a b _ _ _ _ ha hb (by decide),
    block n a p _ _ _ _ ha hp (by decide), block n b p _ _ _ _ hb hp (by decide)⟩

def pair (n : ℕ) (s : ℕ → ℤ) (A B : Finset ℕ) := ∑ i ∈ A, s i * row n s B i

theorem join (n : ℕ) (s : ℕ → ℤ) (A B : Finset ℕ) (h : Disjoint A B) :
    W n s (A ∪ B) = W n s A + W n s B + 2*pair n s A B := by
  unfold W pair
  rw [sum_union h]
  simp only [addRow n _ s A B h,mul_add,sum_add_distrib]
  rw [swap n s B A]
  ring

theorem constantBlock (n : ℕ) (s : ℕ → ℤ) (A B : Finset ℕ) (u v k : ℤ)
    (ha : ∀ a ∈ A, s a = u) (hb : ∀ b ∈ B, s b = v)
    (hk : ∀ a ∈ A, ∀ b ∈ B, K n a b = k) :
    pair n s A B = A.card * (B.card : ℤ) * u * v * k := by
  unfold pair row
  calc
    _ = ∑ _a ∈ A, u * (∑ _b ∈ B, v*k) := by
      apply sum_congr rfl
      intro i hi
      rw [ha i hi]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [hb j hj,symmetry n j i,hk i hi j hj]
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

theorem balance (n : ℕ) (s : ℕ → ℤ) (P A B : Finset ℕ)
    (hd : Disjoint A B) (ca : A.card = P.card) (cb : B.card = P.card)
    (hp : ∀ a ∈ P, s a = -1) (ha : ∀ a ∈ A, s a = -1) (hb : ∀ a ∈ B, s a = 1)
    (pp : ∀ a ∈ P, ∀ b ∈ P, K n a b = 2)
    (aa : ∀ a ∈ A, ∀ b ∈ A, K n a b = 1)
    (bb : ∀ a ∈ B, ∀ b ∈ B, K n a b = 1)
    (ab : ∀ a ∈ A, ∀ b ∈ B, K n a b = 2)
    (pa : ∀ a ∈ P, ∀ b ∈ A, K n a b = 1)
    (pb : ∀ a ∈ P, ∀ b ∈ B, K n a b = 1) :
    W n s P = 2*(P.card : ℤ)^2 ∧ W n s (A ∪ B) = -2*(P.card : ℤ)^2 ∧
    pair n s P (A ∪ B) = 0 := by
  have e : pair n s P (A ∪ B) = pair n s P A + pair n s P B := by
    simp only [pair,addRow n _ s A B hd,mul_add,sum_add_distrib]
  rw [join n s A B hd,e]
  have self (T : Finset ℕ) : W n s T = pair n s T T := rfl
  rw [self P,self A,self B,constantBlock n s P P _ _ _ hp hp pp,
      constantBlock n s A A _ _ _ ha ha aa,constantBlock n s B B _ _ _ hb hb bb,
      constantBlock n s A B _ _ _ ha hb ab,constantBlock n s P A _ _ _ hp ha pa,
      constantBlock n s P B _ _ _ hp hb pb,ca,cb]
  constructor
  · ring
  constructor <;> ring

theorem invisible {F : Type} [CommRing F] (A B : Finset ℕ) (q : ℕ) (z : F)
    (hz : z^q = 1) (hc : A.card = B.card)
    (ha : ∀ a ∈ A, a%q = 1%q) (hb : ∀ b ∈ B, b%q = 1%q) :
    (∑ b ∈ B, z^b) - (∑ a ∈ A, z^a) = 0 := by
  have t (T : Finset ℕ) (h : ∀ a ∈ T, a%q = 1%q) :
      (∑ a ∈ T, z^a) = T.card • z^1 := by
    rw [← sum_const]
    exact sum_congr rfl (fun i hi => ZoneAlias.period z i 1 q hz (h i hi))
  rw [t A ha,t B hb,hc,sub_self]

theorem gram (n : ℕ) (s : ℕ → ℤ) (P N R : Finset ℕ)
    (h : Disjoint P N) (k : Disjoint (P ∪ N) R)
    (hz : pair n s P N = 0) (ho : W n s P = -W n s N) :
    W n s (P ∪ N ∪ R) = W n s R + 2*(pair n s P R + pair n s N R) := by
  rw [join n s _ _ k,join n s _ _ h,hz,ho]
  unfold pair
  rw [sum_union h]
  ring

def det (d x z : ℤ) := d*z-x*x

theorem squares (d x y r : ℤ) :
    det d x (r+2*y-d) + (x+d)^2 = d*(r+2*(x+y)) ∧
    det (-d) y (r+2*x+d) + (y-d)^2 = -d*(r+2*(x+y)) := by
  unfold det
  constructor <;> ring

theorem transfer (d x y r B : ℤ) (hd : 0 < d)
    (hp : -B*d ≤ det d x (r+2*y-d)) (hn : -B*d ≤ det (-d) y (r+2*x+d)) :
    |r+2*(x+y)| ≤ B := by
  obtain ⟨a,b⟩ := squares d x y r
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hd
    nlinarith [sq_nonneg (x+d)]
  · apply le_of_mul_le_mul_left _ hd
    nlinarith [sq_nonneg (y-d)]

theorem cost (d x y r B : ℤ)
    (hp : -B*d ≤ det d x (r+2*y-d)) (hn : -B*d ≤ det (-d) y (r+2*x+d)) :
    (x+d)^2+(y-d)^2 ≤ 2*B*d := by
  obtain ⟨a,b⟩ := squares d x y r
  linarith

end PrimeGram

#print axioms PrimeGram.block
#print axioms PrimeGram.layout
#print axioms PrimeGram.join
#print axioms PrimeGram.constantBlock
#print axioms PrimeGram.balance
#print axioms PrimeGram.invisible
#print axioms PrimeGram.gram
#print axioms PrimeGram.squares
#print axioms PrimeGram.transfer
#print axioms PrimeGram.cost
