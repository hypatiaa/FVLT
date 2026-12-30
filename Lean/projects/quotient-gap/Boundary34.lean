import Mathlib

namespace Boundary34

-- A candidate joins the lower cut of a to the upper cut of b.
def link (a b : ℕ) : Prop := 4*a+1 = 3*b ∨ 3*b+1 = 4*a

theorem family (t : ℕ) : link (18*t+1) (24*t+1) := by unfold link; omega

theorem uniqueB (a b c : ℕ) (hb : link a b) (hc : link a c) : b = c := by
  unfold link at *
  omega

theorem uniqueA (a b c : ℕ) (ha : link a c) (hb : link b c) : a = b := by
  unfold link at *
  omega

theorem chain (n a b c : ℕ) (ha : n < a) (hc : 4*c ≤ 7*n)
    (h : link a b) (k : link b c) : False := by
  unfold link at *
  omega

theorem order (n H : ℕ) (h : H^2 ≤ 3*n^2) : 4*H ≤ 7*n := by
  by_contra! e
  nlinarith [Nat.mul_self_lt_mul_self e]

theorem spacing (n a b : ℕ) (ha : n < a) (hb : n < b) (h : link a b) :
    |(3:ℤ)*n^2*b - 4*(n:ℤ)^2*a| < (a:ℤ)*b := by
  have hab : (n:ℤ)^2 < (a:ℤ)*b := by
    exact_mod_cast (show n^2 < a*b by nlinarith [Nat.mul_le_mul ha hb])
  unfold link at h
  rcases h with e|e
  · have eq : 4*(a:ℤ)+1 = 3*b := by omega
    rw [show (3:ℤ)*n^2*b - 4*(n:ℤ)^2*a = (n:ℤ)^2 by
      linear_combination -(n:ℤ)^2 * eq,abs_of_nonneg (sq_nonneg _)]
    exact hab
  · have eq : 3*(b:ℤ)+1 = 4*a := by omega
    rw [show (3:ℤ)*n^2*b - 4*(n:ℤ)^2*a = -(n:ℤ)^2 by
      linear_combination (n:ℤ)^2 * eq,abs_neg,abs_of_nonneg (sq_nonneg _)]
    exact hab

theorem near (x y q : ℤ) (h : |x-y| < q)
    (i j : ℤ) (hi : i*(2*q) ≤ x) (hi' : x < (i+1)*(2*q))
    (hj : j*(2*q) ≤ y) (hj' : y < (j+1)*(2*q)) :
    |i-j| ≤ 1 := by
  have hp : 0 < q := lt_of_le_of_lt (abs_nonneg _) h
  rw [abs_lt] at h
  rw [abs_le]
  constructor
  · by_contra! e
    have he : i+2 ≤ j := by omega
    nlinarith [mul_le_mul_of_nonneg_right he hp.le]
  · by_contra! e
    have he : j+2 ≤ i := by omega
    nlinarith [mul_le_mul_of_nonneg_right he hp.le]

theorem shift (P : ℤ → ℤ) (h : ∀ i, |P (i+1)-P i| ≤ 1) (i j : ℤ)
    (hd : |i-j| ≤ 1) : |P j-P i| ≤ 1 := by
  have a := h i
  have b := h j
  rw [abs_le] at *
  rcases (show i=j ∨ i+1=j ∨ j+1=i by omega) with e|e|e
  · rw [e]; omega
  · rw [e] at a; omega
  · rw [e] at b; omega

theorem decompose (u v r l x y : ℤ) :
    u*(r-x)+v*(y-l) = u*(r-l)+(v-u)*(y-l)+u*(y-x) := by ring

theorem aligned (u r l x y : ℤ) :
    u*(r-x)+u*(y-l) = u*(r-l)+u*(y-x) := by ring

theorem opposite (u r l x y : ℤ) :
    u*(r-x)+(-u)*(y-l) = u*(r+l-2*y)+u*(y-x) := by ring

theorem unit_error (u x y : ℤ) (hu : |u| = 1) (he : |y-x| ≤ 1) :
    |u*(y-x)| ≤ 1 := by rw [abs_mul,hu,one_mul]; exact he

theorem budget (I : Finset ℕ) (E : ℕ → ℤ) (he : ∀ i ∈ I, |E i| ≤ 1) :
    |∑ i ∈ I, E i| ≤ (I.card:ℤ) := by
  calc
    _ ≤ ∑ i ∈ I, |E i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ I, (1:ℤ) := Finset.sum_le_sum he
    _ = _ := by simp

theorem transfer (T A B C E n : ℤ) (h : |E| ≤ n) :
    abs (|T^2+A+B+C+E| - |T^2+A+B+C|) ≤ n := by
  generalize T^2+A+B+C = w
  rw [abs_le] at *
  simp only [abs_eq_max_neg]
  omega

theorem narrow (n H : ℕ) (h : H^2 ≤ 3*n^2) : 15*H ≤ 26*n := by
  by_contra! e
  nlinarith [Nat.mul_self_lt_mul_self e]

theorem hole (n H a b : ℕ) (hh : 15*H ≤ 26*n) (hl : 131*n ≤ 100*a)
    (hu : 100*a ≤ 132*n) (hb : n < b) (ht : b ≤ H) :
    100*b*3+4*n ≤ 400*a ∧ 300*a+4*n ≤ 400*b := by omega

theorem core (n a b : ℕ) (hn : 0 < n) (ha : 131*n ≤ 100*a)
    (hb : 131*n ≤ 100*b) (ua : 100*a ≤ 132*n) (ub : 100*b ≤ 132*n) :
    3*n^2 < 2*a*b ∧ 2*a*b ≤ 4*n^2 := by
  constructor
  · nlinarith [Nat.mul_le_mul ha hb,Nat.mul_pos hn hn]
  · nlinarith [Nat.mul_le_mul ua ub]

theorem core_square (S : Finset ℕ) (mu : ℕ → ℤ) :
    (∑ a ∈ S, ∑ b ∈ S, mu a*mu b*2) = 2*(∑ a ∈ S, mu a)^2 := by
  simp only [← Finset.sum_mul, ← Finset.mul_sum, sq]
  ring

theorem separation (n a b : ℕ) (hab : a*b ≤ 3*n^2)
    (h : 100*b*3+4*n ≤ 400*a) :
    (2*a*b)*n ≤ 150*(4*a*n^2-3*b*n^2) := by
  have ht : 3*b*n^2 ≤ 4*a*n^2 := Nat.mul_le_mul_right _ (by omega : 3*b ≤ 4*a)
  have hm := Nat.mul_le_mul_right (n^2) h
  have hn := Nat.mul_le_mul_right n hab
  nlinarith [Nat.sub_add_cancel ht]

theorem tick_gap (x y q n i j : ℕ) (h : q*n ≤ 150*(x-y))
    (hxy : y ≤ x) (hi : x < (i+1)*q) (hj : j*q ≤ y) :
    n + 150*j < 150*(i+1) := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
  nlinarith [Nat.sub_add_cancel hxy]

def paired (x y : ℕ) : Prop := link x y ∨ link y x

theorem swap_unique (n H x y z : ℕ) (hn : H^2 ≤ 3*n^2)
    (hy : n < y ∧ y ≤ H) (hz : n < z ∧ z ≤ H)
    (h : paired x y) (k : paired x z) : y = z := by
  have ht := order n H hn
  rcases h with h|h <;> rcases k with k|k
  · exact uniqueB x y z h k
  · exact False.elim (chain n z x y hz.1 (by omega) k h)
  · exact False.elim (chain n y x z hy.1 (by omega) h k)
  · exact uniqueA y z x h k

theorem involution (n H : ℕ) (V : Set ℕ) (f : ℕ → ℕ) (hn : H^2 ≤ 3*n^2)
    (band : ∀ x ∈ V, n < x ∧ x ≤ H) (stay : ∀ x ∈ V, f x ∈ V)
    (rule : ∀ x ∈ V, ∀ y ∈ V, paired x y → f x = y)
    (legal : ∀ x ∈ V, f x = x ∨ paired x (f x)) (x : ℕ) (hx : x ∈ V) :
    f (f x) = x := by
  rcases legal x hx with h|h
  · rw [h,h]
  · have r : paired (f x) x := Or.symm h
    rcases legal (f x) (stay x hx) with k|k
    · exact rule (f x) (stay x hx) x hx r
    · exact swap_unique n H (f x) (f (f x)) x hn
        (band _ (stay _ (stay x hx))) (band x hx) k r

theorem channels (u v X Y : ℤ) :
    2*(u*X+v*Y) = (u+v)*(X+Y)+(u-v)*(X-Y) := by ring

theorem odd_cancel (u v X Y : ℤ) :
    (u+v)*(X-Y)+(v+u)*(Y-X) = 0 ∧ (u-v)*(X+Y)+(v-u)*(Y+X) = 0 := by
  constructor <;> ring

theorem paired_zero (u v X Y : ℤ) (hv : v*v = 1) :
    u*X + v*Y = 0 ↔ Y = -(u*v)*X := by
  constructor
  · intro h
    linear_combination v*h - Y*hv
  · intro h
    rw [h]
    linear_combination -u*X*hv

end Boundary34

#print axioms Boundary34.swap_unique
#print axioms Boundary34.involution
#print axioms Boundary34.channels
#print axioms Boundary34.odd_cancel
#print axioms Boundary34.paired_zero

#print axioms Boundary34.separation
#print axioms Boundary34.tick_gap

#print axioms Boundary34.narrow
#print axioms Boundary34.hole
#print axioms Boundary34.core
#print axioms Boundary34.core_square
#print axioms Boundary34.family
#print axioms Boundary34.uniqueB
#print axioms Boundary34.uniqueA
#print axioms Boundary34.chain
#print axioms Boundary34.order
#print axioms Boundary34.spacing
#print axioms Boundary34.near
#print axioms Boundary34.shift
#print axioms Boundary34.decompose
#print axioms Boundary34.aligned
#print axioms Boundary34.opposite
#print axioms Boundary34.unit_error
#print axioms Boundary34.budget
#print axioms Boundary34.transfer
