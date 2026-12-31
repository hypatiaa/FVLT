import PhaseSix
open Finset ArithmeticFunction
namespace PrimeFold

theorem outside (n a p : ℕ) (ha : n < a) (hp : p.Prime) :
    3*n^2 < (a*p)^2 := by
  have h := Nat.mul_le_mul_left a hp.two_le
  nlinarith

theorem flip (a p : ℕ) (hp : p.Prime) (h : ¬ p ∣ a) :
    moebius (a*p) = -moebius a := by
  rw [isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr h).symm,
    moebius_apply_prime hp]
  ring

theorem root (g : ℕ → ℤ) (one : g 1 = 1)
    (law : ∀ a p : ℕ, p.Prime → ¬ p ∣ a → g (a*p) = -g a)
    (p : ℕ) (hp : p.Prime) : g p = -1 := by
  simpa [one] using law 1 p hp hp.not_dvd_one

theorem free (g : ℕ → ℤ) (fixed : ∀ a, ¬ Nat.Prime a → g a = moebius a)
    (a p : ℕ) (ha : 1 < a) (na : ¬ a.Prime) (hp : p.Prime) (h : ¬ p ∣ a) :
    g (a*p) = -g a := by
  have hh : ¬ Nat.Prime (a*p) := by
    intro q
    have e := (Nat.dvd_prime q).mp (dvd_mul_right a p)
    rcases e with e|e
    · omega
    · nlinarith [hp.two_le]
  rw [fixed _ hh,fixed _ na,flip a p hp h]

theorem halfShift (z : ℂ) (k : ℕ) :
    (-z)^k = (if k%2 = 0 then 1 else -1) * z^k := by
  rw [neg_eq_neg_one_mul z,mul_pow]
  split
  next h => rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
  next h => rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega : k%2 = 1))]

theorem split (A B E O : ℝ) (h : E+O=A) (s : E-O=B) :
    O=(A-B)/2 ∧ E=(A+B)/2 := by
  constructor <;> linarith

theorem classes (A B M O T : ℝ) (h : M^2/3+T+O=A) (s : M^2/3+T-O=B) :
    O=(A-B)/2 ∧ T=(A+B)/2-M^2/3 ∧ 4*M^2/3+T+O=M^2+A := by
  obtain ⟨u,v⟩ := split A B (M^2/3+T) O h s
  exact ⟨u,by linarith,by linarith⟩

theorem outer (x n : ℝ) :
    (x < 27*n^4/16 ∨ 16*n^4/3 < x) ↔
    (16*x < 27*n^4 ∨ 16*n^4 < 3*x) := by
  constructor <;> intro h <;> rcases h with h|h <;> [left;right;left;right] <;> linarith

theorem contrast (C L K m : ℝ) (hp : |C+L+m^2| ≤ K)
    (hm : |C-L+m^2| ≤ K) (hz : |C| ≤ K) : m^2 ≤ 2*K := by
  rw [abs_le] at hp hm hz
  linarith

theorem paired (C L m t : ℝ) :
    (C+L*t+(m*t)^2)+(C-L*t+(m*t)^2)-2*C = 2*(m*t)^2 := by
  ring
theorem truncated (n a p : ℕ) (ha : 1 < a) (hp : p.Prime) (h : ¬ p ∣ a)
    (bound : (a*p)^2 ≤ 3*n^2) (g : ℕ → ℤ)
    (fix : ∀ b, b ≤ n ∨ ¬ Nat.Prime b → g b = moebius b) :
    g (a*p) = -g a := by
  have lo : a ≤ n := le_of_not_gt fun e => (not_lt_of_ge bound) (outside n a p e hp)
  have nc : ¬ Nat.Prime (a*p) := by
    intro q
    rcases (Nat.dvd_prime q).mp (dvd_mul_right a p) with e|e
    · omega
    · nlinarith [hp.two_le]
  rw [fix _ (.inr nc),fix _ (.inl lo),flip a p hp h]

theorem allocate (S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ)
    (h : ∑ p ∈ S, w p ≠ 0) :
    ∑ p ∈ S, (w p / (∑ q ∈ S, w q)) * x = x := by
  rw [← sum_mul, ← sum_div, div_self h, one_mul]

theorem uniqueRoot (g : ℕ → ℤ) (one : g 1 = 1)
    (law : ∀ a p : ℕ, p.Prime → ¬ p ∣ a → g (a*p) = -g a)
    (d : ℕ) (hd : Squarefree d) : g d = moebius d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases e : d = 1
    · simp [e,one]
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨a,rfl⟩ := hpd
    have ha : Squarefree a := hd.squarefree_of_dvd (dvd_mul_left a p)
    have h : ¬ p ∣ a := by
      intro H
      exact hp.ne_one (Nat.isUnit_iff.mp (hd p (Nat.mul_dvd_mul_left p H)))
    have lt : a < p*a := by
      exact lt_of_lt_of_le (show a < 2*a by have := ha.ne_zero; omega) (Nat.mul_le_mul_right a hp.two_le)
    rw [mul_comm p a,law a p hp h,flip a p hp h,ih a lt ha]
theorem loopParity (h : ℕ → ℕ) (m : ℕ) (closed : h m = h 0)
    (edge : ∀ i < m, h (i+1) = h i + 1 ∨ h i = h (i+1) + 1) : m%2 = 0 := by
  have aux (j : ℕ) (hj : j ≤ m) : h j % 2 = (h 0+j)%2 := by
    induction j with
    | zero => simp
    | succ i ih =>
      have a := ih (by omega)
      have b := edge i hj
      omega
  have := aux m le_rfl
  omega

theorem seam (f : ℤ → ℝ) (q t : ℤ) (per : ∀ i, f (i+2*q) = f i) :
    f (t+q) - f (t+q+q) = -(f t - f (t+q)) ∧
    f (t+q) + f (t+q+q) = f t + f (t+q) := by
  rw [show t+q+q = t+2*q by ring,per]
  constructor <;> ring
theorem exchange (u v : ℂ) :
    v*u = u*v ∧ v*star u = star (u*star v) := by
  simp [mul_comm]

theorem productPath (z w : ℂ) (h : w * star w = 1) :
    (z*w)*(z*star w) = z^2 := by
  calc
    _ = z^2*(w*star w) := by ring
    _ = _ := by rw [h,mul_one]

theorem cliffordSeam (z w : ℂ) :
    ((-z)*(-star w),(-z)*star (-star w)) = (z*star w,z*w) ∧
    (-star w).re = -w.re := by
  simp

theorem fiber (z w : ℂ) (hz : z ≠ 0) :
    z*w = z*star w ↔ w.im = 0 := by
  rw [mul_right_inj' hz]
  constructor
  · intro h
    have e := congrArg Complex.im h
    simp at e
    linarith
  · intro h
    apply Complex.ext <;> simp [h]
theorem four (C L R m : ℝ) :
    (C+L+m^2)+(C-L+m^2)-(C+R)-(C-R) = 2*m^2 := by
  ring
end PrimeFold
#print axioms PrimeFold.outside
#print axioms PrimeFold.flip
#print axioms PrimeFold.root
#print axioms PrimeFold.free
#print axioms PrimeFold.halfShift
#print axioms PrimeFold.split
#print axioms PrimeFold.classes
#print axioms PrimeFold.outer
#print axioms PrimeFold.contrast
#print axioms PrimeFold.paired
#print axioms PrimeFold.truncated
#print axioms PrimeFold.allocate
#print axioms PrimeFold.uniqueRoot
#print axioms PrimeFold.loopParity
#print axioms PrimeFold.seam
#print axioms PrimeFold.exchange
#print axioms PrimeFold.productPath
#print axioms PrimeFold.cliffordSeam
#print axioms PrimeFold.fiber
#print axioms PrimeFold.four
