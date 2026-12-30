import Mathlib
namespace ComplementPhase
open ArithmeticFunction Finset

-- For a squarefree shell Q = s*t these are the signed Ramanujan values
-- on the two gcd classes, written using the prime-factor formula.
def value (s t : ℕ) : ℤ := (Nat.totient s : ℤ) * liouville t

theorem relative (s t : ℕ) :
    value s t * value t s =
      (Nat.totient s : ℤ) * Nat.totient t * liouville (s*t) := by
  unfold value
  rw [liouville_apply_mul]
  ring

theorem weighted {a b c d s t u v : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (hd : Squarefree d)
    (hm : a*b = s*u) (hn : c*d = t*v) :
    (moebius a * moebius b) * (moebius c * moebius d) =
      liouville (s*t) * liouville (u*v) := by
  have f {i : ℕ} (h : Squarefree i) : moebius i = liouville i := by
    rw [moebius_apply_of_squarefree h, liouville_apply h.ne_zero]
  rw [f ha, f hb, f hc, f hd, ← liouville_apply_mul, ← liouville_apply_mul,
    hm, hn, ← liouville_apply_mul, ← liouville_apply_mul]
  congr 1
  ring

theorem strictCancel {s t u : ℕ} (odd : liouville (s*t) = -1) :
    liouville (s*u) + liouville (t*u) = 0 := by
  have h : liouville s + liouville t = 0 := by
    rw [liouville_apply_mul] at odd
    have hs : s ≠ 0 := by intro e; simp [e] at odd
    have a : |liouville s| = 1 := by rw [liouville_apply hs, abs_pow]; simp
    have hh : liouville s = 1 ∨ liouville s = -1 := by
      rcases le_total 0 (liouville s) with h|h
      · exact Or.inl ((abs_of_nonneg h).symm.trans a)
      · rw [abs_of_nonpos h] at a; omega
    rcases hh with h|h <;> rw [h] at odd <;> omega
  rw [liouville_apply_mul,liouville_apply_mul,← add_mul,h,zero_mul]

theorem possibleRatio {x s t u : ℕ}
    (lo : 3*x < 2*(s*u)) (hi : t*u ≤ 2*x) : 3*t < 4*s := by
  by_contra! h
  nlinarith [Nat.mul_le_mul_right u h]

theorem no385 {x s t u : ℕ} (q : s*t = 385)
    (a : 3*x < 2*(s*u)) (b : s*u ≤ 2*x)
    (c : 3*x < 2*(t*u)) (d : t*u ≤ 2*x) : False := by
  have h := possibleRatio a d
  have k := possibleRatio c b
  have hs : 17 ≤ s ∧ s ≤ 22 := by
    constructor
    · by_contra! l
      nlinarith [Nat.mul_le_mul_left s h.le]
    · by_contra! l
      nlinarith [Nat.mul_le_mul_left s k.le]
  obtain ⟨lb,ub⟩ := hs
  interval_cases s <;> omega

theorem only1085 {x s t u : ℕ} (q : s*t = 1085) (le : s ≤ t)
    (a : 3*x < 2*(s*u)) (d : t*u ≤ 2*x) : s=31 ∧ t=35 := by
  have h := possibleRatio a d
  have hs : 29 ≤ s ∧ s ≤ 32 := by
    constructor
    · by_contra! l
      nlinarith [Nat.mul_le_mul_left s h.le]
    · by_contra! l
      nlinarith [Nat.mul_le_mul_left s le]
  obtain ⟨lb,ub⟩ := hs
  interval_cases s <;> omega

theorem leftover (a b : ℤ) :
    |a-b| = a+b-2*min a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,abs_of_nonpos (by omega : a-b ≤ 0)]; omega
  · rw [min_eq_right h,abs_of_nonneg (by omega : 0 ≤ a-b)]; omega

theorem missingUnit {x q u : ℕ} (hq : 2 ≤ q) (lo : 3*x < 2*u) :
    2*x < q*u := by nlinarith [Nat.mul_le_mul_right u hq]

theorem opposedButAdded {s t u v : ℕ} (odd : liouville (s*t) = -1)
    (op : liouville (u*v) = -1) : liouville (s*u) * liouville (t*v) = 1 := by
  rw [← liouville_apply_mul, show s*u*(t*v)=s*t*(u*v) by ring,
    liouville_apply_mul,odd,op]
  norm_num
#print axioms missingUnit
#print axioms opposedButAdded
#print axioms relative
#print axioms weighted
#print axioms strictCancel
#print axioms possibleRatio
#print axioms no385
#print axioms only1085
#print axioms leftover
end ComplementPhase
