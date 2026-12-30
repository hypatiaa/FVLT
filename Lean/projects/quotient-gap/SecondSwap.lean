import Mathlib

namespace SecondSwap

def sector (s t a b c d : ℤ) := a + s*b + t*c + s*t*d

theorem sectors (a b c d : ℤ) :
    sector 1 1 a b c d + sector 1 (-1) a b c d +
    sector (-1) 1 a b c d + sector (-1) (-1) a b c d = 4*a := by
  unfold sector
  ring

theorem project (s t a b c d x y z w : ℤ) :
    sector s t a b c d * sector s t x y z w =
    a * sector s t x y z w + b * (s * sector s t x y z w) +
    c * (t * sector s t x y z w) + d * (s*t * sector s t x y z w) := by
  unfold sector
  ring

theorem exchange (s t a b c d : ℤ) (hs : s*s = 1) :
    sector s t b a d c = s * sector s t a b c d := by
  unfold sector
  linear_combination -(b + t*d)*hs

theorem exchangeS (s t a b c d : ℤ) (ht : t*t = 1) :
    sector s t c d a b = t * sector s t a b c d := by
  unfold sector
  linear_combination -(c + s*d)*ht

theorem fixed (a c : ℤ) :
    sector (-1) 1 a a c c = 0 ∧ sector (-1) (-1) a a c c = 0 := by
  unfold sector
  constructor <;> ring

theorem core (n d a : ℕ) (hn : 100 ≤ n) (lo : 131*n ≤ 100*d)
    (hi : 100*d ≤ 132*n) (ha : n < a) (cap : 15*a ≤ 26*n) :
    3*a+1 < 4*d ∧ 3*d+1 < 4*a := by
  omega

theorem high (k a : ℕ) (odd : a % 2 = 1) :
    4*a ≠ 3*(24*k+5)+1 ∧ 4*a+1 ≠ 3*(24*k+5) := by
  omega

def entry (i j : ℕ) : ℤ := if i < j then 2 else 1

theorem mixed (i j k l : ℕ) (hi : i < j) (hk : k < l) (hil : i < l) :
    entry i j - entry i l - entry k j + entry k l =
      if j ≤ k then 1 else 0 := by
  unfold entry
  split_ifs <;> omega

theorem separate (i j k l : ℕ)
    (h : (i < j ∧ i < l ∧ k < j ∧ k < l) ∨
         (j ≤ i ∧ l ≤ i ∧ j ≤ k ∧ l ≤ k)) :
    entry i j - entry i l - entry k j + entry k l = 0 := by
  unfold entry
  split_ifs <;> omega

def energy (b x y : ℤ) := 2*b*b*x*y

theorem block (b x y : ℤ) :
    2 * ((b*x)*(b*y)*2 - (b*x)*(b*y)*2 - (b*x)*(b*y) + (b*x)*(b*y)*2) =
    energy b x y := by
  unfold energy
  ring

theorem reverse (b x y : ℤ) : energy b x (-y) = -energy b x y := by
  unfold energy
  ring

theorem gain (b x : ℤ) :
    2 * energy b x x = b * (4*b*x^2) ∧
    2 * energy b x (-x) = -b * (4*b*x^2) := by
  unfold energy
  constructor <;> ring

theorem aggregate {ι : Type} (I : Finset ι) (b : ℤ) (x : ι → ℤ) :
    2 * (∑ i ∈ I, energy b (x i) (x i)) = b * ∑ i ∈ I, 4*b*(x i)^2 := by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (gain b (x i)).1

theorem track {ι : Type} (I : Finset ι) (a x r l : ι → ℤ) (D : ℤ)
    (ha : ∀ i ∈ I, |a i| ≤ 1) (hx : ∀ i ∈ I, |x i| ≤ r i + l i)
    (hr : ∑ i ∈ I, r i ≤ D) (hl : ∑ i ∈ I, l i ≤ D) :
    |∑ i ∈ I, a i * x i| ≤ 2*D := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, (r i + l i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (ha i hi)).trans (hx i hi)
    _ ≤ 2*D := by rw [Finset.sum_add_distrib]; omega

theorem oddBudget (u v w D : ℤ) (hu : |u| ≤ 2*D) (hv : |v| ≤ 2*D)
    (hw : |w| ≤ 2*D) : |u+v+w| ≤ 6*D := by
  simp only [abs_le] at *
  omega

theorem residual (W p m u v D : ℤ) (eq : 4*W = p+m+u+v)
    (hu : |u+v| ≤ 24*D) : |4*W-(p+m)| ≤ 24*D := by
  simp only [abs_le] at *
  omega

theorem sweep (f : ℕ → ℤ) (hf : Antitone f) (m : ℕ) (D : ℤ)
    (top : f 0 ≤ D) (bottom : 0 ≤ f (2*m)) :
    ∑ i ∈ Finset.range m, (f (2*i) - f (2*i+1)) ≤ D := by
  suffices h : ∀ k : ℕ, ∑ i ∈ Finset.range k, (f (2*i) - f (2*i+1)) ≤ f 0 - f (2*k) by
    have := h m
    omega
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := hf (show 2*k+1 ≤ 2*(k+1) by omega)
    omega

end SecondSwap

#print axioms SecondSwap.sectors
#print axioms SecondSwap.project
#print axioms SecondSwap.exchange
#print axioms SecondSwap.exchangeS
#print axioms SecondSwap.fixed
#print axioms SecondSwap.core
#print axioms SecondSwap.high
#print axioms SecondSwap.mixed
#print axioms SecondSwap.separate
#print axioms SecondSwap.block
#print axioms SecondSwap.reverse
#print axioms SecondSwap.gain
#print axioms SecondSwap.aggregate
#print axioms SecondSwap.track
#print axioms SecondSwap.oddBudget
#print axioms SecondSwap.residual
#print axioms SecondSwap.sweep
