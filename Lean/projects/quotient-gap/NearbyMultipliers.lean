import Mathlib
import D56Coupling

namespace NearbyMultipliers
open ArithmeticFunction D56Coupling Finset
noncomputable section

-- Finite integer coefficients of the principal-mod-3 specialization at zero.
def poly (x : ℕ) : ℤ := ∑ i ∈ range x, cut3 (i+1)

theorem prefixStep (x : ℕ) : M6 (x+1) = M6 x + arrival (x+1) := by
  unfold M6
  rw [sum_filter, sum_filter]
  have eq : Ioc 0 (x+1) = insert (x+1) (Ioc 0 x) := by
    ext i
    simp only [mem_Ioc,mem_insert]
    omega
  rw [eq, sum_insert (by simp)]
  unfold arrival
  rw [add_comm]

theorem prefixHalf (x : ℕ) :
    M6 ((x+1)/2) = M6 (x/2) + departure (x+1) := by
  unfold departure
  split
  · rw [show (x+1)/2 = x/2+1 by omega, prefixStep]
  · rw [show (x+1)/2 = x/2 by omega, add_zero]

theorem polynomialBand (x : ℕ) : poly x = V x := by
  rw [V_eq_M6_sub_M6_half]
  induction x with
  | zero => simp [poly]
  | succ x ih =>
    unfold poly at *
    rw [sum_range_succ, ih, prefixStep, prefixHalf, ← arrival_sub_departure_eq_cut3]
    ring

def layers (x : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => poly x + layers (x/2) j

theorem dyadic (x j : ℕ) : layers x j = M6 x - M6 (x/2^j) := by
  induction j generalizing x with
  | zero => simp [layers]
  | succ j ih =>
    rw [layers, ih, polynomialBand, V_eq_M6_sub_M6_half, Nat.div_div_eq_div_mul,
      pow_succ']
    ring

theorem complete (x j : ℕ) (h : x < 2^j) : layers x j = M6 x := by
  rw [dyadic, Nat.div_eq_of_lt h]
  simp [M6]

def row (n H d : ℕ) : ℤ :=
  M6 H - M6 n + (M6 (min H (2*n^2/d)) - M6 (max n (3*n^2/(2*d))))

def strip (n H d e : ℕ) (F : ℕ → ℤ) : ℤ :=
  (F (min H (2*n^2/d)) - F (min H (2*n^2/e))) -
  (F (max n (3*n^2/(2*d))) - F (max n (3*n^2/(2*e))))

theorem subtractRows (n H d e : ℕ) : row n H d - row n H e = strip n H d e M6 := by
  unfold row strip
  ring

theorem polynomialStrip (n H d e j : ℕ) (hn : n ≤ H) (hd : n < d) (he : n < e)
    (hH : 3*n^2 ≤ 2*H*n) (hj : H < 2^j) :
    row n H d - row n H e = strip n H d e (fun x => layers x j) := by
  have h (t : ℕ) (ht : n < t) : max n (3*n^2/(2*t)) ≤ H := by
    refine max_le hn ?_
    have hm : 3*n^2 < (H+1)*(2*t) := by nlinarith
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hm)
  rw [subtractRows]
  simp only [strip]
  rw [complete _ _ (lt_of_le_of_lt (min_le_left H _) hj),
      complete _ _ (lt_of_le_of_lt (min_le_left H _) hj),
      complete _ _ (lt_of_le_of_lt (h d hd) hj),
      complete _ _ (lt_of_le_of_lt (h e he) hj)]

theorem opposite (a b k : ℕ) (ha : Nat.Coprime a k) (hb : Nat.Coprime b k)
    (h : moebius a = -moebius b) : moebius (a*k) = -moebius (b*k) := by
  rw [IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius ha,
    IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius hb, h, neg_mul]

theorem charge (a b k n H : ℕ) (ha : Nat.Coprime a k) (hb : Nat.Coprime b k)
    (h : moebius a = -moebius b) :
    moebius (a*k)*row n H (a*k) + moebius (b*k)*row n H (b*k) =
      moebius (a*k)*strip n H (a*k) (b*k) M6 := by
  rw [← subtractRows, opposite a b k ha hb h]
  ring

theorem primeBarrier (a k : ℕ) (hp : Nat.Prime (a*k)) (hk : 1 < k) : a = 1 := by
  rcases hp.eq_one_or_self_of_dvd k (dvd_mul_left k a) with h|h
  · omega
  · exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by simpa using h.symm : a*k=1*k)

theorem isolated (a b k : ℕ) (hp : Nat.Prime (a*k)) (hk : 1 < k)
    (near : 95*b ≤ 101*a) (hb : 0 < b) : a = b := by
  have := primeBarrier a k hp hk
  omega

theorem narrow (n d e : ℕ) (hd : n < d) (h : 16*(e-n)/n = 16*(d-n)/n)
    (hn : 0 < n) : 95*e ≤ 101*d := by
  have h₁ := Nat.mod_add_div (16*(e-n)) n
  have h₂ := Nat.mod_add_div (16*(d-n)) n
  rw [h] at h₁
  have h₃ := Nat.mod_lt (16*(e-n)) hn
  omega

theorem uncross (a b c d : ℤ) (hab : a ≤ b) (hcd : c ≤ d) :
    |a-c| + |b-d| ≤ |a-d| + |b-c| := by
  simp only [abs_eq_max_neg]
  omega

theorem cutBound (s : Finset ℕ) (f : ℕ → ℤ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := by
  exact abs_sum_le_sum_abs _ _

theorem cutExact (s : Finset ℕ) (f : ℕ → ℤ)
    (h : (∀ i ∈ s, 0 ≤ f i) ∨ (∀ i ∈ s, f i ≤ 0)) :
    |∑ i ∈ s, f i| = ∑ i ∈ s, |f i| := by
  rcases h with hp|hn
  · rw [abs_of_nonneg (sum_nonneg hp)]
    exact sum_congr rfl fun i hi => (abs_of_nonneg (hp i hi)).symm
  · rw [abs_of_nonpos (sum_nonpos hn), ← sum_neg_distrib]
    exact sum_congr rfl fun i hi => (abs_of_nonpos (hn i hi)).symm

-- A finite cut certificate. Each i is one paired row (or a row against zero).
theorem cutCertificate (s levels : Finset ℕ) (delta : ℕ → ℕ → ℤ) (cost : ℕ → ℤ)
    (rows : ∀ i ∈ s, cost i = ∑ t ∈ levels, |delta i t|)
    (sortedCuts : ∀ t ∈ levels, (∀ i ∈ s, 0 ≤ delta i t) ∨ (∀ i ∈ s, delta i t ≤ 0)) :
    (∑ i ∈ s, cost i) = ∑ t ∈ levels, |∑ i ∈ s, delta i t| := by
  rw [sum_congr rfl rows, sum_comm]
  exact sum_congr rfl fun t ht => (cutExact s (fun i => delta i t) (sortedCuts t ht)).symm

theorem signedControl (s levels : Finset ℕ) (delta : ℕ → ℕ → ℤ) (w : ℕ → ℤ)
    (rows : ∀ i ∈ s, w i = ∑ t ∈ levels, delta i t) (B : ℤ)
    (budget : (∑ t ∈ levels, |∑ i ∈ s, delta i t|) ≤ B) :
    |∑ i ∈ s, w i| ≤ B := by
  rw [sum_congr rfl rows, sum_comm]
  exact (cutBound levels (fun t => ∑ i ∈ s, delta i t)).trans budget

end
end NearbyMultipliers

#print axioms NearbyMultipliers.prefixStep
#print axioms NearbyMultipliers.prefixHalf
#print axioms NearbyMultipliers.polynomialBand
#print axioms NearbyMultipliers.dyadic
#print axioms NearbyMultipliers.complete
#print axioms NearbyMultipliers.subtractRows
#print axioms NearbyMultipliers.polynomialStrip
#print axioms NearbyMultipliers.opposite
#print axioms NearbyMultipliers.charge
#print axioms NearbyMultipliers.primeBarrier
#print axioms NearbyMultipliers.isolated
#print axioms NearbyMultipliers.narrow
#print axioms NearbyMultipliers.uncross
#print axioms NearbyMultipliers.cutBound
#print axioms NearbyMultipliers.cutExact
#print axioms NearbyMultipliers.cutCertificate
#print axioms NearbyMultipliers.signedControl
