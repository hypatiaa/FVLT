import Mathlib

open Finset

namespace Mod9Energy

noncomputable section

/-- Signed Mobius term restricted to coprime-to-6 integers. -/
def mu6 (n : ℕ) : ℝ :=
  if Nat.Coprime n 6 then (ArithmeticFunction.moebius n : ℝ) else 0

/-- Even cubic character cosets of {±1} in (ℤ/9ℤ)×. -/
def isClassA (n : ℕ) : Bool := n % 9 == 1 || n % 9 == 8
def isClassB (n : ℕ) : Bool := n % 9 == 2 || n % 9 == 7
def isClassC (n : ℕ) : Bool := n % 9 == 4 || n % 9 == 5

/-- Dyadic interval (X/2, X] as Finset.Ioc (X/2) X. -/
def dyad (X : ℕ) : Finset ℕ := Finset.Ioc (X / 2) X

def A (X : ℕ) : ℝ := ∑ n ∈ dyad X, if isClassA n then mu6 n else 0
def B (X : ℕ) : ℝ := ∑ n ∈ dyad X, if isClassB n then mu6 n else 0
def C (X : ℕ) : ℝ := ∑ n ∈ dyad X, if isClassC n then mu6 n else 0

def V (X : ℕ) : ℝ := A X + B X + C X

/-- Real quadratic form equal to |A + ω B + ω² C|² for a primitive cube root ω. -/
def Wsq (a b c : ℝ) : ℝ := a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a

def Q (X : ℕ) : ℝ := 3 * ((A X) ^ 2 + (B X) ^ 2 + (C X) ^ 2)

/-- Full coprime-to-6 Mertens sum up to N. -/
def M6 (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, mu6 n

/-- Full partial sums up to N in each mod-9 class. -/
def MA (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, if isClassA n then mu6 n else 0
def MB (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, if isClassB n then mu6 n else 0
def MC (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, if isClassC n then mu6 n else 0

/-- Complex primitive cube root ω = -1/2 + (√3/2) i. -/
def omega : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  apply Complex.ext
  · simp [omega, sq]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [omega, sq]
    ring

/-- Complex cubic character sum W(X) = A(X) + ω B(X) + ω² C(X). -/
def Wc (a b c : ℝ) : ℂ := (a : ℂ) + omega * (b : ℂ) + omega ^ 2 * (c : ℂ)

lemma normSq_Wc (a b c : ℝ) : Complex.normSq (Wc a b c) = Wsq a b c := by
  unfold Wc Wsq omega
  simp only [Complex.normSq_apply, sq, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hs]
  ring

/-- 1. Exact Parseval identities: V² + 2 |W|² = 3 (A² + B² + C²). -/
theorem parseval_real (a b c : ℝ) :
    (a + b + c) ^ 2 + 2 * Wsq a b c = 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  unfold Wsq
  ring

theorem parseval_complex (a b c : ℝ) :
    (a + b + c) ^ 2 + 2 * Complex.normSq (Wc a b c) = 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [normSq_Wc]
  exact parseval_real a b c

lemma Wsq_nonneg (a b c : ℝ) : 0 ≤ Wsq a b c := by
  unfold Wsq
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

lemma V_sq_le_Q (X : ℕ) : (V X) ^ 2 ≤ Q X := by
  unfold V Q
  have h := parseval_real (A X) (B X) (C X)
  have hw := Wsq_nonneg (A X) (B X) (C X)
  linarith

lemma two_Wsq_le_Q (X : ℕ) : 2 * Wsq (A X) (B X) (C X) ≤ Q X := by
  unfold Q
  have h := parseval_real (A X) (B X) (C X)
  have hv : 0 ≤ (A X + B X + C X) ^ 2 := sq_nonneg _
  linarith

/-- Partition of coprime-to-6 integers into the three mod-9 classes. -/
lemma cop6_mod9_partition (n : ℕ) (h : Nat.Coprime n 6) :
    (if isClassA n then mu6 n else 0) +
    (if isClassB n then mu6 n else 0) +
    (if isClassC n then mu6 n else 0) = mu6 n := by
  have h3 : ¬ (3 ∣ n) := by
    intro hd
    have hgcd : 3 ∣ Nat.gcd n 6 := Nat.dvd_gcd hd (by norm_num)
    rw [h.gcd_eq_one] at hgcd
    omega
  have hm : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by
    omega
  rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;>
    simp [isClassA, isClassB, isClassC, h1]

lemma V_eq_sum_dyad (X : ℕ) : V X = ∑ n ∈ dyad X, mu6 n := by
  unfold V A B C
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : Nat.Coprime n 6
  · exact cop6_mod9_partition n h
  · simp [mu6, h]

lemma sum_Icc_split (f : ℕ → ℝ) (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, f n = (∑ n ∈ Finset.Icc 1 (X / 2), f n) + ∑ n ∈ dyad X, f n := by
  unfold dyad
  have hdisj : Disjoint (Finset.Icc 1 (X / 2)) (Finset.Ioc (X / 2) X) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_Icc] at hn1
    rw [Finset.mem_Ioc] at hn2
    omega
  have hunion : Finset.Icc 1 (X / 2) ∪ Finset.Ioc (X / 2) X = Finset.Icc 1 X := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

theorem V_eq_M6_sub (X : ℕ) : V X = M6 X - M6 (X / 2) := by
  rw [V_eq_sum_dyad, M6, M6, sum_Icc_split mu6 X]
  ring

theorem Wc_eq_sub (X : ℕ) :
    Wc (A X) (B X) (C X) = Wc (MA X) (MB X) (MC X) - Wc (MA (X / 2)) (MB (X / 2)) (MC (X / 2)) := by
  have hA : A X = MA X - MA (X / 2) := by
    unfold A MA; rw [sum_Icc_split _ X]; ring
  have hB : B X = MB X - MB (X / 2) := by
    unfold B MB; rw [sum_Icc_split _ X]; ring
  have hC : C X = MC X - MC (X / 2) := by
    unfold C MC; rw [sum_Icc_split _ X]; ring
  rw [hA, hB, hC]
  unfold Wc
  push_cast
  ring

/-- 2. Conditional dyadic strong-induction transfer:
    A uniform bound Q(X) ≤ C * X^(2θ) for all X ≥ 1 forces the Mertens bound
    |M6(N)| ≤ max(1, √C / (1 - 2^(-θ))) * N^θ for EVERY N ≥ 1. -/
theorem dyadic_mertens_of_Q_bound
    (C_const θ : ℝ) (hC : 0 ≤ C_const) (hθ : 0 < θ)
    (hQ : ∀ X : ℕ, 1 ≤ X → Q X ≤ C_const * (X : ℝ) ^ (2 * θ)) :
    ∀ N : ℕ, 1 ≤ N →
      |M6 N| ≤ max 1 (Real.sqrt C_const / (1 - (2 : ℝ) ^ (-θ))) * (N : ℝ) ^ θ := by
  set K : ℝ := max 1 (Real.sqrt C_const / (1 - (2 : ℝ) ^ (-θ)))
  have h2pow_lt : (2 : ℝ) ^ (-θ) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : (1 : ℝ) < (2 : ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ
    exact (inv_lt_one_iff₀.mpr (Or.inr h1))
  have hdenom : 0 < 1 - (2 : ℝ) ^ (-θ) := by linarith
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : Real.sqrt C_const / (1 - (2 : ℝ) ^ (-θ)) ≤ K := le_max_right _ _
  have hK_step : K * (2 : ℝ) ^ (-θ) + Real.sqrt C_const ≤ K := by
    have hmul : Real.sqrt C_const ≤ K * (1 - (2 : ℝ) ^ (-θ)) :=
      (div_le_iff₀ hdenom).mp hK2
    linarith
  have hK_nonneg : 0 ≤ K := by linarith
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases h1 : N = 1
    · subst h1
      have hM1 : M6 1 = 1 := by
        unfold M6 mu6
        simp
      rw [hM1]
      simp [hK1]
    · have hN2 : 2 ≤ N := by omega
      have hhalf_ge1 : 1 ≤ N / 2 := by omega
      have hhalf_lt : N / 2 < N := Nat.div_lt_self (by omega) (by norm_num)
      have hIH := ih (N / 2) hhalf_lt hhalf_ge1
      have hVsq : (V N) ^ 2 ≤ C_const * (N : ℝ) ^ (2 * θ) :=
        (V_sq_le_Q N).trans (hQ N hN)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hVabs : |V N| ≤ Real.sqrt C_const * (N : ℝ) ^ θ := by
        have hsq : |V N| ^ 2 ≤ (Real.sqrt C_const * (N : ℝ) ^ θ) ^ 2 := by
          rw [sq_abs, mul_pow, Real.sq_sqrt hC, ← Real.rpow_natCast ((N : ℝ) ^ θ) 2,
              ← Real.rpow_mul hNpos.le]
          simpa [mul_comm] using hVsq
        have hrhs_nn : 0 ≤ Real.sqrt C_const * (N : ℝ) ^ θ := by positivity
        nlinarith [abs_nonneg (V N)]
      have hhalf_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
        have : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
        have : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have hhalf_pow : ((N / 2 : ℕ) : ℝ) ^ θ ≤ (2 : ℝ) ^ (-θ) * (N : ℝ) ^ θ := by
        have hmono : ((N / 2 : ℕ) : ℝ) ^ θ ≤ ((N : ℝ) / 2) ^ θ :=
          Real.rpow_le_rpow (by positivity) hhalf_le hθ.le
        have hdiv : ((N : ℝ) / 2) ^ θ = (2 : ℝ) ^ (-θ) * (N : ℝ) ^ θ := by
          rw [div_eq_mul_inv, Real.mul_rpow hNpos.le (by positivity),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              mul_comm]
        linarith
      have htri : |M6 N| ≤ |M6 (N / 2)| + |V N| := by
        have heq : M6 N = M6 (N / 2) + V N := by linarith [V_eq_M6_sub N]
        rw [heq]
        exact abs_add_le _ _
      calc |M6 N| ≤ |M6 (N / 2)| + |V N| := htri
        _ ≤ K * ((N / 2 : ℕ) : ℝ) ^ θ + Real.sqrt C_const * (N : ℝ) ^ θ := add_le_add hIH hVabs
        _ ≤ K * ((2 : ℝ) ^ (-θ) * (N : ℝ) ^ θ) + Real.sqrt C_const * (N : ℝ) ^ θ := by
            gcongr
        _ = (K * (2 : ℝ) ^ (-θ) + Real.sqrt C_const) * (N : ℝ) ^ θ := by ring
        _ ≤ K * (N : ℝ) ^ θ := by
            gcongr

/-- 3. Same unconditional dyadic strong-induction transfer for the cubic character sum Wc(MA,MB,MC). -/
theorem dyadic_cubic_of_Q_bound
    (C_const θ : ℝ) (hC : 0 ≤ C_const) (hθ : 0 < θ)
    (hQ : ∀ X : ℕ, 1 ≤ X → Q X ≤ C_const * (X : ℝ) ^ (2 * θ)) :
    ∀ N : ℕ, 1 ≤ N →
      ‖Wc (MA N) (MB N) (MC N)‖ ≤ max 1 (Real.sqrt (C_const / 2) / (1 - (2 : ℝ) ^ (-θ))) * (N : ℝ) ^ θ := by
  set K : ℝ := max 1 (Real.sqrt (C_const / 2) / (1 - (2 : ℝ) ^ (-θ)))
  have h2pow_lt : (2 : ℝ) ^ (-θ) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : (1 : ℝ) < (2 : ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ
    exact (inv_lt_one_iff₀.mpr (Or.inr h1))
  have hdenom : 0 < 1 - (2 : ℝ) ^ (-θ) := by linarith
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : Real.sqrt (C_const / 2) / (1 - (2 : ℝ) ^ (-θ)) ≤ K := le_max_right _ _
  have hK_step : K * (2 : ℝ) ^ (-θ) + Real.sqrt (C_const / 2) ≤ K := by
    have hmul : Real.sqrt (C_const / 2) ≤ K * (1 - (2 : ℝ) ^ (-θ)) :=
      (div_le_iff₀ hdenom).mp hK2
    linarith
  have hK_nonneg : 0 ≤ K := by linarith
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases h1 : N = 1
    · subst h1
      have hA1 : MA 1 = 1 := by unfold MA mu6 isClassA; simp
      have hB1 : MB 1 = 0 := by unfold MB mu6 isClassB; simp
      have hC1 : MC 1 = 0 := by unfold MC mu6 isClassC; simp
      rw [hA1, hB1, hC1]
      unfold Wc
      simp [hK1]
    · have hN2 : 2 ≤ N := by omega
      have hhalf_ge1 : 1 ≤ N / 2 := by omega
      have hhalf_lt : N / 2 < N := Nat.div_lt_self (by omega) (by norm_num)
      have hIH := ih (N / 2) hhalf_lt hhalf_ge1
      have hWsq : Wsq (A N) (B N) (C N) ≤ (C_const / 2) * (N : ℝ) ^ (2 * θ) := by
        have h := (two_Wsq_le_Q N).trans (hQ N hN)
        linarith
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hWnorm : ‖Wc (A N) (B N) (C N)‖ ≤ Real.sqrt (C_const / 2) * (N : ℝ) ^ θ := by
        have hsq : ‖Wc (A N) (B N) (C N)‖ ^ 2 ≤ (Real.sqrt (C_const / 2) * (N : ℝ) ^ θ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, normSq_Wc, mul_pow,
              Real.sq_sqrt (by linarith), ← Real.rpow_natCast ((N : ℝ) ^ θ) 2,
              ← Real.rpow_mul hNpos.le]
          simpa [mul_comm] using hWsq
        have hrhs_nn : 0 ≤ Real.sqrt (C_const / 2) * (N : ℝ) ^ θ := by positivity
        nlinarith [norm_nonneg (Wc (A N) (B N) (C N))]
      have hhalf_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
        have : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
        have : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have hhalf_pow : ((N / 2 : ℕ) : ℝ) ^ θ ≤ (2 : ℝ) ^ (-θ) * (N : ℝ) ^ θ := by
        have hmono : ((N / 2 : ℕ) : ℝ) ^ θ ≤ ((N : ℝ) / 2) ^ θ :=
          Real.rpow_le_rpow (by positivity) hhalf_le hθ.le
        have hdiv : ((N : ℝ) / 2) ^ θ = (2 : ℝ) ^ (-θ) * (N : ℝ) ^ θ := by
          rw [div_eq_mul_inv, Real.mul_rpow hNpos.le (by positivity),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              mul_comm]
        linarith
      have htri : ‖Wc (MA N) (MB N) (MC N)‖ ≤ ‖Wc (MA (N / 2)) (MB (N / 2)) (MC (N / 2))‖ + ‖Wc (A N) (B N) (C N)‖ := by
        have heq : Wc (MA N) (MB N) (MC N) = Wc (MA (N / 2)) (MB (N / 2)) (MC (N / 2)) + Wc (A N) (B N) (C N) := by
          rw [Wc_eq_sub N]; ring
        rw [heq]
        exact norm_add_le _ _
      calc ‖Wc (MA N) (MB N) (MC N)‖
          ≤ ‖Wc (MA (N / 2)) (MB (N / 2)) (MC (N / 2))‖ + ‖Wc (A N) (B N) (C N)‖ := htri
        _ ≤ K * ((N / 2 : ℕ) : ℝ) ^ θ + Real.sqrt (C_const / 2) * (N : ℝ) ^ θ := add_le_add hIH hWnorm
        _ ≤ K * ((2 : ℝ) ^ (-θ) * (N : ℝ) ^ θ) + Real.sqrt (C_const / 2) * (N : ℝ) ^ θ := by gcongr
        _ = (K * (2 : ℝ) ^ (-θ) + Real.sqrt (C_const / 2)) * (N : ℝ) ^ θ := by ring
        _ ≤ K * (N : ℝ) ^ θ := by gcongr

/-- 4. Finite probability-kernel Jensen / convexity obstruction:
    If a nonnegative probability average of (x_i, y_i, z_i) has squared norm > 1,
    then some point i in the support has x_i² + y_i² + z_i² > 1. -/
lemma sq_sum_le_weighted_sq {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * f i) ^ 2 ≤ ∑ i ∈ s, w i * (f i) ^ 2 := by
  set m : ℝ := ∑ i ∈ s, w i * f i
  have hnn : 0 ≤ ∑ i ∈ s, w i * (f i - m) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hexp : ∑ i ∈ s, w i * (f i - m) ^ 2 = (∑ i ∈ s, w i * (f i) ^ 2) - m ^ 2 := by
    calc ∑ i ∈ s, w i * (f i - m) ^ 2
        = ∑ i ∈ s, (w i * (f i) ^ 2 - 2 * m * (w i * f i) + m ^ 2 * w i) := by
          apply Finset.sum_congr rfl; intro i _; ring
      _ = (∑ i ∈ s, w i * (f i) ^ 2) - 2 * m * (∑ i ∈ s, w i * f i) + m ^ 2 * (∑ i ∈ s, w i) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i ∈ s, w i * (f i) ^ 2) - m ^ 2 := by
          rw [hsum]; change (∑ i ∈ s, w i * (f i) ^ 2) - 2 * m * m + m ^ 2 * 1 = _; ring
  linarith

theorem kernel_peak_witness {ι : Type*} (s : Finset ι) (w x y z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (havg : 1 < (∑ i ∈ s, w i * x i) ^ 2 + (∑ i ∈ s, w i * y i) ^ 2 + (∑ i ∈ s, w i * z i) ^ 2) :
    ∃ i ∈ s, 1 < (x i) ^ 2 + (y i) ^ 2 + (z i) ^ 2 := by
  by_contra h
  push Not at h
  have h1 := sq_sum_le_weighted_sq s w x hw hsum
  have h2 := sq_sum_le_weighted_sq s w y hw hsum
  have h3 := sq_sum_le_weighted_sq s w z hw hsum
  have hle : ∑ i ∈ s, w i * ((x i) ^ 2 + (y i) ^ 2 + (z i) ^ 2) ≤ ∑ i ∈ s, w i * 1 := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
  have hcomb : ∑ i ∈ s, w i * ((x i) ^ 2 + (y i) ^ 2 + (z i) ^ 2) =
      (∑ i ∈ s, w i * (x i) ^ 2) + (∑ i ∈ s, w i * (y i) ^ 2) + (∑ i ∈ s, w i * (z i) ^ 2) := by
    simp only [mul_add, Finset.sum_add_distrib]
  simp only [mul_one, hsum] at hle
  linarith

/-- 5. Exact finite small-cutoff witness at X = 23: Q(23) = 24 > 23. -/
lemma mu_prime_val (p : ℕ) (hp : Nat.Prime p) : (ArithmeticFunction.moebius p : ℝ) = -1 := by
  rw [ArithmeticFunction.moebius_apply_prime hp]
  norm_num

lemma mu6_noncop (n : ℕ) (h : ¬ Nat.Coprime n 6) : mu6 n = 0 := by
  simp [mu6, h]

lemma dyad_23 : dyad 23 = {12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} := by
  ext n
  simp only [dyad, Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem witness_23 : A 23 = -2 ∧ B 23 = 0 ∧ C 23 = -2 ∧ Q 23 = 24 ∧ (23 : ℝ) < Q 23 := by
  have h13 : (ArithmeticFunction.moebius 13 : ℝ) = -1 := mu_prime_val 13 (by norm_num)
  have h17 : (ArithmeticFunction.moebius 17 : ℝ) = -1 := mu_prime_val 17 (by norm_num)
  have h19 : (ArithmeticFunction.moebius 19 : ℝ) = -1 := mu_prime_val 19 (by norm_num)
  have h23 : (ArithmeticFunction.moebius 23 : ℝ) = -1 := mu_prime_val 23 (by norm_num)
  have hm13 : mu6 13 = -1 := by simp [mu6, show Nat.Coprime 13 6 by decide, h13]
  have hm14 : mu6 14 = 0 := mu6_noncop 14 (by decide)
  have hm16 : mu6 16 = 0 := mu6_noncop 16 (by decide)
  have hm17 : mu6 17 = -1 := by simp [mu6, show Nat.Coprime 17 6 by decide, h17]
  have hm19 : mu6 19 = -1 := by simp [mu6, show Nat.Coprime 19 6 by decide, h19]
  have hm20 : mu6 20 = 0 := mu6_noncop 20 (by decide)
  have hm22 : mu6 22 = 0 := mu6_noncop 22 (by decide)
  have hm23 : mu6 23 = -1 := by simp [mu6, show Nat.Coprime 23 6 by decide, h23]
  have hA : A 23 = -2 := by
    unfold A; rw [dyad_23]
    simp [isClassA, hm17, hm19]
    norm_num
  have hB : B 23 = 0 := by
    unfold B; rw [dyad_23]
    simp [isClassB, hm16, hm20]
  have hC : C 23 = -2 := by
    unfold C; rw [dyad_23]
    simp [isClassC, hm13, hm14, hm22, hm23]
    norm_num
  have hQ : Q 23 = 24 := by
    unfold Q; rw [hA, hB, hC]; norm_num
  exact ⟨hA, hB, hC, hQ, by linarith⟩




/-! ## Priority 1 Extension: Continuous Jensen, Late-Time Recurrence, and Rational Witness Bounds -/

/-- 6. Continuous-integral Jensen inequality for any nonnegative probability-normalized kernel. -/
theorem continuous_sq_integral_le {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (K f : α → ℝ)
    (hK_nn : ∀ u, 0 ≤ K u)
    (hK_int : MeasureTheory.Integrable K μ)
    (hK_one : ∫ u, K u ∂μ = 1)
    (hKf : MeasureTheory.Integrable (fun u => K u * f u) μ)
    (hKf2 : MeasureTheory.Integrable (fun u => K u * (f u) ^ 2) μ) :
    (∫ u, K u * f u ∂μ) ^ 2 ≤ ∫ u, K u * (f u) ^ 2 ∂μ := by
  set m : ℝ := ∫ u, K u * f u ∂μ
  have hnn : 0 ≤ ∫ u, K u * (f u - m) ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg fun u => mul_nonneg (hK_nn u) (sq_nonneg _)
  have heq : (fun u => K u * (f u - m) ^ 2) =
      (fun u => (K u * (f u) ^ 2 - (2 * m) * (K u * f u)) + m ^ 2 * K u) := by
    funext u; ring
  rw [heq] at hnn
  have h1 : MeasureTheory.Integrable (fun u => (2 * m) * (K u * f u)) μ := hKf.const_mul (2 * m)
  have h12 : MeasureTheory.Integrable (fun u => K u * (f u) ^ 2 - (2 * m) * (K u * f u)) μ := hKf2.sub h1
  have h2 : MeasureTheory.Integrable (fun u => m ^ 2 * K u) μ := hK_int.const_mul (m ^ 2)
  rw [MeasureTheory.integral_add h12 h2,
      MeasureTheory.integral_sub hKf2 h1,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      hK_one] at hnn
  have hm : ∫ u, K u * f u ∂μ = m := rfl
  rw [hm] at hnn
  linarith

/-- 7. Continuous kernel peak witness with explicit left-tail cutoff U0 and error budget B * η. -/
theorem asymptotic_kernel_peak_witness
    (μ : MeasureTheory.Measure ℝ) (K x y : ℝ → ℝ) (U0 M B η : ℝ)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hK_nn : ∀ u, 0 ≤ K u)
    (hK_int : MeasureTheory.Integrable K μ)
    (hK_one : ∫ u, K u ∂μ = 1)
    (hKx : MeasureTheory.Integrable (fun u => K u * x u) μ)
    (hKy : MeasureTheory.Integrable (fun u => K u * y u) μ)
    (hKx2 : MeasureTheory.Integrable (fun u => K u * (x u) ^ 2) μ)
    (hKy2 : MeasureTheory.Integrable (fun u => K u * (y u) ^ 2) μ)
    (hK_tail_int : MeasureTheory.Integrable (fun u => if u < U0 then K u else 0) μ)
    (hK_tail : ∫ u, (if u < U0 then K u else 0) ∂μ ≤ η)
    (hbd_left : ∀ u, u < U0 → (x u) ^ 2 + (y u) ^ 2 ≤ B)
    (havg : M + B * η < (∫ u, K u * x u ∂μ) ^ 2 + (∫ u, K u * y u ∂μ) ^ 2) :
    ∃ u : ℝ, U0 ≤ u ∧ M < (x u) ^ 2 + (y u) ^ 2 := by
  by_contra h
  push Not at h
  have hx := continuous_sq_integral_le μ K x hK_nn hK_int hK_one hKx hKx2
  have hy := continuous_sq_integral_le μ K y hK_nn hK_int hK_one hKy hKy2
  have hpt : ∀ u, K u * (x u) ^ 2 + K u * (y u) ^ 2 ≤
      M * K u + B * (if u < U0 then K u else 0) := by
    intro u
    have hKu := hK_nn u
    by_cases hlt : u < U0
    · simp only [hlt, ↓reduceIte]
      have hbl := hbd_left u hlt
      nlinarith
    · simp only [hlt, ↓reduceIte, mul_zero, add_zero]
      have hge : U0 ≤ u := not_lt.mp hlt
      have hbr := h u hge
      nlinarith
  have hint_le : ∫ u, (K u * (x u) ^ 2 + K u * (y u) ^ 2) ∂μ ≤
      ∫ u, (M * K u + B * (if u < U0 then K u else 0)) ∂μ :=
    MeasureTheory.integral_mono (hKx2.add hKy2)
      ((hK_int.const_mul M).add (hK_tail_int.const_mul B)) hpt
  rw [MeasureTheory.integral_add hKx2 hKy2,
      MeasureTheory.integral_add (hK_int.const_mul M) (hK_tail_int.const_mul B),
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      hK_one] at hint_le
  have hBtail : B * ∫ u, (if u < U0 then K u else 0) ∂μ ≤ B * η :=
    mul_le_mul_of_nonneg_left hK_tail hB
  linarith

/-- 8. Elementary norm bound |exp(i t) - 1| ≤ |t| and integer 2π-periodicity. -/
lemma norm_exp_I_sub_one_le (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (t / 2)
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      have ht : 2 * (t / 2) = t := by ring
      rw [ht] at h2
      nlinarith
    have hsc1 := Real.sin_sq_add_cos_sq t
    have hsin_le : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]

lemma exp_I_sub_int_two_pi (t : ℝ) (n : ℤ) :
    Complex.exp ((((t - (n : ℝ) * (2 * Real.pi) : ℝ)) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
  have hsub : (((t - (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I =
      (t : ℂ) * Complex.I - (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [hsub, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- 9. Arbitrary-late-time recurrence for ANY finite exponential sum (Dirichlet pigeonhole). -/
theorem exp_sum_recurrence {m : ℕ} (c : Fin m → ℂ) (γ : Fin m → ℝ)
    (y0 L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ y : ℝ, y0 + L ≤ y ∧
      ‖(∑ k : Fin m, c k * Complex.exp ((γ k * y : ℝ) * Complex.I)) -
       (∑ k : Fin m, c k * Complex.exp ((γ k * y0 : ℝ) * Complex.I))‖ < ε := by
  set S : ℝ := ∑ k : Fin m, ‖c k‖
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => norm_nonneg _
  obtain ⟨Q0, hQ0⟩ := exists_nat_gt (2 * Real.pi * S / ε)
  set Q : ℕ := max Q0 1
  have hQ_pos : 0 < Q := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hQ_real_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hQ_gt : 2 * Real.pi * S / ε < (Q : ℝ) :=
    lt_of_lt_of_le hQ0 (by exact_mod_cast le_max_left Q0 1)
  have hQ_eps : 2 * Real.pi / (Q : ℝ) * S < ε := by
    have hmul : 2 * Real.pi * S < (Q : ℝ) * ε := (div_lt_iff₀ hε).mp hQ_gt
    have hdiv : 2 * Real.pi * S / (Q : ℝ) < ε := (div_lt_iff₀ hQ_real_pos).mpr (by linarith)
    linarith [show 2 * Real.pi / (Q : ℝ) * S = 2 * Real.pi * S / (Q : ℝ) by ring]
  -- Map j in Fin (Q^m + 1) to box coordinates in (Fin m -> Fin Q)
  let coord : Fin (Q ^ m + 1) → Fin m → Fin Q := fun j k =>
    let f := Int.fract (γ k * ((j : ℕ) * L) / (2 * Real.pi))
    have hf0 : 0 ≤ f := Int.fract_nonneg _
    have hf1 : f < 1 := Int.fract_lt_one _
    have hqf0 : 0 ≤ (Q : ℝ) * f := mul_nonneg hQ_real_pos.le hf0
    have hqf1 : (Q : ℝ) * f < (Q : ℝ) := by nlinarith
    have hfl_nn : 0 ≤ ⌊(Q : ℝ) * f⌋ := Int.floor_nonneg.mpr hqf0
    have hfl_lt : ⌊(Q : ℝ) * f⌋ < (Q : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hqf1)
    ⟨⌊(Q : ℝ) * f⌋.toNat, by omega⟩
  have hcard : Fintype.card (Fin m → Fin Q) < Fintype.card (Fin (Q ^ m + 1)) := by
    simp
  obtain ⟨j1, j2, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt coord hcard
  -- Order the pair so a < b
  have hpair : ∃ a b : Fin (Q ^ m + 1), (a : ℕ) < (b : ℕ) ∧ coord a = coord b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j1, j2, hlt, hEq⟩
    · exact ⟨j2, j1, hgt, hEq.symm⟩
  obtain ⟨a, b, hab, hcab⟩ := hpair
  set d : ℕ := (b : ℕ) - (a : ℕ)
  have hd_ge1 : 1 ≤ d := by omega
  set τ : ℝ := (d : ℝ) * L
  have hτ_ge : L ≤ τ := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
    nlinarith
  refine ⟨y0 + τ, by linarith, ?_⟩
  -- Bound each term by ‖c k‖ * (2π / Q)
  have hterm : ∀ k : Fin m,
      ‖c k * Complex.exp ((γ k * (y0 + τ) : ℝ) * Complex.I) -
       c k * Complex.exp ((γ k * y0 : ℝ) * Complex.I)‖ ≤ ‖c k‖ * (2 * Real.pi / (Q : ℝ)) := by
    intro k
    have hfac : c k * Complex.exp ((γ k * (y0 + τ) : ℝ) * Complex.I) -
        c k * Complex.exp ((γ k * y0 : ℝ) * Complex.I) =
        c k * Complex.exp ((γ k * y0 : ℝ) * Complex.I) *
          (Complex.exp ((γ k * τ : ℝ) * Complex.I) - 1) := by
      have hexp : Complex.exp ((γ k * (y0 + τ) : ℝ) * Complex.I) =
          Complex.exp ((γ k * y0 : ℝ) * Complex.I) * Complex.exp ((γ k * τ : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hfac, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    -- Use equal box coordinates for a and b
    set ua : ℝ := γ k * ((a : ℕ) * L) / (2 * Real.pi)
    set ub : ℝ := γ k * ((b : ℕ) * L) / (2 * Real.pi)
    have hfl_eq : ⌊(Q : ℝ) * Int.fract ua⌋ = ⌊(Q : ℝ) * Int.fract ub⌋ := by
      have hval := congrArg (fun g => (g k).val) hcab
      dsimp only [coord] at hval
      change ⌊(Q : ℝ) * Int.fract ua⌋.toNat = ⌊(Q : ℝ) * Int.fract ub⌋.toNat at hval
      have ha0 : 0 ≤ ⌊(Q : ℝ) * Int.fract ua⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hQ_real_pos.le (Int.fract_nonneg _))
      have hb0 : 0 ≤ ⌊(Q : ℝ) * Int.fract ub⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg hQ_real_pos.le (Int.fract_nonneg _))
      omega
    have ha_lo : (⌊(Q : ℝ) * Int.fract ua⌋ : ℝ) ≤ (Q : ℝ) * Int.fract ua := Int.floor_le _
    have ha_hi : (Q : ℝ) * Int.fract ua < (⌊(Q : ℝ) * Int.fract ua⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hb_lo : (⌊(Q : ℝ) * Int.fract ub⌋ : ℝ) ≤ (Q : ℝ) * Int.fract ub := Int.floor_le _
    have hb_hi : (Q : ℝ) * Int.fract ub < (⌊(Q : ℝ) * Int.fract ub⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rw [hfl_eq] at ha_lo ha_hi
    have hdiff_q : |(Q : ℝ) * (Int.fract ub - Int.fract ua)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hdiff_fr : |Int.fract ub - Int.fract ua| ≤ 1 / (Q : ℝ) := by
      rw [abs_mul, abs_of_pos hQ_real_pos] at hdiff_q
      exact (le_div_iff₀ hQ_real_pos).mpr (by linarith)
    set nk : ℤ := ⌊ub⌋ - ⌊ua⌋
    have hba_real : ((b : ℕ) : ℝ) - ((a : ℕ) : ℝ) = (d : ℝ) := by
      have hnat : (a : ℕ) + d = (b : ℕ) := by omega
      have hcast : ((a : ℕ) : ℝ) + (d : ℝ) = ((b : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hsub_eq : γ k * τ - (nk : ℝ) * (2 * Real.pi) =
        (Int.fract ub - Int.fract ua) * (2 * Real.pi) := by
      have hub : ub = ⌊ub⌋ + Int.fract ub := (Int.floor_add_fract ub).symm
      have hua : ua = ⌊ua⌋ + Int.fract ua := (Int.floor_add_fract ua).symm
      have hdiff_u : ub - ua = γ k * τ / (2 * Real.pi) := by
        dsimp only [ub, ua, τ]
        rw [← sub_div, ← mul_sub, ← sub_mul, hba_real]
      have hnk_cast : (nk : ℝ) = (⌊ub⌋ : ℝ) - (⌊ua⌋ : ℝ) := by
        dsimp only [nk]; push_cast; rfl
      have h1 : γ k * τ / (2 * Real.pi) - (nk : ℝ) = Int.fract ub - Int.fract ua := by
        linarith
      have h2 := congrArg (fun z => z * (2 * Real.pi)) h1
      rw [sub_mul, div_mul_cancel₀ _ hpi_pos.ne'] at h2
      exact h2
    have hnorm_le : ‖Complex.exp ((γ k * τ : ℝ) * Complex.I) - 1‖ ≤ 2 * Real.pi / (Q : ℝ) := by
      rw [← exp_I_sub_int_two_pi (γ k * τ) nk, hsub_eq]
      have h1 := norm_exp_I_sub_one_le ((Int.fract ub - Int.fract ua) * (2 * Real.pi))
      rw [abs_mul, abs_of_pos hpi_pos] at h1
      have h2 : |Int.fract ub - Int.fract ua| * (2 * Real.pi) ≤ 1 / (Q : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hdiff_fr hpi_pos.le
      linarith [show 1 / (Q : ℝ) * (2 * Real.pi) = 2 * Real.pi / (Q : ℝ) by ring]
    exact mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)
  calc ‖(∑ k : Fin m, c k * Complex.exp ((γ k * (y0 + τ) : ℝ) * Complex.I)) -
        (∑ k : Fin m, c k * Complex.exp ((γ k * y0 : ℝ) * Complex.I))‖
      = ‖∑ k : Fin m, (c k * Complex.exp ((γ k * (y0 + τ) : ℝ) * Complex.I) -
          c k * Complex.exp ((γ k * y0 : ℝ) * Complex.I))‖ := by
        rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ k : Fin m, ‖c k * Complex.exp ((γ k * (y0 + τ) : ℝ) * Complex.I) -
          c k * Complex.exp ((γ k * y0 : ℝ) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin m, ‖c k‖ * (2 * Real.pi / (Q : ℝ)) := Finset.sum_le_sum fun k _ => hterm k
    _ = 2 * Real.pi / (Q : ℝ) * S := by
        rw [← Finset.sum_mul, mul_comm]
    _ < ε := hQ_eps

/-- 10. Ball-enclosure algebra for finite rational witness sums. -/
theorem ball_normSq_lower (z : ℂ) (x0 y0 δ : ℝ)
    (hx : |z.re - x0| ≤ δ) (hy : |z.im - y0| ≤ δ) :
    2 * (x0 ^ 2 + y0 ^ 2) - 4 * δ * (|x0| + |y0|) ≤ 2 * Complex.normSq z := by
  have h1 : -(δ * |x0|) ≤ x0 * (z.re - x0) := by
    have ha := abs_le.mp (show |x0 * (z.re - x0)| ≤ |x0| * δ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    linarith
  have h2 : -(δ * |y0|) ≤ y0 * (z.im - y0) := by
    have ha := abs_le.mp (show |y0 * (z.im - y0)| ≤ |y0| * δ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    linarith
  have hexp : Complex.normSq z =
      x0 ^ 2 + y0 ^ 2 + 2 * (x0 * (z.re - x0) + y0 * (z.im - y0)) +
      (z.re - x0) ^ 2 + (z.im - y0) ^ 2 := by
    rw [Complex.normSq_apply]; ring
  nlinarith [sq_nonneg (z.re - x0), sq_nonneg (z.im - y0)]

lemma sum_enclosure_re {ι : Type*} (s : Finset ι) (z : ι → ℂ) (cx err : ι → ℝ)
    (h : ∀ i ∈ s, |(z i).re - cx i| ≤ err i) :
    |(∑ i ∈ s, z i).re - ∑ i ∈ s, cx i| ≤ ∑ i ∈ s, err i := by
  rw [Complex.re_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

lemma sum_enclosure_im {ι : Type*} (s : Finset ι) (z : ι → ℂ) (cy err : ι → ℝ)
    (h : ∀ i ∈ s, |(z i).im - cy i| ≤ err i) :
    |(∑ i ∈ s, z i).im - ∑ i ∈ s, cy i| ≤ ∑ i ∈ s, err i := by
  rw [Complex.im_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

def fejer80Terms : List (ℤ × ℤ × ℤ) := [
  (-157535, 70488, 2),
  (-156927, 80838, 2),
  (549, -180115, 2),
  (220385, 23543, 2),
  (-15776, -154034, 2),
  (28901, 100568, 2),
  (130998, 330422, 2),
  (-797873, -659845, 2),
  (98222, 664424, 2),
  (1442296, 2200009, 2),
  (2438827, -462642, 2),
  (-129521, 101851, 2),
  (-445912, -327834, 2),
  (1015095, 1153922, 2),
  (2545289, -898082, 2),
  (-1990518, 1762380, 2),
  (-753604, 700576, 2),
  (-196130, -575578, 2),
  (328520, 422726, 2),
  (1384322, 780515, 2),
  (1149497, 3260066, 2),
  (2459092, 1483142, 2),
  (-231594, 1903682, 2),
  (1061438, -1010670, 2),
  (-748000, 261973, 2),
  (-2056222, 2148793, 2),
  (2005449, -6235630, 2),
  (4709030, -1399958, 2),
  (3171349, -3311634, 2),
  (1366811, -1055650, 2),
  (-424765, 1470151, 2),
  (-2529496, 5513596, 2),
  (5903344, 5258599, 2),
  (7965461, -1145934, 2),
  (4102372, -3526510, 2),
  (2219793, -542294, 2),
  (4935128, -2668742, 2),
  (18375547, -5282198, 2),
  (8421321, 10210561, 2),
  (7821664, 6328939, 2),
  (2400741, -3829501, 2),
  (12683219, -5601459, 2),
  (33792389, 8104869, 2),
  (30036054, -2459147, 2),
  (14836935, 8965197, 2),
  (40290421, 21779621, 2),
  (217818297, -17219739, 2),
  (116829169, 24700261, 2),
  (27025814, 12681124, 2),
  (12693209, -2686529, 2),
  (63631366, 12719821, 2),
  (22040277, 7293282, 2),
  (13540147, -2922102, 2),
  (3142556, 895199, 2),
  (11263284, 8674876, 2),
  (11740822, 8089340, 2),
  (8518612, 6686669, 2),
  (4808911, -3012454, 2),
  (-424835, 2318356, 2),
  (5861561, 103349, 2),
  (10460280, -930489, 2),
  (5913930, -4450551, 2),
  (-2316921, -3018651, 2),
  (-1926001, 233787, 2),
  (-623029, -1405220, 2),
  (-7609570, -130967, 2),
  (3272171, 3346201, 2),
  (-173055, -3378079, 2),
  (-303280, 2514983, 2),
  (-1251145, 239724, 2),
  (612540, -1199605, 2),
  (-1657574, -4006335, 2),
  (-1882852, -1682766, 2),
  (-2833140, -1209952, 2),
  (155545, -2134320, 2),
  (-547447, 192933, 2),
  (-720913, -198341, 2),
  (-1213606, -969770, 2),
  (-1855587, 87411, 2),
  (1251435, 783807, 2),
  (-134361, -870243, 2),
  (-44829, -427261, 2),
  (107027, 201393, 2),
  (-407447, 200391, 2),
  (-1198241, -1053544, 2),
  (33441, 785472, 2),
  (420238, -321745, 2),
  (-394966, 198994, 2),
  (-48462, 125191, 2),
  (-101284, -80634, 2),
  (-69074, 249255, 2),
  (-203195, 125898, 2),
  (11576, -113346, 2),
  (53500, 18812, 2)
]

def otr80Terms : List (ℤ × ℤ × ℤ) := [
  (-244, 109, 2),
  (-727, 375, 2),
  (5, -1744, 2),
  (3721, 398, 2),
  (-348, -3399, 2),
  (942, 3279, 2),
  (5691, 14354, 2),
  (-49838, -41216, 2),
  (7672, 51899, 2),
  (147631, 225189, 2),
  (256723, -48700, 2),
  (-17151, 13487, 2),
  (-68040, -50023, 2),
  (175900, 199956, 2),
  (557336, -196651, 2),
  (-457715, 405255, 2),
  (-198456, 184492, 2),
  (-56678, -166333, 2),
  (103377, 133022, 2),
  (476438, 268627, 2),
  (454014, 1287619, 2),
  (1038458, 626321, 2),
  (-105759, 869329, 2),
  (523003, -497988, 2),
  (-381624, 133656, 2),
  (-1146614, 1198234, 2),
  (1198160, -3725491, 2),
  (3040791, -904003, 2),
  (2117537, -2211207, 2),
  (960053, -741493, 2),
  (-312279, 1080826, 2),
  (-1942734, 4234619, 2),
  (4828275, 4300946, 2),
  (6760679, -972611, 2),
  (3572737, -3071221, 2),
  (2013232, -491831, 2),
  (4550438, -2460715, 2),
  (17747464, -5101650, 2),
  (8313163, 10079423, 2),
  (7897630, 6390407, 2),
  (2453851, -3914219, 2),
  (13182224, -5821841, 2),
  (35656268, 8551907, 2),
  (31893544, -2611226, 2),
  (15773081, 9530861, 2),
  (42667670, 23064680, 2),
  (225598478, -17834805, 2),
  (122550764, 25909933, 2),
  (28644758, 13440769, 2),
  (13492196, -2855635, 2),
  (67415286, 13476221, 2),
  (23107013, 7646272, 2),
  (14078292, -3038240, 2),
  (3218562, 916851, 2),
  (11333710, 8729118, 2),
  (11432512, 7876917, 2),
  (8094806, 6354004, 2),
  (4473794, -2802526, 2),
  (-381529, 2082035, 2),
  (5150904, 90819, 2),
  (8624925, -767226, 2),
  (4738836, -3566229, 2),
  (-1764535, -2298963, 2),
  (-1419145, 172263, 2),
  (-440138, -992716, 2),
  (-5043368, -86800, 2),
  (2016485, 2062106, 2),
  (-101118, -1973839, 2),
  (-165693, 1374031, 2),
  (-659427, 126349, 2),
  (296225, -580130, 2),
  (-750008, -1812760, 2),
  (-756441, -676056, 2),
  (-1044748, -446181, 2),
  (54853, -752669, 2),
  (-168378, 59340, 2),
  (-212992, -58599, 2),
  (-314402, -251233, 2),
  (-405148, 19085, 2),
  (245147, 153542, 2),
  (-23341, -151180, 2),
  (-6684, -63703, 2),
  (14224, 26764, 2),
  (-46680, 22958, 2),
  (-102673, -90274, 2),
  (2402, 56415, 2),
  (21982, -16830, 2),
  (-17308, 8720, 2),
  (-1660, 4288, 2),
  (-2259, -1798, 2),
  (-1104, 3985, 2),
  (-1408, 872, 2),
  (26, -254, 2),
  (37, 13, 2)
]

def sumFst (L : List (ℤ × ℤ × ℤ)) : ℤ := L.foldl (fun acc t => acc + t.1) 0
def sumSnd (L : List (ℤ × ℤ × ℤ)) : ℤ := L.foldl (fun acc t => acc + t.2.1) 0
def sumThd (L : List (ℤ × ℤ × ℤ)) : ℤ := L.foldl (fun acc t => acc + t.2.2) 0

set_option maxRecDepth 4000 in
theorem fejer80_list_check :
    fejer80Terms.length = 94 ∧
    sumFst fejer80Terms = 721971480 ∧
    sumSnd fejer80Terms = 83797880 ∧
    sumThd fejer80Terms = 188 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4000 in
theorem otr80_list_check :
    otr80Terms.length = 94 ∧
    sumFst otr80Terms = 744415531 ∧
    sumSnd otr80Terms = 89310732 ∧
    sumThd otr80Terms = 188 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Kernel-checked rational lower bound for the certified T=80 Fejer sum at y0=4828817086873. -/
theorem fejer80_cert_bound (Z : ℂ)
    (hre : |Z.re - (sumFst fejer80Terms : ℝ) / 10 ^ 9| ≤ (sumThd fejer80Terms : ℝ) / 10 ^ 9)
    (him : |Z.im - (sumSnd fejer80Terms : ℝ) / 10 ^ 9| ≤ (sumThd fejer80Terms : ℝ) / 10 ^ 9) :
    (1056529 : ℝ) / 1000000 < 2 * Complex.normSq Z := by
  have hc := fejer80_list_check
  rw [hc.2.1, hc.2.2.2] at hre
  rw [hc.2.2.1, hc.2.2.2] at him
  have hlow := ball_normSq_lower Z ((721971480 : ℝ) / 10 ^ 9) ((83797880 : ℝ) / 10 ^ 9)
    ((188 : ℝ) / 10 ^ 9) hre him
  have hnum : (1056529 : ℝ) / 1000000 <
      2 * (((721971480 : ℝ) / 10 ^ 9) ^ 2 + ((83797880 : ℝ) / 10 ^ 9) ^ 2) -
      4 * ((188 : ℝ) / 10 ^ 9) * (|(721971480 : ℝ) / 10 ^ 9| + |(83797880 : ℝ) / 10 ^ 9|) := by
    norm_num
  linarith

/-- Kernel-checked rational lower bound for the certified T=80 Odlyzko-te Riele sum at y0=4828817086873. -/
theorem otr80_cert_bound (Z : ℂ)
    (hre : |Z.re - (sumFst otr80Terms : ℝ) / 10 ^ 9| ≤ (sumThd otr80Terms : ℝ) / 10 ^ 9)
    (him : |Z.im - (sumSnd otr80Terms : ℝ) / 10 ^ 9| ≤ (sumThd otr80Terms : ℝ) / 10 ^ 9) :
    (1124261 : ℝ) / 1000000 < 2 * Complex.normSq Z := by
  have hc := otr80_list_check
  rw [hc.2.1, hc.2.2.2] at hre
  rw [hc.2.2.1, hc.2.2.2] at him
  have hlow := ball_normSq_lower Z ((744415531 : ℝ) / 10 ^ 9) ((89310732 : ℝ) / 10 ^ 9)
    ((188 : ℝ) / 10 ^ 9) hre him
  have hnum : (1124261 : ℝ) / 1000000 <
      2 * (((744415531 : ℝ) / 10 ^ 9) ^ 2 + ((89310732 : ℝ) / 10 ^ 9) ^ 2) -
      4 * ((188 : ℝ) / 10 ^ 9) * (|(744415531 : ℝ) / 10 ^ 9| + |(89310732 : ℝ) / 10 ^ 9|) := by
    norm_num
  linarith

/-- 11. End-to-end conditional disproof assembly:
    Combines recurrence (`exp_sum_recurrence`) + continuous Jensen with tail (`asymptotic_kernel_peak_witness`).
    Given a finite exponential sum exceeding M0 at y0, and the explicit analytic Ingham convergence
    and kernel-tail-decay hypotheses, x(u)^2 + y(u)^2 > M0 occurs for arbitrarily large u >= U0. -/
theorem eventual_exceedance_of_ingham
    {m : ℕ} (c : Fin m → ℂ) (γ : Fin m → ℝ) (y0 M0 B : ℝ)
    (hM0 : 0 ≤ M0) (hB : 0 ≤ B)
    (hwit : M0 < 2 * Complex.normSq (∑ k : Fin m, c k * Complex.exp ((γ k * y0 : ℝ) * Complex.I)))
    (μ : MeasureTheory.Measure ℝ) (K : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) (U0 : ℝ)
    (hK_nn : ∀ Y u, 0 ≤ K Y u)
    (hK_int : ∀ Y, MeasureTheory.Integrable (K Y) μ)
    (hK_one : ∀ Y, ∫ u, K Y u ∂μ = 1)
    (hKx : ∀ Y, MeasureTheory.Integrable (fun u => K Y u * x u) μ)
    (hKy : ∀ Y, MeasureTheory.Integrable (fun u => K Y u * y u) μ)
    (hKx2 : ∀ Y, MeasureTheory.Integrable (fun u => K Y u * (x u) ^ 2) μ)
    (hKy2 : ∀ Y, MeasureTheory.Integrable (fun u => K Y u * (y u) ^ 2) μ)
    (hK_tail_int : ∀ Y, MeasureTheory.Integrable (fun u => if u < U0 then K Y u else 0) μ)
    (hbd_left : ∀ u, u < U0 → (x u) ^ 2 + (y u) ^ 2 ≤ B)
    -- Analytic bridge (Ingham Theorem 1): convolution approaches √2 * h(Y) as Y -> +∞
    (hIngham : ∀ δ > 0, ∃ Y1 : ℝ, ∀ Y ≥ Y1,
      let hY := ∑ k : Fin m, c k * Complex.exp ((γ k * Y : ℝ) * Complex.I)
      |(∫ u, K Y u * x u ∂μ) - Real.sqrt 2 * hY.re| ≤ δ ∧
      |(∫ u, K Y u * y u ∂μ) - Real.sqrt 2 * hY.im| ≤ δ)
    -- Kernel left-tail vanishing as Y -> +∞
    (hTail : ∀ η > 0, ∃ Y2 : ℝ, ∀ Y ≥ Y2,
      ∫ u, (if u < U0 then K Y u else 0) ∂μ ≤ η) :
    ∃ u : ℝ, U0 ≤ u ∧ M0 < (x u) ^ 2 + (y u) ^ 2 := by
  set h0 : ℂ := ∑ k : Fin m, c k * Complex.exp ((γ k * y0 : ℝ) * Complex.I)
  set gap : ℝ := 2 * Complex.normSq h0 - M0
  have hgap_pos : 0 < gap := by linarith
  -- Choose small parameters δ > 0 (for recurrence + Ingham) and η > 0 (for tail)
  set R0 : ℝ := |Real.sqrt 2 * h0.re| + |Real.sqrt 2 * h0.im| + 1
  have hR0_pos : 0 < R0 := by positivity
  set δ : ℝ := min 1 (gap / (16 * R0))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hgap_pos (by positivity))
  set η : ℝ := gap / (4 * (B + 1))
  have hη_pos : 0 < η := div_pos hgap_pos (by positivity)
  obtain ⟨Y1, hY1⟩ := hIngham (δ / 2) (by positivity)
  obtain ⟨Y2, hY2⟩ := hTail η hη_pos
  set L : ℝ := max 1 (max Y1 Y2 - y0)
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  -- Recurrence tolerance ε = δ / (2 * √2) so √2 * ‖hY - h0‖ < δ / 2
  set ε : ℝ := δ / (2 * Real.sqrt 2)
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  obtain ⟨Y, hY_ge, hY_rec⟩ := exp_sum_recurrence c γ y0 L ε hL_pos hε_pos
  have hY_ge1 : Y1 ≤ Y := by
    have : max Y1 Y2 - y0 ≤ L := le_max_right _ _
    linarith [le_max_left Y1 Y2]
  have hY_ge2 : Y2 ≤ Y := by
    have : max Y1 Y2 - y0 ≤ L := le_max_right _ _
    linarith [le_max_right Y1 Y2]
  obtain ⟨hIx, hIy⟩ := hY1 Y hY_ge1
  have hT := hY2 Y hY_ge2
  set hY : ℂ := ∑ k : Fin m, c k * Complex.exp ((γ k * Y : ℝ) * Complex.I)
  have hre_rec : |Real.sqrt 2 * hY.re - Real.sqrt 2 * h0.re| ≤ δ / 2 := by
    have h1 : |hY.re - h0.re| ≤ ‖hY - h0‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (hY - h0)
    have h2 : Real.sqrt 2 * |hY.re - h0.re| ≤ Real.sqrt 2 * ε :=
      mul_le_mul_of_nonneg_left (h1.trans hY_rec.le) (Real.sqrt_nonneg 2)
    have h3 : Real.sqrt 2 * ε = δ / 2 := by
      dsimp only [ε]
      have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    linarith
  have him_rec : |Real.sqrt 2 * hY.im - Real.sqrt 2 * h0.im| ≤ δ / 2 := by
    have h1 : |hY.im - h0.im| ≤ ‖hY - h0‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (hY - h0)
    have h2 : Real.sqrt 2 * |hY.im - h0.im| ≤ Real.sqrt 2 * ε :=
      mul_le_mul_of_nonneg_left (h1.trans hY_rec.le) (Real.sqrt_nonneg 2)
    have h3 : Real.sqrt 2 * ε = δ / 2 := by
      dsimp only [ε]
      have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp
    rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    linarith
  have hdx : |(∫ u, K Y u * x u ∂μ) - Real.sqrt 2 * h0.re| ≤ δ := by
    have := abs_add_le ((∫ u, K Y u * x u ∂μ) - Real.sqrt 2 * hY.re)
      (Real.sqrt 2 * hY.re - Real.sqrt 2 * h0.re)
    have hlin : (∫ u, K Y u * x u ∂μ) - Real.sqrt 2 * h0.re =
        ((∫ u, K Y u * x u ∂μ) - Real.sqrt 2 * hY.re) +
        (Real.sqrt 2 * hY.re - Real.sqrt 2 * h0.re) := by ring
    rw [hlin]; linarith
  have hdy : |(∫ u, K Y u * y u ∂μ) - Real.sqrt 2 * h0.im| ≤ δ := by
    have := abs_add_le ((∫ u, K Y u * y u ∂μ) - Real.sqrt 2 * hY.im)
      (Real.sqrt 2 * hY.im - Real.sqrt 2 * h0.im)
    have hlin : (∫ u, K Y u * y u ∂μ) - Real.sqrt 2 * h0.im =
        ((∫ u, K Y u * y u ∂μ) - Real.sqrt 2 * hY.im) +
        (Real.sqrt 2 * hY.im - Real.sqrt 2 * h0.im) := by ring
    rw [hlin]; linarith
  -- Lower bound (∫ K Y x)^2 + (∫ K Y y)^2
  set ax : ℝ := Real.sqrt 2 * h0.re
  set ay : ℝ := Real.sqrt 2 * h0.im
  have hsq_eq : ax ^ 2 + ay ^ 2 = 2 * Complex.normSq h0 := by
    dsimp only [ax, ay]
    rw [Complex.normSq_apply, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hlow_xy : ax ^ 2 + ay ^ 2 - 2 * δ * (|ax| + |ay|) ≤
      (∫ u, K Y u * x u ∂μ) ^ 2 + (∫ u, K Y u * y u ∂μ) ^ 2 := by
    have hbx := ball_normSq_lower ⟨∫ u, K Y u * x u ∂μ, ∫ u, K Y u * y u ∂μ⟩ ax ay δ hdx hdy
    rw [Complex.normSq_apply] at hbx
    dsimp only at hbx
    linarith
  have hδ_bound : 2 * δ * (|ax| + |ay|) ≤ gap / 4 := by
    have hδ1 : δ ≤ gap / (16 * R0) := min_le_right _ _
    have hR : |ax| + |ay| ≤ R0 := by dsimp only [R0, ax, ay]; linarith
    have hmul : δ * (|ax| + |ay|) ≤ (gap / (16 * R0)) * R0 :=
      mul_le_mul hδ1 hR (by positivity) (by positivity)
    have hsimp : (gap / (16 * R0)) * R0 = gap / 16 := by
      have hne : R0 ≠ 0 := ne_of_gt hR0_pos
      field_simp
    linarith
  have hBη_bound : B * η ≤ gap / 4 := by
    have h1 : B / (B + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h2 : B * η = (B / (B + 1)) * (gap / 4) := by
      dsimp only [η]; have hB1 : B + 1 ≠ 0 := by linarith
      field_simp
    nlinarith
  have havg : M0 + B * η < (∫ u, K Y u * x u ∂μ) ^ 2 + (∫ u, K Y u * y u ∂μ) ^ 2 := by
    linarith
  exact asymptotic_kernel_peak_witness μ (K Y) x y U0 M0 B η hM0 hB
    (hK_nn Y) (hK_int Y) (hK_one Y) (hKx Y) (hKy Y) (hKx2 Y) (hKy2 Y)
    (hK_tail_int Y) hT hbd_left havg

#print axioms parseval_complex
#print axioms dyadic_mertens_of_Q_bound
#print axioms dyadic_cubic_of_Q_bound
#print axioms kernel_peak_witness
#print axioms witness_23
#print axioms continuous_sq_integral_le
#print axioms asymptotic_kernel_peak_witness
#print axioms exp_sum_recurrence
#print axioms fejer80_cert_bound
#print axioms otr80_cert_bound
#print axioms eventual_exceedance_of_ingham

end
end Mod9Energy
