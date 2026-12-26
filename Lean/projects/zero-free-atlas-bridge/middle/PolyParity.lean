import LayerBalance

open Finset PrimePairSwap LayerBalance

namespace PolyParity

noncomputable section

/-- Polynomial P_X(z) = ∑_{k ≤ X} L_k(X) z^k where L_k(X) = Tlayer χ X k. -/
def Ppoly (χ : QuadChar) (X : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (X + 1), Tlayer χ X k * z ^ k

/-- Even and odd prime-count layer sums E(X) and O(X). -/
def EvenSum (χ : QuadChar) (X : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (X + 1)).filter Even, Tlayer χ X k

def OddSum (χ : QuadChar) (X : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ Even k), Tlayer χ X k

/-- Masked character χ̃(n) = 1_{gcd(n,6)=1} χ(n). -/
def chiMask (χ : QuadChar) (n : ℕ) : ℝ :=
  if Nat.Coprime n 6 then (χ.val n : ℝ) else 0

/-- Squarefree character function f_-(n) = 1_{gcd(n,6)=1} μ²(n) χ(n) and f_+(n) = 1_{gcd(n,6)=1} μ(n) χ(n). -/
def fMinus (χ : QuadChar) (n : ℕ) : ℝ :=
  if Squarefree n then chiMask χ n else 0

def fPlus (χ : QuadChar) (n : ℕ) : ℝ :=
  term χ n

lemma chiMask_mul (χ : QuadChar) (a b : ℕ) :
    chiMask χ (a * b) = chiMask χ a * chiMask χ b := by
  unfold chiMask
  by_cases ha : Nat.Coprime a 6
  · by_cases hb : Nat.Coprime b 6
    · have hab : Nat.Coprime (a * b) 6 := ha.mul_left hb
      rw [ite_eq_left hab, ite_eq_left ha, ite_eq_left hb, χ.map_mul]; push_cast; rfl
    · have hnab : ¬ Nat.Coprime (a * b) 6 := fun h => hb (Nat.coprime_mul_iff_left.mp h).2
      rw [ite_eq_right hnab, ite_eq_right hb, mul_zero]
  · have hnab : ¬ Nat.Coprime (a * b) 6 := fun h => ha (Nat.coprime_mul_iff_left.mp h).1
    rw [ite_eq_right hnab, ite_eq_right ha, zero_mul]

/-- 1. Exact polynomial evaluations at z = 1 and z = -1 and parity split. -/
theorem Ppoly_one (χ : QuadChar) (X : ℕ) :
    Ppoly χ X 1 = Vchi χ X := by
  unfold Ppoly
  simp only [one_pow, mul_one]
  exact (Vchi_eq_sum_layers χ X).symm

theorem Ppoly_neg_one_eq_sum_fMinus (χ : QuadChar) (X : ℕ) :
    Ppoly χ X (-1) = ∑ n ∈ Finset.Ioc (X / 2) X, fMinus χ n := by
  have h1 : Ppoly χ X (-1) = ∑ k ∈ Finset.range (X + 1), Clayer χ X k := by
    unfold Ppoly
    apply Finset.sum_congr rfl
    intro k _
    rw [Tlayer_eq_signed_Clayer]
    have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination Clayer χ X k * hsq
  rw [h1]
  have h2 : ∑ k ∈ Finset.range (X + 1), Clayer χ X k =
      ∑ n ∈ liveSet χ X, (χ.val n : ℝ) :=
    (sum_liveSet_eq_sum_layers χ X (fun n => (χ.val n : ℝ))).symm
  rw [h2]
  unfold liveSet
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  unfold fMinus chiMask isLive
  by_cases hsq : Squarefree n
  · by_cases hcop : Nat.Coprime n 6
    · by_cases hnz : χ.val n ≠ 0
      · simp [hsq, hnz]
      · have hz : χ.val n = 0 := not_not.mp hnz
        simp [hsq, hz]
    · simp [hsq, hcop]
  · simp [hsq]

theorem parity_split (χ : QuadChar) (X : ℕ) :
    Ppoly χ X 1 = EvenSum χ X + OddSum χ X ∧
    Ppoly χ X (-1) = EvenSum χ X - OddSum χ X ∧
    Ppoly χ X 1 + Ppoly χ X (-1) = 2 * EvenSum χ X ∧
    Ppoly χ X 1 - Ppoly χ X (-1) = 2 * OddSum χ X := by
  have h1 : Ppoly χ X 1 = EvenSum χ X + OddSum χ X := by
    unfold Ppoly EvenSum OddSum
    simp only [one_pow, mul_one]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range (X + 1)) Even (Tlayer χ X)).symm
  have h2 : Ppoly χ X (-1) = EvenSum χ X - OddSum χ X := by
    unfold Ppoly EvenSum OddSum
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (X + 1)) Even
      (fun k => Tlayer χ X k * (-1 : ℝ) ^ k)]
    have hev : ∑ k ∈ (Finset.range (X + 1)).filter Even, Tlayer χ X k * (-1 : ℝ) ^ k =
        ∑ k ∈ (Finset.range (X + 1)).filter Even, Tlayer χ X k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [hk.2.neg_one_pow, mul_one]
    have hodd : ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ Even k), Tlayer χ X k * (-1 : ℝ) ^ k =
        -(∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ Even k), Tlayer χ X k) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      have ho : Odd k := Nat.not_even_iff_odd.mp hk.2
      rw [ho.neg_one_pow]; ring
    rw [hev, hodd]; ring
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- 2. Elementary unconditional square-root envelope |P_X(-1)| ≤ T * ⌊√X⌋ ≤ 2 T ⌊√X⌋. -/
lemma periodic_zero_sum_block {f : ℕ → ℝ} {T : ℕ}
    (hper : ∀ n, f (n + T) = f n) (hsum : ∑ r ∈ Finset.range T, f r = 0) (a : ℕ) :
    ∑ m ∈ Finset.Ioc a (a + T), f m = 0 := by
  induction a with
  | zero =>
    have hIoc : Finset.Ioc 0 T = (Finset.range T).image (· + 1) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩; omega
    rw [zero_add, hIoc, Finset.sum_image (by intro x _ y _ h; dsimp at h; omega)]
    cases T with
    | zero => simp
    | succ t =>
      rw [Finset.sum_range_succ, ← hsum, Finset.sum_range_succ']
      have hp0 : f (t + 1) = f 0 := by simpa using hper 0
      linarith
  | succ a ih =>
    have hstep : ∑ m ∈ Finset.Ioc (a + 1) (a + 1 + T), f m + f (a + 1) =
        ∑ m ∈ Finset.Ioc a (a + T), f m + f (a + 1 + T) := by
      have h1 : insert (a + 1) (Finset.Ioc (a + 1) (a + 1 + T)) = Finset.Ioc a (a + 1 + T) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
      have h2 : insert (a + 1 + T) (Finset.Ioc a (a + T)) = Finset.Ioc a (a + 1 + T) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
      have hn1 : a + 1 ∉ Finset.Ioc (a + 1) (a + 1 + T) := by simp
      have hn2 : a + 1 + T ∉ Finset.Ioc a (a + T) := by simp
      have hs1 := Finset.sum_insert (f := f) hn1
      have hs2 := Finset.sum_insert (f := f) hn2
      rw [h1] at hs1; rw [h2] at hs2
      linarith
    have hp : f (a + 1 + T) = f (a + 1) := hper (a + 1)
    linarith

lemma periodic_zero_sum_Ioc {f : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hper : ∀ n, f (n + T) = f n) (hsum : ∑ r ∈ Finset.range T, f r = 0)
    (hbd : ∀ n, |f n| ≤ 1) (a b : ℕ) :
    |∑ m ∈ Finset.Ioc a b, f m| ≤ (T : ℝ) := by
  have hgen : ∀ k a b : ℕ, b - a = k → |∑ m ∈ Finset.Ioc a b, f m| ≤ (T : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b hba
      by_cases hlt : k < T
      · calc |∑ m ∈ Finset.Ioc a b, f m|
            ≤ ∑ m ∈ Finset.Ioc a b, |f m| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ Finset.Ioc a b, (1 : ℝ) := Finset.sum_le_sum fun m _ => hbd m
          _ = ((Finset.Ioc a b).card : ℝ) := by simp
          _ ≤ (T : ℝ) := by
              rw [Nat.card_Ioc]
              exact_mod_cast (show b - a ≤ T by omega)
      · have hdisj : Disjoint (Finset.Ioc a (a + T)) (Finset.Ioc (a + T) b) := by
          rw [Finset.disjoint_left]
          intro m h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
        have hunion : Finset.Ioc a (a + T) ∪ Finset.Ioc (a + T) b = Finset.Ioc a b := by
          ext m; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
        rw [← hunion, Finset.sum_union hdisj, periodic_zero_sum_block hper hsum a, zero_add]
        exact ih (b - (a + T)) (by omega) (a + T) b rfl
  exact hgen (b - a) a b rfl

/-- Exact squarefree Möbius sieve identity: for 1 ≤ n ≤ X,
    [Squarefree n] = ∑_{1 ≤ d ≤ √X, d^2 ∣ n} μ(d). -/
lemma sqfree_ind_eq_sum_moebius (X n : ℕ) (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    (if Squarefree n then (1 : ℝ) else 0) =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
        if d * d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  let s : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hn0 : n ≠ 0 := by omega
  have hs0 : s ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hsf_val : ∀ p : ℕ, s.factorization p = n.factorization p / 2 := by
    intro p
    dsimp only [s]
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Nat.factorization_pow,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hpm : p ∈ n.primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [(Nat.prime_of_mem_primeFactors hpm).factorization_self, mul_one]
      · intro q hq hqp
        rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply, ite_eq_right hqp, mul_zero]
      · intro hnot; exact absurd hpm hnot
    · have hnf0 : n.factorization p = 0 := by
        by_contra hne
        have hp_prime : Nat.Prime p := by
          by_contra hnp
          exact hne (Nat.factorization_eq_zero_of_not_prime n hnp)
        exact hpm (Nat.mem_primeFactors.mpr ⟨hp_prime, Nat.dvd_of_factorization_pos hne, hn0⟩)
      rw [hnf0, Nat.zero_div]
      apply Finset.sum_eq_zero
      intro q hq
      have hqp : q ≠ p := fun h => hpm (h ▸ hq)
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply, ite_eq_right hqp, mul_zero]
  have hds : ∀ d : ℕ, d * d ∣ n ↔ d ∣ s := by
    intro d
    by_cases hd0 : d = 0
    · subst hd0; simp [hn0, hs0]
    · rw [← sq, ← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hn0,
          ← Nat.factorization_le_iff_dvd hd0 hs0]
      constructor
      · intro h p
        have hp_le := h p
        simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hp_le
        rw [hsf_val p]; omega
      · intro h p
        have hp_le := h p
        simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [hsf_val p] at hp_le; omega
  have hfilt : (Finset.Icc 1 (Nat.sqrt X)).filter (fun d => d * d ∣ n) = s.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      exact ⟨(hds d).mp hd, hs0⟩
    · rintro ⟨hd, _⟩
      have hd2 : d * d ∣ n := (hds d).mpr hd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hs0)
      have hd2_le : d * d ≤ X := (Nat.le_of_dvd (by omega) hd2).trans hnX
      exact ⟨⟨hd_pos, Nat.le_sqrt.mpr hd2_le⟩, hd2⟩
  rw [← Finset.sum_filter, hfilt]
  have hmob : (∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℝ)) = if s = 1 then 1 else 0 := by
    have hz : ∑ d ∈ s.divisors, ArithmeticFunction.moebius d = if s = 1 then 1 else 0 := by
      have h2 := congrArg (fun f : ArithmeticFunction ℤ => f s) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) b)] at h2
      have hsimp : ∑ x ∈ s.divisors, ArithmeticFunction.moebius x * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) (s / x) =
          ∑ x ∈ s.divisors, ArithmeticFunction.moebius x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx0 : s / x ≠ 0 := by
          have hd := Nat.dvd_of_mem_divisors hx
          intro hz0
          have hm := Nat.mul_div_cancel' hd
          rw [hz0, mul_zero] at hm
          exact hs0 hm.symm
        simp [ArithmeticFunction.zeta_apply, hx0]
      rw [hsimp, ArithmeticFunction.one_apply] at h2
      exact h2
    have hcast := congrArg (Int.cast : ℤ → ℝ) hz
    simpa using hcast
  rw [hmob]
  have hsq_iff : Squarefree n ↔ s = 1 := by
    constructor
    · intro hsq
      have h1 : s * s ∣ n := (hds s).mpr dvd_rfl
      exact Nat.isUnit_iff.mp (hsq s h1)
    · intro hs1 d hd
      have hdv : d ∣ 1 := hs1 ▸ (hds d).mp hd
      exact isUnit_of_dvd_one hdv
  by_cases hsq : Squarefree n
  · simp [hsq, hsq_iff.mp hsq]
  · simp [hsq, mt hsq_iff.mpr hsq]

theorem Ppoly_neg_one_sqrt_bound (χ : QuadChar) (T : ℕ) (hT : 1 ≤ T)
    (hper : ∀ n, chiMask χ (n + T) = chiMask χ n)
    (hsum : ∑ r ∈ Finset.range T, chiMask χ r = 0) (X : ℕ) :
    |Ppoly χ X (-1)| ≤ (T : ℝ) * (Nat.sqrt X : ℝ) ∧
    |Ppoly χ X (-1)| ≤ 2 * (T : ℝ) * (Nat.sqrt X : ℝ) := by
  have hmask_bd : ∀ n, |chiMask χ n| ≤ 1 := by
    intro n; unfold chiMask; split_ifs
    · rcases χ.val_cases n with h | h | h <;> simp [h]
    · norm_num
  rw [Ppoly_neg_one_eq_sum_fMinus]
  have hrew : ∑ n ∈ Finset.Ioc (X / 2) X, fMinus χ n =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
        (ArithmeticFunction.moebius d : ℝ) * chiMask χ (d * d) *
          ∑ m ∈ Finset.Ioc ((X / 2) / (d * d)) (X / (d * d)), chiMask χ m := by
    have hstep1 : ∑ n ∈ Finset.Ioc (X / 2) X, fMinus χ n =
        ∑ n ∈ Finset.Ioc (X / 2) X,
          ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
            if d * d ∣ n then (ArithmeticFunction.moebius d : ℝ) * chiMask χ n else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mem_Ioc] at hn
      unfold fMinus
      have hs := sqfree_ind_eq_sum_moebius X n (by omega) hn.2
      have hmul : (if Squarefree n then chiMask χ n else 0) =
          (if Squarefree n then (1 : ℝ) else 0) * chiMask χ n := by split_ifs <;> ring
      rw [hmul, hs, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d _; split_ifs <;> ring
    rw [hstep1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hd2_pos : 0 < d * d := Nat.mul_pos (by omega) (by omega)
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun n => n / (d * d)) (fun m => d * d * m) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      rcases hn with ⟨⟨hlo, hhi⟩, ⟨m, rfl⟩⟩
      rw [Nat.mul_div_cancel_left m hd2_pos]
      exact ⟨(Nat.div_lt_iff_lt_mul hd2_pos).mpr (by linarith),
             (Nat.le_div_iff_mul_le hd2_pos).mpr (by linarith)⟩
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hm ⊢
      exact ⟨⟨(Nat.div_lt_iff_lt_mul hd2_pos).mp hm.1 |> fun h => by linarith,
              (Nat.le_div_iff_mul_le hd2_pos).mp hm.2 |> fun h => by linarith⟩,
             ⟨m, rfl⟩⟩
    · intro n hn
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    · intro m _
      exact Nat.mul_div_cancel_left m hd2_pos
    · intro n hn
      rcases (Finset.mem_filter.mp hn).2 with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m hd2_pos, chiMask_mul]; ring
  rw [hrew]
  have hbound : |∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
        (ArithmeticFunction.moebius d : ℝ) * chiMask χ (d * d) *
          ∑ m ∈ Finset.Ioc ((X / 2) / (d * d)) (X / (d * d)), chiMask χ m| ≤
      (T : ℝ) * (Nat.sqrt X : ℝ) := by
    calc |∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          (ArithmeticFunction.moebius d : ℝ) * chiMask χ (d * d) *
            ∑ m ∈ Finset.Ioc ((X / 2) / (d * d)) (X / (d * d)), chiMask χ m|
        ≤ ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          |(ArithmeticFunction.moebius d : ℝ) * chiMask χ (d * d) *
            ∑ m ∈ Finset.Ioc ((X / 2) / (d * d)) (X / (d * d)), chiMask χ m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 (Nat.sqrt X), (T : ℝ) := by
          apply Finset.sum_le_sum; intro d _
          rw [abs_mul, abs_mul]
          have hmob_le : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            have hz : |ArithmeticFunction.moebius d| ≤ 1 := by
              by_cases hsq : Squarefree d
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
                rcases Nat.even_or_odd (ArithmeticFunction.cardFactors d) with ⟨k, hk⟩ | ⟨k, hk⟩
                · rw [hk]; simp
                · rw [hk]; simp [pow_succ]
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
            exact_mod_cast hz
          have hcm_le := hmask_bd (d * d)
          have hper_le := periodic_zero_sum_Ioc hT hper hsum hmask_bd
            ((X / 2) / (d * d)) (X / (d * d))
          have h12 : |(ArithmeticFunction.moebius d : ℝ)| * |chiMask χ (d * d)| ≤ 1 := by
            nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ), abs_nonneg (chiMask χ (d * d))]
          calc |(ArithmeticFunction.moebius d : ℝ)| * |chiMask χ (d * d)| *
                |∑ m ∈ Finset.Ioc ((X / 2) / (d * d)) (X / (d * d)), chiMask χ m|
              ≤ 1 * (T : ℝ) := mul_le_mul h12 hper_le (abs_nonneg _) zero_le_one
            _ = (T : ℝ) := one_mul _
      _ = (T : ℝ) * (Nat.sqrt X : ℝ) := by simp [mul_comm]
  exact ⟨hbound, by nlinarith [show (0 : ℝ) ≤ (T : ℝ) * (Nat.sqrt X : ℝ) by positivity]⟩

/-- 3. Exact pointwise Dirichlet convolution: (f_- * f_+)(n) = [n = r^2] μ(r) χ̃(n). -/
def sqfreeAF : ArithmeticFunction ℤ where
  toFun n := if Squarefree n then 1 else 0
  map_zero' := by simp

def sqMoebiusAF : ArithmeticFunction ℤ where
  toFun n := if n ≠ 0 ∧ Nat.sqrt n * Nat.sqrt n = n then ArithmeticFunction.moebius (Nat.sqrt n) else 0
  map_zero' := by simp

lemma sqfreeAF_isMul : sqfreeAF.IsMultiplicative := by
  constructor
  · simp [sqfreeAF]
  · intro m n hcop
    change (if Squarefree (m * n) then (1 : ℤ) else 0) =
      (if Squarefree m then 1 else 0) * (if Squarefree n then 1 else 0)
    simp only [Nat.squarefree_mul hcop]
    by_cases hm : Squarefree m <;> by_cases hn : Squarefree n <;> simp [hm, hn]

lemma sqMoebiusAF_isMul : sqMoebiusAF.IsMultiplicative := by
  constructor
  · simp [sqMoebiusAF]
  · intro m n hcop
    change (if m * n ≠ 0 ∧ Nat.sqrt (m * n) * Nat.sqrt (m * n) = m * n then
        ArithmeticFunction.moebius (Nat.sqrt (m * n)) else 0) =
      (if m ≠ 0 ∧ Nat.sqrt m * Nat.sqrt m = m then ArithmeticFunction.moebius (Nat.sqrt m) else 0) *
      (if n ≠ 0 ∧ Nat.sqrt n * Nat.sqrt n = n then ArithmeticFunction.moebius (Nat.sqrt n) else 0)
    by_cases hm0 : m = 0
    · subst hm0; simp
    by_cases hn0 : n = 0
    · subst hn0; simp
    have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
    by_cases hsm : Nat.sqrt m * Nat.sqrt m = m
    · by_cases hsn : Nat.sqrt n * Nat.sqrt n = n
      · have hprod_sq : (Nat.sqrt m * Nat.sqrt n) * (Nat.sqrt m * Nat.sqrt n) = m * n := by
          calc (Nat.sqrt m * Nat.sqrt n) * (Nat.sqrt m * Nat.sqrt n)
              = (Nat.sqrt m * Nat.sqrt m) * (Nat.sqrt n * Nat.sqrt n) := by ring
            _ = m * n := by rw [hsm, hsn]
        have hsmn : Nat.sqrt (m * n) = Nat.sqrt m * Nat.sqrt n := by
          rw [← hprod_sq, Nat.sqrt_eq]
        have hsqmn : Nat.sqrt (m * n) * Nat.sqrt (m * n) = m * n := by rw [hsmn, hprod_sq]
        have hcop_sq : Nat.Coprime (Nat.sqrt m) (Nat.sqrt n) :=
          (hcop.coprime_dvd_left ⟨Nat.sqrt m, hsm.symm⟩).coprime_dvd_right ⟨Nat.sqrt n, hsn.symm⟩
        rw [ite_eq_left ⟨hmn0, hsqmn⟩, ite_eq_left ⟨hm0, hsm⟩, ite_eq_left ⟨hn0, hsn⟩, hsmn]
        exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_sq
      · have hnsq : ¬ (m * n ≠ 0 ∧ Nat.sqrt (m * n) * Nat.sqrt (m * n) = m * n) := by
          rintro ⟨_, hsqmn⟩
          have hd_m : Nat.sqrt m ∣ Nat.sqrt (m * n) := by
            have h1 : Nat.sqrt m ^ 2 ∣ Nat.sqrt (m * n) ^ 2 := by
              rw [sq, sq, hsm, hsqmn]; exact dvd_mul_right m n
            exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h1
          rcases hd_m with ⟨k, hk⟩
          have hkn : k * k = n := by
            have h1 : (Nat.sqrt m * k) * (Nat.sqrt m * k) = m * n := hk ▸ hsqmn
            have h2 : m * (k * k) = m * n := by
              calc m * (k * k) = (Nat.sqrt m * Nat.sqrt m) * (k * k) := by rw [hsm]
                _ = (Nat.sqrt m * k) * (Nat.sqrt m * k) := by ring
                _ = m * n := h1
            exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) h2
          have hkn_sq : Nat.sqrt n = k := by rw [← hkn, Nat.sqrt_eq]
          exact hsn (hkn_sq.symm ▸ hkn)
        rw [ite_eq_right hnsq, ite_eq_left ⟨hm0, hsm⟩, ite_eq_right (fun h => hsn h.2), mul_zero]
    · have hnsq : ¬ (m * n ≠ 0 ∧ Nat.sqrt (m * n) * Nat.sqrt (m * n) = m * n) := by
        rintro ⟨_, hsqmn⟩
        set r := Nat.sqrt (m * n)
        have hr0 : r ≠ 0 := by intro hz; rw [hz, zero_mul] at hsqmn; exact hmn0 hsqmn.symm
        have hsq_m : (Nat.gcd m r) * (Nat.gcd m r) = m := by
          have hg0 : Nat.gcd m r ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left r (Nat.pos_of_ne_zero hm0))
          have hfac : ∀ p : ℕ, (Nat.gcd m r * Nat.gcd m r).factorization p = m.factorization p := by
            intro p
            rw [Nat.factorization_mul hg0 hg0, Finsupp.coe_add, Pi.add_apply,
              Nat.factorization_gcd hm0 hr0, Finsupp.inf_apply]
            have hmnf := congrArg (fun z => z.factorization p) hsqmn
            rw [Nat.factorization_mul hr0 hr0, Nat.factorization_mul hm0 hn0,
              Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply] at hmnf
            by_cases hmp : m.factorization p = 0
            · simp [hmp]
            · have hnp : n.factorization p = 0 := by
                have hdp : p ∣ m := Nat.dvd_of_factorization_pos hmp
                have hp_pr : Nat.Prime p := by
                  by_contra hnp'; exact hmp (Nat.factorization_eq_zero_of_not_prime m hnp')
                exact Nat.factorization_eq_zero_of_not_dvd fun hdn =>
                  hp_pr.not_isUnit (isUnit_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdp hdn))
              rw [hnp, add_zero] at hmnf
              have hle : r.factorization p ≤ m.factorization p := by omega
              rw [min_eq_right hle]; omega
          exact Nat.eq_of_factorization_eq (Nat.mul_ne_zero hg0 hg0) hm0 hfac
        have hm_eq : Nat.sqrt m = Nat.gcd m r := by conv_lhs => rw [← hsq_m]; exact Nat.sqrt_eq _
        exact hsm (hm_eq.symm ▸ hsq_m)
      rw [ite_eq_right hnsq, ite_eq_right (fun h => hsm h.2), zero_mul]

lemma sqfreeAF_mul_moebius_eq :
    sqfreeAF * ArithmeticFunction.moebius = sqMoebiusAF := by
  have hm1 : (sqfreeAF * ArithmeticFunction.moebius).IsMultiplicative :=
    sqfreeAF_isMul.mul ArithmeticFunction.isMultiplicative_moebius
  exact (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    (sqfreeAF * ArithmeticFunction.moebius) hm1 sqMoebiusAF sqMoebiusAF_isMul).mpr fun p k hp => by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b => sqfreeAF a * ArithmeticFunction.moebius b)]
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    cases k with
    | zero => simp [sqfreeAF, sqMoebiusAF]
    | succ k =>
      cases k with
      | zero =>
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Function.Embedding.coeFn_mk, Nat.div_one, Nat.div_self hp.pos]
        have hnsq : ¬ Nat.sqrt p * Nat.sqrt p = p := by
          intro h
          have hd : Nat.sqrt p ∣ p := ⟨Nat.sqrt p, h.symm⟩
          rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h2
          · rw [h1] at h; linarith [hp.two_le]
          · rw [h2] at h; nlinarith [hp.two_le]
        simp [sqfreeAF, sqMoebiusAF, hp.ne_zero, hnsq, hp.squarefree,
          ArithmeticFunction.moebius_apply_prime hp]
      | succ k =>
        cases k with
        | zero =>
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
            Function.Embedding.coeFn_mk, Nat.div_one, Nat.div_self (pow_pos hp.pos 2)]
          have hdiv1 : p ^ 2 / p = p := by rw [sq, Nat.mul_div_cancel _ hp.pos]
          have hnsq2 : ¬ Squarefree (p ^ 2) := fun h => hp.not_isUnit (h p (by rw [sq]))
          have hsqp2 : Nat.sqrt (p ^ 2) = p := by rw [sq, Nat.sqrt_eq]
          have hpp : p * p = p ^ 2 := (sq p).symm
          simp [sqfreeAF, sqMoebiusAF, hdiv1, hnsq2, hp.squarefree, hp.ne_zero, hsqp2, hpp,
            ArithmeticFunction.moebius_apply_prime hp,
            ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq2]
        | succ k =>
          have hlhs : ∑ x ∈ Finset.range (k + 4),
              sqfreeAF (p ^ x) * ArithmeticFunction.moebius (p ^ (k + 3) / p ^ x) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            rw [Finset.mem_range] at hx
            by_cases hx2 : x ≤ 1
            · have hge2 : 2 ≤ k + 3 - x := by omega
              have hdiv : p ^ (k + 3) / p ^ x = p ^ (k + 3 - x) := Nat.pow_div (by omega) hp.pos
              have hnsq : ¬ Squarefree (p ^ (k + 3 - x)) := by
                intro h
                have h2 : p * p ∣ p ^ (k + 3 - x) := by rw [← sq]; exact pow_dvd_pow p hge2
                exact hp.not_isUnit (h p h2)
              rw [hdiv, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, mul_zero]
            · have hnsq : ¬ Squarefree (p ^ x) := by
                intro h
                have h2 : p * p ∣ p ^ x := by rw [← sq]; exact pow_dvd_pow p (by omega)
                exact hp.not_isUnit (h p h2)
              simp [sqfreeAF, hnsq]
          have hrhs : sqMoebiusAF (p ^ (k + 3)) = 0 := by
            unfold sqMoebiusAF
            simp only [ArithmeticFunction.coe_mk]
            split_ifs with h
            · by_cases hev : Even (k + 3)
              · rcases hev with ⟨m, hm⟩
                have hm2 : 2 ≤ m := by omega
                have hsqrt : Nat.sqrt (p ^ (k + 3)) = p ^ m := by
                  rw [show p ^ (k + 3) = p ^ m * p ^ m by rw [← pow_add, hm], Nat.sqrt_eq]
                have hnsq : ¬ Squarefree (p ^ m) := by
                  intro hs
                  have h2 : p * p ∣ p ^ m := by rw [← sq]; exact pow_dvd_pow p hm2
                  exact hp.not_isUnit (hs p h2)
                rw [hsqrt, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
              · exfalso
                set r := Nat.sqrt (p ^ (k + 3))
                have hr0 : r ≠ 0 := by intro hz; rw [hz, zero_mul] at h; exact h.1 h.2.symm
                have hfp := congrArg (fun z => z.factorization p) h.2
                rw [Nat.factorization_mul hr0 hr0, Finsupp.coe_add, Pi.add_apply,
                  Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
                  hp.factorization_self, mul_one] at hfp
                exact hev ⟨r.factorization p, by omega⟩
            · rfl
          simpa using hlhs.trans hrhs.symm

theorem dirichlet_conv_fMinus_fPlus (χ : QuadChar) (n : ℕ) :
    ∑ d ∈ n.divisors, fMinus χ d * fPlus χ (n / d) =
      (sqMoebiusAF n : ℝ) * chiMask χ n := by
  have hterm : ∀ d ∈ n.divisors,
      fMinus χ d * fPlus χ (n / d) =
        ((sqfreeAF d * ArithmeticFunction.moebius (n / d) : ℤ) : ℝ) * chiMask χ n := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hfp : fPlus χ (n / d) = (ArithmeticFunction.moebius (n / d) : ℝ) * chiMask χ (n / d) := by
      unfold fPlus term chiMask; split_ifs <;> ring
    have hfm : fMinus χ d = (sqfreeAF d : ℝ) * chiMask χ d := by
      unfold fMinus sqfreeAF; change (if Squarefree d then chiMask χ d else 0) =
        ((if Squarefree d then (1 : ℤ) else 0 : ℤ) : ℝ) * chiMask χ d
      split_ifs <;> simp
    rw [hfm, hfp]
    calc ((sqfreeAF d : ℝ) * chiMask χ d) * ((ArithmeticFunction.moebius (n / d) : ℝ) * chiMask χ (n / d))
        = ((sqfreeAF d : ℝ) * (ArithmeticFunction.moebius (n / d) : ℝ)) * (chiMask χ d * chiMask χ (n / d)) := by ring
      _ = ((sqfreeAF d * ArithmeticFunction.moebius (n / d) : ℤ) : ℝ) * chiMask χ n := by
          rw [← chiMask_mul, hmul]; push_cast; rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  have hconv := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℝ)) sqfreeAF_mul_moebius_eq
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b => sqfreeAF a * ArithmeticFunction.moebius b)] at hconv
  simpa using hconv

/-- 4. Elementary counterexample: an O(1) dyadic envelope does NOT transfer under Dirichlet inversion! -/
def toyG (n : ℕ) : ℝ := if n = 1 then 1 else if n = 2 then -2 else 0
def toyH (n : ℕ) : ℝ := if n ≠ 0 ∧ n = 2 ^ (n.factorization 2) then (n : ℝ) else 0

theorem counterexample_no_envelope_transfer :
    (∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, toyG d * toyH (n / d) = if n = 1 then 1 else 0) ∧
    (∀ X : ℕ, |∑ n ∈ Finset.Ioc (X / 2) X, toyG n| ≤ 3) ∧
    (∀ k : ℕ, ∑ n ∈ Finset.Ioc ((2 ^ k) / 2) (2 ^ k), toyH n = (2 ^ k : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn0 : n ≠ 0 := by omega
    by_cases h1 : n = 1
    · subst h1; simp [toyG, toyH]
    · have h1m : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn0
      by_cases h2d : 2 ∣ n
      · have h2m : 2 ∈ n.divisors := Nat.mem_divisors.mpr ⟨h2d, hn0⟩
        have hsum : ∑ d ∈ n.divisors, toyG d * toyH (n / d) =
            toyG 1 * toyH n + toyG 2 * toyH (n / 2) := by
          have hsub : ({1, 2} : Finset ℕ) ⊆ n.divisors := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [← Finset.sum_subset hsub]
          · simp
          · intro d _ hd
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
            simp [toyG, hd.1, hd.2]
        rw [hsum, ite_eq_right h1]
        have hpow_iff : n = 2 ^ (n.factorization 2) ↔ (n / 2) = 2 ^ ((n / 2).factorization 2) := by
          rcases h2d with ⟨m, rfl⟩
          have hm0 : m ≠ 0 := by omega
          rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
          have hf : (2 * m).factorization 2 = 1 + m.factorization 2 := by
            rw [Nat.factorization_mul (by norm_num) hm0, Finsupp.coe_add, Pi.add_apply,
              Nat.prime_two.factorization_self]
          rw [hf, pow_add, pow_one]
          constructor
          · intro h; exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h
          · intro h; exact congrArg (2 * ·) h
        have hdiv0 : n / 2 ≠ 0 := by rcases h2d with ⟨m, rfl⟩; omega
        have hg1 : toyG 1 = 1 := by simp [toyG]
        have hg2 : toyG 2 = -2 := by simp [toyG]
        rw [hg1, hg2]
        by_cases hp : n = 2 ^ (n.factorization 2)
        · have hp2 := hpow_iff.mp hp
          have hh1 : toyH n = (n : ℝ) := by unfold toyH; rw [ite_eq_left ⟨hn0, hp⟩]
          have hh2 : toyH (n / 2) = ((n / 2 : ℕ) : ℝ) := by unfold toyH; rw [ite_eq_left ⟨hdiv0, hp2⟩]
          rw [hh1, hh2]
          have hmul : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' h2d
          linarith
        · have hp2 : ¬ (n / 2) = 2 ^ ((n / 2).factorization 2) := mt hpow_iff.mpr hp
          have hh1 : toyH n = 0 := by unfold toyH; rw [ite_eq_right (fun h => hp h.2)]
          have hh2 : toyH (n / 2) = 0 := by unfold toyH; rw [ite_eq_right (fun h => hp2 h.2)]
          rw [hh1, hh2]; ring
      · have hsum : ∑ d ∈ n.divisors, toyG d * toyH (n / d) = toyG 1 * toyH n := by
          rw [Finset.sum_eq_single 1]
          · simp
          · intro d hd hd1
            have hd2 : d ≠ 2 := fun h => h2d (h ▸ Nat.dvd_of_mem_divisors hd)
            simp [toyG, hd1, hd2]
          · intro h; exact absurd h1m h
        rw [hsum, ite_eq_right h1]
        have hnp : ¬ n = 2 ^ (n.factorization 2) := by
          intro h
          have hf0 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2d
          rw [hf0, pow_zero] at h
          exact h1 h
        have hh1 : toyH n = 0 := by unfold toyH; rw [ite_eq_right (fun h => hnp h.2)]
        rw [hh1, mul_zero]
  · intro X
    calc |∑ n ∈ Finset.Ioc (X / 2) X, toyG n|
        ≤ ∑ n ∈ Finset.Ioc (X / 2) X, |toyG n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ ({1, 2} : Finset ℕ), |toyG n| := by
          have h1 : ∑ n ∈ Finset.Ioc (X / 2) X, |toyG n| =
              ∑ n ∈ (Finset.Ioc (X / 2) X).filter (fun n => n ∈ ({1, 2} : Finset ℕ)), |toyG n| := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro n _
            split_ifs with h
            · rfl
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
              simp [toyG, h.1, h.2]
          rw [h1]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => (Finset.mem_filter.mp hn).2) (fun _ _ _ => abs_nonneg _)
      _ = 3 := by simp [toyG]; norm_num
  · intro k
    have hmem : 2 ^ k ∈ Finset.Ioc ((2 ^ k) / 2) (2 ^ k) := by
      simp only [Finset.mem_Ioc]
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
    rw [Finset.sum_eq_single (2 ^ k)]
    · have hne0 : 2 ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have hf : (2 ^ k).factorization 2 = k := by
        rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          Nat.prime_two.factorization_self, mul_one]
      unfold toyH
      rw [ite_eq_left ⟨hne0, by rw [hf]⟩]
      push_cast; rfl
    · intro n hn hne
      rw [Finset.mem_Ioc] at hn
      unfold toyH
      split_ifs with h
      · exfalso
        have hlt : n < 2 ^ k := by omega
        have hgt : 2 ^ k / 2 < n := hn.1
        set j := n.factorization 2
        have hnj : n = 2 ^ j := h.2
        have hjk : j < k := by
          by_contra hge
          have hle : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        cases k with
        | zero => omega
        | succ k =>
          have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
            rw [pow_succ, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
          have hle : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      · rfl
    · intro h; exact absurd hmem h

/-- 5. Exact parity-transfer equivalence: the unconditional bound on P_X(-1) equates E and O to within
    2T⌊√X⌋, so a square-root envelope on P_X(1) holds iff it holds on EvenSum (or OddSum). -/
theorem P_one_bound_iff_even_bound (χ : QuadChar) (T : ℕ) (hT : 1 ≤ T)
    (hper : ∀ n, chiMask χ (n + T) = chiMask χ n)
    (hsum : ∑ r ∈ Finset.range T, chiMask χ r = 0) (X : ℕ) :
    |Ppoly χ X 1| ≤ 2 * |EvenSum χ X| + 2 * (T : ℝ) * (Nat.sqrt X : ℝ) ∧
    2 * |EvenSum χ X| ≤ |Ppoly χ X 1| + 2 * (T : ℝ) * (Nat.sqrt X : ℝ) := by
  have hp := parity_split χ X
  have hb := (Ppoly_neg_one_sqrt_bound χ T hT hper hsum X).2
  have h1 : Ppoly χ X 1 = 2 * EvenSum χ X - Ppoly χ X (-1) := by linarith
  have h2 : 2 * EvenSum χ X = Ppoly χ X 1 + Ppoly χ X (-1) := by linarith
  constructor
  · calc |Ppoly χ X 1| = |2 * EvenSum χ X + (-Ppoly χ X (-1))| := by rw [h1]; ring_nf
      _ ≤ |2 * EvenSum χ X| + |-Ppoly χ X (-1)| := abs_add_le _ _
      _ = 2 * |EvenSum χ X| + |Ppoly χ X (-1)| := by rw [abs_mul, abs_neg]; norm_num
      _ ≤ 2 * |EvenSum χ X| + 2 * (T : ℝ) * (Nat.sqrt X : ℝ) := by linarith
  · calc 2 * |EvenSum χ X| = |2 * EvenSum χ X| := by rw [abs_mul]; norm_num
      _ = |Ppoly χ X 1 + Ppoly χ X (-1)| := by rw [h2]
      _ ≤ |Ppoly χ X 1| + |Ppoly χ X (-1)| := abs_add_le _ _
      _ ≤ |Ppoly χ X 1| + 2 * (T : ℝ) * (Nat.sqrt X : ℝ) := by linarith

#print axioms Ppoly_one
#print axioms Ppoly_neg_one_eq_sum_fMinus
#print axioms parity_split
#print axioms Ppoly_neg_one_sqrt_bound
#print axioms dirichlet_conv_fMinus_fPlus
#print axioms counterexample_no_envelope_transfer
#print axioms P_one_bound_iff_even_bound

end
end PolyParity
