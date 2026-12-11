import SignedProductQuotients

namespace GarciaRecurrenceAdapter
noncomputable section
open Finset

/-- Normalization is used only at positive indices. -/
def normalized (V : ℕ → ℝ) (n : ℕ) : ℝ := |V n| / Real.sqrt n

def recordMax (V : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (recordMax V n) (normalized V (n+1))

def IsRecord (V : ℕ → ℝ) (n : ℕ) : Prop :=
  0 < n ∧ recordMax V n = normalized V n

lemma normalized_nonneg (V : ℕ → ℝ) (n : ℕ) : 0 ≤ normalized V n := by
  unfold normalized
  positivity

lemma recordMax_nonneg (V : ℕ → ℝ) (n : ℕ) : 0 ≤ recordMax V n := by
  induction n with
  | zero => simp [recordMax]
  | succ n ih => exact ih.trans (le_max_left _ _)

lemma recordMax_mono (V : ℕ → ℝ) : Monotone (recordMax V) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max_left _ _

lemma normalized_le_recordMax (V : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    normalized V n ≤ recordMax V n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact le_max_right _ _

lemma recordMax_attained (V : ℕ → ℝ) : ∀ n : ℕ, 0 < n →
    ∃ r : ℕ, 0 < r ∧ r ≤ n ∧ recordMax V n = normalized V r := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn
    change ∃ r : ℕ, 0 < r ∧ r ≤ n+1 ∧
      max (recordMax V n) (normalized V (n+1)) = normalized V r
    by_cases h : recordMax V n ≤ normalized V (n+1)
    · exact ⟨n+1, by omega, le_rfl, max_eq_right h⟩
    · have hn' : 0 < n := by
        by_contra hh
        have hn0 : n = 0 := by omega
        subst n
        exact h (normalized_nonneg V 1)
      obtain ⟨r, hr, hrn, heq⟩ := ih hn'
      exact ⟨r, hr, by omega, (max_eq_left (le_of_not_ge h)).trans heq⟩

lemma recordMax_attained_record (V : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ r : ℕ, IsRecord V r ∧ r ≤ n ∧ recordMax V n = normalized V r := by
  obtain ⟨r, hr, hrn, heq⟩ := recordMax_attained V n hn
  refine ⟨r, ⟨hr, le_antisymm ?_ (normalized_le_recordMax V hr)⟩, hrn, heq⟩
  exact (recordMax_mono V hrn).trans (le_of_eq heq)

/-- Clamp only at the bottom; for n ≥ 4 the clamping is inactive at both scales. -/
def weight (n : ℕ) : ℝ := max 1 (Real.log n / Real.log 2)

lemma logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma one_le_weight (n : ℕ) : 1 ≤ weight n := le_max_left _ _

lemma weight_eq_log {n : ℕ} (hn : 2 ≤ n) : weight n = Real.log n / Real.log 2 := by
  have h : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  exact max_eq_right ((le_div_iff₀ logTwo_pos).2 (by simpa using h))

lemma weight_mono_pos {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : weight a ≤ weight b := by
  unfold weight
  exact max_le_max le_rfl (div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)) logTwo_pos.le)

-- API checkpoints: Nat.sqrt_le (square lower bound), Nat.sqrt_le_self,
-- Nat.sqrt_lt' / Nat.le_sqrt, Nat.sqrt_pos. Check their exact pinned signatures.
lemma sqrt_square_le (n : ℕ) : Nat.sqrt n * Nat.sqrt n ≤ n := by
  simpa [pow_two] using Nat.sqrt_le n

lemma sqrt_mono' {a b : ℕ} (h : a ≤ b) : Nat.sqrt a ≤ Nat.sqrt b := by
  exact Nat.sqrt_le_sqrt h

lemma sqrt_descent {n : ℕ} (hn : 4 ≤ n) : 2 ≤ Nat.sqrt n ∧ Nat.sqrt n < n := by
  have h2 : 2 ≤ Nat.sqrt n := (Nat.le_sqrt).2 (by omega)
  exact ⟨h2, Nat.sqrt_lt_self (by omega)⟩

lemma weight_sqrt_half {n : ℕ} (hn : 4 ≤ n) :
    weight (Nat.sqrt n) ≤ weight n / 2 := by
  have hd := (sqrt_descent hn).1
  have hd0 : (0 : ℝ) < Nat.sqrt n := by exact_mod_cast (show 0 < Nat.sqrt n by omega)
  have hs : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast sqrt_square_le n
  have hlog := Real.log_le_log (mul_pos hd0 hd0) hs
  rw [Real.log_mul hd0.ne' hd0.ne'] at hlog
  rw [weight_eq_log hd, weight_eq_log (show 2 ≤ n by omega)]
  have h := (div_le_div_of_nonneg_right hlog logTwo_pos.le)
  rw [add_div] at h
  linarith

/-- Move a recurrence known only at records to every positive integer. -/
theorem records_to_recurrence (V : ℕ → ℝ) (C₁ C₂ : ℝ)
    (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (hrec : ∀ n, IsRecord V n → normalized V n ≤
      C₁ * weight n + C₂ * recordMax V (Nat.sqrt n)) :
    ∀ n, 0 < n → recordMax V n ≤
      C₁ * weight n + C₂ * recordMax V (Nat.sqrt n) := by
  intro n hn
  obtain ⟨r, hr, hrn, heq⟩ := recordMax_attained_record V hn
  rw [heq]
  exact (hrec r hr).trans (add_le_add
    (mul_le_mul_of_nonneg_left (weight_mono_pos hr.1 hrn) h1)
    (mul_le_mul_of_nonneg_left (recordMax_mono V (sqrt_mono' hrn)) h2))

lemma pow_two_ge_nat (p : ℕ) : (p : ℝ) + 1 ≤ (2 : ℝ)^p := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    rw [pow_succ, Nat.cast_succ]
    have hp : (0 : ℝ) ≤ p := by positivity
    linarith

lemma exists_absorbing_power (C₂ : ℝ) : ∃ p : ℕ, 1 ≤ p ∧ C₂ < (2 : ℝ)^p := by
  obtain ⟨k, hk⟩ := exists_nat_gt C₂
  refine ⟨k+1, by omega, ?_⟩
  have h := pow_two_ge_nat (k+1)
  push_cast at h
  linarith

/-- Single strong-induction step, independent of any arithmetic input. -/
theorem recurrence_polylog_fixed (B : ℕ → ℝ) (C₁ C₂ : ℝ) (p : ℕ)
    (hB : Monotone B) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (hp : 1 ≤ p) (habs : C₂ < (2 : ℝ)^p)
    (hrec : ∀ n, 0 < n → B n ≤ C₁ * weight n + C₂ * B (Nat.sqrt n)) :
    ∃ A : ℝ, 0 < A ∧ ∀ n, B n ≤ A * weight n ^ p := by
  let δ : ℝ := 1 - C₂ / (2 : ℝ)^p
  have ht : 0 < (2 : ℝ)^p := by positivity
  have hδ : 0 < δ := sub_pos.mpr ((div_lt_one ht).2 habs)
  let A : ℝ := max 1 (max (B 3) (C₁ / δ))
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA : 0 < A := by linarith
  have hbase : B 3 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hbudget : C₁ ≤ A * δ := (div_le_iff₀ hδ).1
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨A, hA, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hw : 1 ≤ weight n := one_le_weight n
    have hw0 : 0 ≤ weight n := by linarith
    have hwp : 1 ≤ weight n ^ p := one_le_pow₀ hw
    by_cases hn : n ≤ 3
    · calc
        B n ≤ B 3 := hB hn
        _ ≤ A := hbase
        _ ≤ A * weight n ^ p := by nlinarith
    · have hn4 : 4 ≤ n := by omega
      have hs := ih (Nat.sqrt n) (sqrt_descent hn4).2
      have hpow : weight (Nat.sqrt n) ^ p ≤ (weight n / 2) ^ p :=
        pow_le_pow_left₀ (by linarith [one_le_weight (Nat.sqrt n)]) (weight_sqrt_half hn4) p
      have hlinear : weight n ≤ weight n ^ p := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
        rw [pow_succ]
        have hk : 1 ≤ weight n ^ k := one_le_pow₀ hw
        nlinarith
      have hforce : C₁ * weight n ≤ (A * δ) * weight n ^ p :=
        (mul_le_mul_of_nonneg_left hlinear h1).trans
          (mul_le_mul_of_nonneg_right hbudget (pow_nonneg hw0 _))
      have hsmall : B (Nat.sqrt n) ≤ A * (weight n / 2) ^ p :=
        hs.trans (mul_le_mul_of_nonneg_left hpow hA.le)
      calc
        B n ≤ C₁ * weight n + C₂ * B (Nat.sqrt n) := hrec n (by omega)
        _ ≤ (A * δ) * weight n ^ p + C₂ * (A * (weight n / 2) ^ p) :=
          add_le_add hforce (mul_le_mul_of_nonneg_left hsmall h2)
        _ = A * weight n ^ p := by
          rw [div_pow]
          dsimp [δ]
          field_simp [ne_of_gt ht]
          ring

/-- Concrete power-loss bound, using log(y) ≤ y−1 with y=n^(ε/p). -/
theorem weight_pow_le_rpow (p : ℕ) (hp : 1 ≤ p) (ε : ℝ) (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → weight n ^ p ≤ K * (n : ℝ) ^ ε := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  let a : ℝ := ε / p
  have ha : 0 < a := div_pos he hpR
  let k : ℝ := 1 / (a * Real.log 2)
  have hk : 0 < k := div_pos one_pos (mul_pos ha logTwo_pos)
  let K : ℝ := max 1 (k ^ p)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro n hn
  by_cases h : n = 1
  · subst n
    have hweight : weight 1 = 1 := by simp [weight]
    rw [hweight]
    simpa only [Nat.cast_one, one_pow, Real.one_rpow, mul_one] using
      (show 1 ≤ K from le_max_left _ _)
  · have hn2 : 2 ≤ n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hy : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hnR _
    have hlog := Real.log_le_sub_one_of_pos hy
    rw [Real.log_rpow hnR] at hlog
    have hbound : weight n ≤ k * (n : ℝ) ^ a := by
      rw [weight_eq_log hn2]
      dsimp [k]
      apply (div_le_iff₀ logTwo_pos).2
      -- clear only positive, nonzero denominators; finish from a*log n ≤ n^a.
      have hh : Real.log n ≤ (n : ℝ)^a / a := (le_div_iff₀ ha).2 (by linarith)
      calc
        Real.log n ≤ (n : ℝ)^a / a := hh
        _ = (1 / (a * Real.log 2) * (n : ℝ)^a) * Real.log 2 := by
          field_simp [ha.ne', logTwo_pos.ne']
    have hpow := pow_le_pow_left₀ (show 0 ≤ weight n by linarith [one_le_weight n]) hbound p
    have hap : a * (p : ℝ) = ε := by dsimp [a]; field_simp [hpR.ne']
    calc
      weight n ^ p ≤ (k * (n : ℝ)^a)^p := hpow
      _ = k^p * (n : ℝ)^ε := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ)^a) p,
          ← Real.rpow_mul hnR.le, hap]
      _ ≤ K * (n : ℝ)^ε := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem recurrence_cancellation (V : ℕ → ℝ) (C₁ C₂ : ℝ)
    (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂)
    (hrec : ∀ n, IsRecord V n → normalized V n ≤
      C₁ * weight n + C₂ * recordMax V (Nat.sqrt n)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ n : ℕ, 0 < n → |V n| ≤ M * (n : ℝ)^((1/2 : ℝ) + ε) := by
  obtain ⟨p, hp, habs⟩ := exists_absorbing_power C₂
  obtain ⟨A, hA, hpoly⟩ := recurrence_polylog_fixed (recordMax V) C₁ C₂ p
    (recordMax_mono V) h1 h2 hp habs (records_to_recurrence V C₁ C₂ h1 h2 hrec)
  intro ε he
  obtain ⟨K, hK, hk⟩ := weight_pow_le_rpow p hp ε he
  refine ⟨A*K, mul_pos hA hK, ?_⟩
  intro n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hb := (normalized_le_recordMax V hn).trans ((hpoly n).trans
    (mul_le_mul_of_nonneg_left (hk n hn) hA.le))
  unfold normalized at hb
  calc
    |V n| ≤ (A * (K * (n : ℝ) ^ ε)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
      simpa only [Real.sqrt_eq_rpow] using (div_le_iff₀ hs).1 hb
    _ = (A * K) * (n : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
      rw [Real.rpow_add hnR]
      ac_rfl

/-- Exact positive square-root scale, including n=1. -/
lemma sqrt_scale {n : ℕ} (hn : 0 < n) :
    0 < Nat.sqrt n ∧ Nat.sqrt n ≤ n ∧ (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
  have hd : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hs : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast sqrt_square_le n
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hD0 : (0 : ℝ) ≤ Nat.sqrt n := by positivity
  have hr0 := Real.sqrt_nonneg (n : ℝ)
  have hr2 := Real.sq_sqrt hn0
  refine ⟨by omega, Nat.sqrt_le_self n, ?_⟩
  by_contra h
  have hh : Real.sqrt (n : ℝ) < (Nat.sqrt n : ℝ) := lt_of_not_ge h
  nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < (Nat.sqrt n : ℝ) + Real.sqrt n by positivity)]

/-- The only non-elementary premise is hJoint; hIdentity and hTail are
separate, presently written arithmetic bridges, not kernel claims. -/
theorem joint_to_record_recurrence (V J tail : ℕ → ℝ) (C K : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hIdentity : ∀ n, 0 < n → V n = 2 * V (Nat.sqrt n) - J n - tail n)
    (hTail : ∀ n, 0 < n → |tail n| ≤ K * (Nat.sqrt n : ℝ) * weight n)
    (hJoint : ∀ n, IsRecord V n → |J n| ≤ C * (Nat.sqrt n : ℝ) *
      (1 + recordMax V (Nat.sqrt n))) :
    ∀ n, IsRecord V n → normalized V n ≤
      (K+C) * weight n + (2+C) * recordMax V (Nat.sqrt n) := by
  intro n hr
  let d := Nat.sqrt n
  let b := recordMax V d
  let s := Real.sqrt (n : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hr.1)
  obtain ⟨hd, hdn, hds⟩ := sqrt_scale hr.1
  have hb : 0 ≤ b := recordMax_nonneg V d
  have hw := one_le_weight n
  have hwd : 0 ≤ weight n := by linarith
  have hsD : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hv := normalized_le_recordMax V hd
  change |V d| / Real.sqrt (d : ℝ) ≤ b at hv
  have hv' : |V d| ≤ b * s := ((div_le_iff₀ hsD).1 hv).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hdn)) hb)
  have hj : |J n| ≤ C * s * (1+b) := (hJoint n hr).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hds hC) (by linarith))
  have ht : |tail n| ≤ K * s * weight n := (hTail n hr.1).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hds hK) hwd)
  have htri : |V n| ≤ 2 * |V d| + |J n| + |tail n| := by
    rw [hIdentity n hr.1]
    calc
      |2 * V d - J n - tail n| ≤ |2 * V d - J n| + |tail n| := abs_sub _ _
      _ ≤ (|2 * V d| + |J n|) + |tail n| := add_le_add_left (abs_sub _ _) _
      _ = _ := by rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  have hconst : C * s ≤ C * s * weight n := by
    simpa using mul_le_mul_of_nonneg_left hw (mul_nonneg hC hs.le)
  unfold normalized
  apply (div_le_iff₀ hs).2
  change |V n| ≤ ((K+C) * weight n + (2+C)*b)*s
  nlinarith only [htri, hv', hj, ht, hconst]

/-- Concrete arithmetic data; compare with QUOTIENT_BOUND.md. -/
def restrictedMobius (a : ℕ) : ℝ :=
  if 3 ∣ a then 0 else (ArithmeticFunction.moebius a : ℝ)

def mobiusPrefix (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ a ∈ Icc 1 n, f a

def cutoff (X : ℕ) : ℕ := (Nat.sqrt X + 1) / 2

def pairs (X : ℕ) : Finset (ℕ × ℕ) := Icc 1 (Nat.sqrt X) ×ˢ Icc 1 (Nat.sqrt X)

abbrev kernel := SignedProductQuotients.centeredFloor

def mainTerm (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  (2 * (X : ℝ) / 3) * (∑ a ∈ Icc 1 (Nat.sqrt X), f a / a)^2

def lowCorrection (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ ab ∈ (pairs X).filter (fun ab => Nat.sqrt X < ab.1*ab.2 ∧ X/(ab.1*ab.2) < cutoff X),
    f ab.1 * f ab.2 * kernel X (ab.1*ab.2)

def smallCorrection (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ ab ∈ (pairs X).filter (fun ab => ab.1*ab.2 ≤ Nat.sqrt X),
    f ab.1 * f ab.2 * kernel X (ab.1*ab.2)

def highCorrection (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ ab ∈ (pairs X).filter (fun ab => Nat.sqrt X < ab.1*ab.2 ∧ cutoff X ≤ X/(ab.1*ab.2)),
    f ab.1 * f ab.2 * kernel X (ab.1*ab.2)

def joint (X : ℕ) : ℝ := mainTerm restrictedMobius X + lowCorrection restrictedMobius X

def tail (X : ℕ) : ℝ := smallCorrection restrictedMobius X + highCorrection restrictedMobius X

def V : ℕ → ℝ := mobiusPrefix restrictedMobius

def JointSignedEstimate : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ X, IsRecord V X →
  |joint X| ≤ C * (Nat.sqrt X : ℝ) * (1 + recordMax V (Nat.sqrt X))

def SmallFactorIdentity : Prop := ∀ X, 0 < X →
  V X = 2 * V (Nat.sqrt X) - joint X - tail X

def ElementaryTailBound : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∀ X, 0 < X →
  |tail X| ≤ K * (Nat.sqrt X : ℝ) * weight X

theorem garcia_conditional (hIdentity : SmallFactorIdentity)
    (hTail : ElementaryTailBound) (hJoint : JointSignedEstimate) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ X : ℕ, 0 < X →
      |V X| ≤ M * (X : ℝ)^((1/2 : ℝ) + ε) := by
  obtain ⟨C, hC, hJ⟩ := hJoint
  obtain ⟨K, hK, hT⟩ := hTail
  exact recurrence_cancellation V (K+C) (2+C) (by positivity) (by positivity)
    (joint_to_record_recurrence V joint tail C K hC hK hIdentity hT hJ)

end
end GarciaRecurrenceAdapter

#print axioms GarciaRecurrenceAdapter.recordMax_attained_record
#print axioms GarciaRecurrenceAdapter.recurrence_polylog_fixed
#print axioms GarciaRecurrenceAdapter.weight_pow_le_rpow
#print axioms GarciaRecurrenceAdapter.garcia_conditional
