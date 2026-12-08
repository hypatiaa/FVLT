import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-!
# Stage 2: Coprime Möbius–von Mangoldt Convolution, Abel Equivalence, and Termwise Square-Root Blowup

Formalizes in Lean 4.35.0 (`-DwarningAsError=true`, `leanchecker`, no `sorry`, no custom axioms):
1. `moebius_mul_vonMangoldt_eq_neg_mul_log`: exact pointwise Dirichlet convolution identity
   `(μ * Λ) n = -(μ n : ℝ) * Real.log n`.
2. `logBandSum_eq_neg_signedCofactorSum`: exact coprime-to-6 dyadic identity
   `∑_{X/2 < n ≤ X, (n,6)=1} μ(n) log n = - ∑_{1 ≤ d ≤ X, (d,6)=1} μ(d) (ψ₆(X/d) - ψ₆(X/(2d)))`.
3. `signedCofactorCancellation_iff_bandCancellation`: exact Abel partial summation equivalence
   `SignedCofactorCancellation ↔ BandCancellation`.
4. `termwise_sqrt_cofactor_sum_ge_linear`: exact linear lower bound
   `(X : ℝ) / 12 ≤ ∑ d ∈ Finset.Icc 1 X, |(bandTerm d : ℝ)| * Real.sqrt ((X : ℝ) / d)`
   for every `X ≥ 1`, formalizing why termwise two-sided `√(X/d)` error explodes linearly.

Prepared by Vision seat (`antigravity:vision`) for `saphir`.
-/

noncomputable section

open Finset
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta BigOperators

namespace PrimeConvolutionStage2

/-! ## 1. Definitions matching `EndpointSurplusBound` and `ROUTE.md` §3 -/

/-- Signed prime-to-six Möbius weight at integer `n`. -/
def bandTerm (n : ℕ) : ℤ :=
  if Nat.Coprime n 6 then (ArithmeticFunction.moebius n : ℤ) else 0

/-- Dyadic coprime-to-six Möbius band `V(X) = ∑_{X/2 < n ≤ X, (n,6)=1} μ(n)`. -/
def bandSum (X : ℕ) : ℤ :=
  ∑ n ∈ Finset.Ioc (X / 2) X, bandTerm n

/-- Coprime-to-six Chebyshev `ψ₆(Y) = ∑_{1 ≤ m ≤ Y, (m,6)=1} Λ(m)`. -/
def psi6 (Y : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 Y, if Nat.Coprime m 6 then ArithmeticFunction.vonMangoldt m else 0

/-- Log-weighted coprime dyadic band `L(X) = ∑_{X/2 < n ≤ X, (n,6)=1} μ(n) log n`. -/
def logBandSum (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc (X / 2) X, (bandTerm n : ℝ) * Real.log (n : ℝ)

/-- Signed cofactor sum `- ∑_{1 ≤ d ≤ X, (d,6)=1} μ(d) (ψ₆(X/d) - ψ₆(X/(2d)))` (unsigned inside neg). -/
def signedCofactorSum (X : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 X, (bandTerm d : ℝ) * (psi6 (X / d) - psi6 (X / (2 * d)))

/-- The untwisted crystal-slab RH criterion (`V(X) = O_ε(X^{1/2 + ε})` for `X ≥ 1`). -/
def BandCancellation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℕ, 1 ≤ X → |(bandSum X : ℝ)| ≤ C * (X : ℝ) ^ ((1 / 2 : ℝ) + ε)

/-- The signed prime-cofactor cancellation criterion (`O_ε(X^{1/2 + ε})` for `X ≥ 1`). -/
def SignedCofactorCancellation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℕ, 1 ≤ X → |signedCofactorSum X| ≤ C * (X : ℝ) ^ ((1 / 2 : ℝ) + ε)

/-- Log-weighted band cancellation (`L(X) = O_ε(X^{1/2 + ε})` for `X ≥ 1`). -/
def LogBandCancellation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℕ, 1 ≤ X → |logBandSum X| ≤ C * (X : ℝ) ^ ((1 / 2 : ℝ) + ε)

/-! ## 2. Exact Dirichlet convolution `μ * Λ = -(μ · log)` -/

private def muLog : ArithmeticFunction ℝ where
  toFun n := (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ)
  map_zero' := by simp

private lemma muLog_mul_zeta :
    muLog * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
      -ArithmeticFunction.vonMangoldt := by
  ext n
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d m =>
      muLog d * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) m)]
  have hsum : (∑ d ∈ n.divisors, muLog d * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (n / d)) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d := by
    apply Finset.sum_congr rfl
    intro d hd
    have hnd : n / d ≠ 0 := by
      have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
      have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.mem_divisors.mp hd).1
      exact Nat.ne_of_gt (Nat.div_pos hd_le (Nat.pos_of_mem_divisors hd))
    have hzeta : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) (n / d) = 1 := by
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hnd]
    rw [hzeta, mul_one]
    simp [muLog, ArithmeticFunction.log_apply]
  rw [hsum, ArithmeticFunction.sum_moebius_mul_log_eq]
  simp

/-- Exact Möbius–von Mangoldt convolution identity:
`∑_{(d, m) ∈ divisorsAntidiagonal n} μ(d) Λ(m) = - μ(n) log n`. -/
theorem moebius_mul_vonMangoldt_eq_neg_mul_log (n : ℕ) :
    (∑ x ∈ Nat.divisorsAntidiagonal n,
        (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2) =
      -(ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ) := by
  have hmul : muLog = (-ArithmeticFunction.vonMangoldt) *
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by
    calc
      muLog = muLog * 1 := (mul_one muLog).symm
      _ = muLog * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) := by
          rw [ArithmeticFunction.coe_zeta_mul_coe_moebius]
      _ = (muLog * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) *
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by rw [mul_assoc]
      _ = (-ArithmeticFunction.vonMangoldt) *
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by rw [muLog_mul_zeta]
  have hn := congrArg (fun f : ArithmeticFunction ℝ => f n) hmul
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun d m =>
      (-ArithmeticFunction.vonMangoldt) d *
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) m)] at hn
  have hrhs : (∑ d ∈ n.divisors, (-ArithmeticFunction.vonMangoldt) (n / d) *
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) =
      -∑ x ∈ Nat.divisorsAntidiagonal n,
        (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2 := by
    rw [Nat.sum_divisorsAntidiagonal (fun d m =>
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt m)]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [ArithmeticFunction.neg_apply, ArithmeticFunction.intCoe_apply]
    ring
  have hlhs : muLog n = (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ) := rfl
  linarith [hn, hrhs, hlhs]

/-! ## 3. Exact coprime band–cofactor identity `logBandSum X = -signedCofactorSum X` -/

private def copVonMangoldt (m : ℕ) : ℝ :=
  if Nat.Coprime m 6 then ArithmeticFunction.vonMangoldt m else 0

private lemma bandTerm_mul_log_eq (n : ℕ) :
    (bandTerm n : ℝ) * Real.log (n : ℝ) =
      -∑ x ∈ Nat.divisorsAntidiagonal n, (bandTerm x.1 : ℝ) * copVonMangoldt x.2 := by
  by_cases hn : Nat.Coprime n 6
  · have hlhs : (bandTerm n : ℝ) * Real.log (n : ℝ) =
        (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ) := by
      simp [bandTerm, hn]
    have hcongr : (∑ x ∈ Nat.divisorsAntidiagonal n, (bandTerm x.1 : ℝ) * copVonMangoldt x.2) =
        ∑ x ∈ Nat.divisorsAntidiagonal n,
          (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hcop : Nat.Coprime x.1 6 ∧ Nat.Coprime x.2 6 := by
        rw [← hmul] at hn
        exact Nat.coprime_mul_iff_left.mp hn
      have hb1 : bandTerm x.1 = ArithmeticFunction.moebius x.1 := by simp [bandTerm, hcop.1]
      have hc2 : copVonMangoldt x.2 = ArithmeticFunction.vonMangoldt x.2 := by
        simp [copVonMangoldt, hcop.2]
      rw [hb1, hc2]
    rw [hlhs, hcongr, moebius_mul_vonMangoldt_eq_neg_mul_log]
    ring
  · have hlhs : (bandTerm n : ℝ) * Real.log (n : ℝ) = 0 := by
      simp [bandTerm, hn]
    have hzero : ∀ x ∈ Nat.divisorsAntidiagonal n,
        (bandTerm x.1 : ℝ) * copVonMangoldt x.2 = 0 := by
      intro x hx
      have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hncop : ¬ (Nat.Coprime x.1 6 ∧ Nat.Coprime x.2 6) := by
        intro hcop
        apply hn
        rw [← hmul]
        exact Nat.Coprime.mul_left hcop.1 hcop.2
      by_cases h1 : Nat.Coprime x.1 6
      · have h2 : ¬ Nat.Coprime x.2 6 := fun h2 => hncop ⟨h1, h2⟩
        simp [copVonMangoldt, h2]
      · simp [bandTerm, h1]
    rw [hlhs, Finset.sum_eq_zero hzero, neg_zero]

private lemma psi6_sub_psi6_eq_sum_Ioc (a b : ℕ) (hab : a ≤ b) :
    psi6 b - psi6 a = ∑ m ∈ Finset.Ioc a b, copVonMangoldt m := by
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 b) (fun m => m ≤ a)
    copVonMangoldt
  have hs1 : (Finset.Icc 1 b).filter (fun m => m ≤ a) = Finset.Icc 1 a := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hs2 : (Finset.Icc 1 b).filter (fun m => ¬ m ≤ a) = Finset.Ioc a b := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hs1, hs2] at hpart
  have hpsi_b : psi6 b = ∑ m ∈ Finset.Icc 1 b, copVonMangoldt m := rfl
  have hpsi_a : psi6 a = ∑ m ∈ Finset.Icc 1 a, copVonMangoldt m := rfl
  linarith

private lemma nat_div_lt_iff_mul_lt {a d m : ℕ} (hd : 0 < d) :
    a / d < m ↔ a < d * m := by
  constructor
  · intro h
    have h1 : a / d + 1 ≤ m := h
    have h2 : d * (a / d + 1) ≤ d * m := Nat.mul_le_mul_left d h1
    have hlt : a < d * (a / d + 1) := by
      have hdiv := Nat.div_add_mod a d
      have hmod := Nat.mod_lt a hd
      have hms : d * (a / d + 1) = d * (a / d) + d := Nat.mul_succ d (a / d)
      omega
    exact lt_of_lt_of_le hlt h2
  · intro h
    by_contra hle
    have hle' : m ≤ a / d := not_lt.mp hle
    have h1 : d * m ≤ d * (a / d) := Nat.mul_le_mul_left d hle'
    have h2 : d * (a / d) ≤ a := Nat.mul_div_le a d
    omega

/-- Exact coprime band–cofactor identity (`ROUTE.md` §3):
`∑_{X/2 < n ≤ X, (n,6)=1} μ(n) log n = - ∑_{1 ≤ d ≤ X, (d,6)=1} μ(d) (ψ₆(X/d) - ψ₆(X/(2d)))`. -/
theorem logBandSum_eq_neg_signedCofactorSum (X : ℕ) :
    logBandSum X = -signedCofactorSum X := by
  let F : ℕ × ℕ → ℝ := fun p => (bandTerm p.1 : ℝ) * copVonMangoldt p.2
  have hLHS : logBandSum X =
      -∑ n ∈ Finset.Ioc (X / 2) X, ∑ x ∈ Nat.divisorsAntidiagonal n, F x := by
    rw [logBandSum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    exact bandTerm_mul_log_eq n
  have hband : (∑ n ∈ Finset.Ioc (X / 2) X, ∑ x ∈ Nat.divisorsAntidiagonal n, F x) =
      ∑ p ∈ (Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X),
        if X / 2 < p.1 * p.2 ∧ p.1 * p.2 ≤ X then F p else 0 := by
    have hmaps : ∀ p ∈ (Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X),
        (if X / 2 < p.1 * p.2 ∧ p.1 * p.2 ≤ X then F p else 0) =
          ∑ n ∈ Finset.Ioc (X / 2) X, if p.1 * p.2 = n then F p else 0 := by
      intro p _
      by_cases hp : X / 2 < p.1 * p.2 ∧ p.1 * p.2 ≤ X
      · have hmem : p.1 * p.2 ∈ Finset.Ioc (X / 2) X := Finset.mem_Ioc.mpr hp
        simp only [hp]
        symm
        calc
          ∑ n ∈ Finset.Ioc (X / 2) X, (if p.1 * p.2 = n then F p else 0)
              = ∑ n ∈ Finset.Ioc (X / 2) X, (if n = p.1 * p.2 then F p else 0) := by
                apply Finset.sum_congr rfl
                intro n _
                simp only [eq_comm]
          _ = F p := by simp [Finset.sum_ite_eq', hmem]
      · simp only [hp]
        symm
        apply Finset.sum_eq_zero
        intro n hn
        have hmem : X / 2 < n ∧ n ≤ X := Finset.mem_Ioc.mp hn
        have hne : p.1 * p.2 ≠ n := fun heq => hp (heq ▸ hmem)
        simp [hne]
    rw [Finset.sum_congr rfl hmaps, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    have hn_mem : X / 2 < n ∧ n ≤ X := Finset.mem_Ioc.mp hn
    have hn_ne : n ≠ 0 := by omega
    have hfilt : ((Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X)).filter (fun p => p.1 * p.2 = n) =
        Nat.divisorsAntidiagonal n := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
      constructor
      · rintro ⟨_, hmul⟩
        exact ⟨hmul, hn_ne⟩
      · rintro ⟨hmul, _⟩
        have hp1_pos : 1 ≤ p.1 := by
          by_contra hp0
          have hpz : p.1 = 0 := by omega
          rw [hpz, zero_mul] at hmul
          exact hn_ne hmul.symm
        have hp2_pos : 1 ≤ p.2 := by
          by_contra hp0
          have hpz : p.2 = 0 := by omega
          rw [hpz, mul_zero] at hmul
          exact hn_ne hmul.symm
        have hp1_le : p.1 ≤ X := by
          have : p.1 ≤ p.1 * p.2 := Nat.le_mul_of_pos_right p.1 hp2_pos
          omega
        have hp2_le : p.2 ≤ X := by
          have : p.2 ≤ p.1 * p.2 := Nat.le_mul_of_pos_left p.2 hp1_pos
          omega
        exact ⟨⟨⟨hp1_pos, hp1_le⟩, ⟨hp2_pos, hp2_le⟩⟩, hmul⟩
    rw [← Finset.sum_filter, hfilt]
  have hRHS : signedCofactorSum X =
      ∑ p ∈ (Finset.Icc 1 X) ×ˢ (Finset.Icc 1 X),
        if X / 2 < p.1 * p.2 ∧ p.1 * p.2 ≤ X then F p else 0 := by
    rw [signedCofactorSum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : 0 < d := by omega
    have hsub : X / (2 * d) ≤ X / d := by
      apply Nat.div_le_div_left
      · omega
      · omega
    rw [psi6_sub_psi6_eq_sum_Ioc _ _ hsub, Finset.mul_sum]
    have hIoc_filt : (Finset.Icc 1 X).filter (fun m => X / 2 < d * m ∧ d * m ≤ X) =
        Finset.Ioc (X / (2 * d)) (X / d) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      rw [← nat_div_lt_iff_mul_lt hd_pos, Nat.div_div_eq_div_mul]
      rw [mul_comm d m, ← Nat.le_div_iff_mul_le hd_pos]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h1, le_trans h2 (Nat.div_le_self X d)⟩, h1, h2⟩
    have hsum_ite : (∑ m ∈ Finset.Icc 1 X,
        if X / 2 < d * m ∧ d * m ≤ X then (bandTerm d : ℝ) * copVonMangoldt m else 0) =
        ∑ m ∈ (Finset.Icc 1 X).filter (fun m => X / 2 < d * m ∧ d * m ≤ X),
          (bandTerm d : ℝ) * copVonMangoldt m := by
      rw [Finset.sum_filter]
    have hF : (∑ m ∈ Finset.Icc 1 X,
        if X / 2 < (d, m).1 * (d, m).2 ∧ (d, m).1 * (d, m).2 ≤ X then F (d, m) else 0) =
        ∑ m ∈ Finset.Icc 1 X,
          if X / 2 < d * m ∧ d * m ≤ X then (bandTerm d : ℝ) * copVonMangoldt m else 0 := rfl
    rw [hF, hsum_ite, hIoc_filt]
  rw [hLHS, hband, hRHS]

/-! ## 4. Abel partial summation equivalence `SignedCofactorCancellation ↔ BandCancellation` -/

private lemma dyadic_prefix_bound {f : ℕ → ℝ} {σ C : ℝ} (hσ : 1 / 2 < σ) (hC : 0 ≤ C)
    (hband : ∀ X : ℕ, 1 ≤ X → |∑ n ∈ Finset.Ioc (X / 2) X, f n| ≤ C * (X : ℝ) ^ σ) :
    ∀ X : ℕ, 1 ≤ X →
      |∑ n ∈ Finset.Icc 1 X, f n| ≤ (C / (1 - (1 / 2 : ℝ) ^ σ)) * (X : ℝ) ^ σ := by
  have hσ_pos : 0 < σ := by linarith
  have hr_lt : (1 / 2 : ℝ) ^ σ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hσ_pos
  have hr_pos : 0 < 1 - (1 / 2 : ℝ) ^ σ := sub_pos.mpr hr_lt
  have hK_nonneg : 0 ≤ C / (1 - (1 / 2 : ℝ) ^ σ) := div_nonneg hC hr_pos.le
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    intro hX
    have hsplit : (∑ n ∈ Finset.Icc 1 X, f n) =
        (∑ n ∈ Finset.Icc 1 (X / 2), f n) + ∑ n ∈ Finset.Ioc (X / 2) X, f n := by
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n => n ≤ X / 2) f
      have hs1 : (Finset.Icc 1 X).filter (fun n => n ≤ X / 2) = Finset.Icc 1 (X / 2) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      have hs2 : (Finset.Icc 1 X).filter (fun n => ¬ n ≤ X / 2) = Finset.Ioc (X / 2) X := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      rw [hs1, hs2] at hpart
      exact hpart.symm
    have htri : |∑ n ∈ Finset.Icc 1 X, f n| ≤
        |∑ n ∈ Finset.Icc 1 (X / 2), f n| + |∑ n ∈ Finset.Ioc (X / 2) X, f n| := by
      rw [hsplit]
      exact abs_add_le _ _
    have hb := hband X hX
    by_cases hhalf : X / 2 = 0
    · have hsum0 : ∑ n ∈ Finset.Icc 1 (X / 2), f n = 0 := by
        rw [hhalf]
        simp
      have hle1 : C ≤ C / (1 - (1 / 2 : ℝ) ^ σ) := by
        rw [le_div_iff₀ hr_pos]
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) σ]
      have hx0 : 0 ≤ (X : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg X) σ
      rw [hsum0, abs_zero, zero_add] at htri
      exact htri.trans (hb.trans (mul_le_mul_of_nonneg_right hle1 hx0))
    · have hhalf_ge : 1 ≤ X / 2 := Nat.one_le_iff_ne_zero.mpr hhalf
      have hhalf_lt : X / 2 < X := Nat.div_lt_self (by omega) (by norm_num)
      have hih := ih (X / 2) hhalf_lt hhalf_ge
      have hx_cast : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) * (1 / 2 : ℝ) := by
        have hmul : 2 * (X / 2) ≤ X := Nat.mul_div_le X 2
        have hmulR : (2 : ℝ) * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hmul
        linarith
      have hrpow_half : ((X / 2 : ℕ) : ℝ) ^ σ ≤ (1 / 2 : ℝ) ^ σ * (X : ℝ) ^ σ := by
        calc
          ((X / 2 : ℕ) : ℝ) ^ σ ≤ ((X : ℝ) * (1 / 2 : ℝ)) ^ σ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hx_cast hσ_pos.le
          _ = (X : ℝ) ^ σ * (1 / 2 : ℝ) ^ σ :=
            Real.mul_rpow (Nat.cast_nonneg X) (by norm_num)
          _ = (1 / 2 : ℝ) ^ σ * (X : ℝ) ^ σ := mul_comm _ _
      have hpref : |∑ n ∈ Finset.Icc 1 (X / 2), f n| ≤
          (C / (1 - (1 / 2 : ℝ) ^ σ)) * ((1 / 2 : ℝ) ^ σ * (X : ℝ) ^ σ) :=
        hih.trans (mul_le_mul_of_nonneg_left hrpow_half hK_nonneg)
      have hid : (C / (1 - (1 / 2 : ℝ) ^ σ)) * (1 / 2 : ℝ) ^ σ + C =
          C / (1 - (1 / 2 : ℝ) ^ σ) := by
        field_simp [ne_of_gt hr_pos]
        ring
      calc
        |∑ n ∈ Finset.Icc 1 X, f n|
            ≤ (C / (1 - (1 / 2 : ℝ) ^ σ)) * ((1 / 2 : ℝ) ^ σ * (X : ℝ) ^ σ) +
                C * (X : ℝ) ^ σ := by linarith
        _ = ((C / (1 - (1 / 2 : ℝ) ^ σ)) * (1 / 2 : ℝ) ^ σ + C) * (X : ℝ) ^ σ := by ring
        _ = (C / (1 - (1 / 2 : ℝ) ^ σ)) * (X : ℝ) ^ σ := by rw [hid]

private lemma abel_summation_Icc_from (k₀ b : ℕ) (hk : k₀ ≤ b) (u g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc k₀ b, u n * g n =
      (∑ n ∈ Finset.Icc k₀ b, u n) * g b -
        ∑ n ∈ Finset.Ico k₀ b, (∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n) := by
  induction b with
  | zero =>
    have hk0 : k₀ = 0 := by omega
    subst hk0
    simp
  | succ b ih =>
    by_cases hkb : k₀ ≤ b
    · have hih := ih hkb
      have hIcc_ug : ∑ n ∈ Finset.Icc k₀ (b + 1), u n * g n =
          (∑ n ∈ Finset.Icc k₀ b, u n * g n) + u (b + 1) * g (b + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega)]
      have hIcc_u : ∑ n ∈ Finset.Icc k₀ (b + 1), u n =
          (∑ n ∈ Finset.Icc k₀ b, u n) + u (b + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega)]
      have hIco : ∑ n ∈ Finset.Ico k₀ (b + 1), (∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n) =
          (∑ n ∈ Finset.Ico k₀ b, (∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n)) +
            (∑ i ∈ Finset.Icc k₀ b, u i) * (g (b + 1) - g b) := by
        rw [Finset.sum_Ico_succ_top hkb]
      rw [hIcc_ug, hIcc_u, hIco, hih]
      ring
    · have hkb_eq : k₀ = b + 1 := by omega
      subst hkb_eq
      simp

private lemma mono_le_of_Ico (k₀ b : ℕ) (hk : k₀ ≤ b) (g : ℕ → ℝ)
    (hg_mono : ∀ n ∈ Finset.Ico k₀ b, g n ≤ g (n + 1)) :
    g k₀ ≤ g b := by
  induction b with
  | zero =>
    have h0 : k₀ = 0 := by omega
    rw [h0]
  | succ b ih =>
    by_cases hkb : k₀ ≤ b
    · have ih_step := ih hkb (fun n hn => hg_mono n (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hn).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hn).2⟩))
      exact le_trans ih_step (hg_mono b (Finset.mem_Ico.mpr ⟨hkb, Nat.lt_succ_self b⟩))
    · have hkeq : k₀ = b + 1 := by omega
      rw [hkeq]

private lemma sum_Ico_sub_eq (g : ℕ → ℝ) {k₀ b : ℕ} (hk : k₀ ≤ b) :
    ∑ n ∈ Finset.Ico k₀ b, (g (n + 1) - g n) = g b - g k₀ := by
  induction b with
  | zero =>
    have h0 : k₀ = 0 := by omega
    subst h0
    simp
  | succ b ih =>
    by_cases hkb : k₀ ≤ b
    · rw [Finset.sum_Ico_succ_top hkb, ih hkb]
      ring
    · have hkeq : k₀ = b + 1 := by omega
      subst hkeq
      simp

private lemma abel_bound_monotone {k₀ b : ℕ} (hk : k₀ ≤ b) {u g : ℕ → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hP : ∀ n ∈ Finset.Icc k₀ b, |∑ i ∈ Finset.Icc k₀ n, u i| ≤ M)
    (hg_nonneg : 0 ≤ g k₀) (hg_mono : ∀ n ∈ Finset.Ico k₀ b, g n ≤ g (n + 1)) :
    |∑ n ∈ Finset.Icc k₀ b, u n * g n| ≤ 2 * M * g b := by
  rw [abel_summation_Icc_from k₀ b hk u g]
  have hsub_nonneg : ∀ n ∈ Finset.Ico k₀ b, 0 ≤ g (n + 1) - g n :=
    fun n hn => sub_nonneg.mpr (hg_mono n hn)
  have hterm1 : |(∑ n ∈ Finset.Icc k₀ b, u n) * g b| ≤ M * g b := by
    have hgb : 0 ≤ g b := le_trans hg_nonneg (mono_le_of_Ico k₀ b hk g hg_mono)
    rw [abs_mul, abs_of_nonneg hgb]
    exact mul_le_mul_of_nonneg_right (hP b (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)) hgb
  have hterm2 : |∑ n ∈ Finset.Ico k₀ b, (∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n)| ≤
      M * (g b - g k₀) := by
    calc
      |∑ n ∈ Finset.Ico k₀ b, (∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n)|
          ≤ ∑ n ∈ Finset.Ico k₀ b, |(∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ Finset.Ico k₀ b, |∑ i ∈ Finset.Icc k₀ n, u i| * (g (n + 1) - g n) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [abs_mul, abs_of_nonneg (hsub_nonneg n hn)]
      _ ≤ ∑ n ∈ Finset.Ico k₀ b, M * (g (n + 1) - g n) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn_mem : n ∈ Finset.Icc k₀ b := by
              have h1 := Finset.mem_Ico.mp hn
              exact Finset.mem_Icc.mpr ⟨h1.1, le_of_lt h1.2⟩
            exact mul_le_mul_of_nonneg_right (hP n hn_mem) (hsub_nonneg n hn)
      _ = M * ∑ n ∈ Finset.Ico k₀ b, (g (n + 1) - g n) := by rw [Finset.mul_sum]
      _ = M * (g b - g k₀) := by rw [sum_Ico_sub_eq g hk]
  have htri : |(∑ n ∈ Finset.Icc k₀ b, u n) * g b -
      ∑ n ∈ Finset.Ico k₀ b, (∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n)| ≤
      |(∑ n ∈ Finset.Icc k₀ b, u n) * g b| +
        |∑ n ∈ Finset.Ico k₀ b, (∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n)| :=
    abs_sub _ _
  have hgk : 0 ≤ M * g k₀ := mul_nonneg hM0 hg_nonneg
  linarith

private lemma abel_bound_antitone {k₀ b : ℕ} (hk : k₀ ≤ b) {u g : ℕ → ℝ} {M : ℝ}
    (hP : ∀ n ∈ Finset.Icc k₀ b, |∑ i ∈ Finset.Icc k₀ n, u i| ≤ M)
    (hg_nonneg : 0 ≤ g b) (hg_anti : ∀ n ∈ Finset.Ico k₀ b, g (n + 1) ≤ g n) :
    |∑ n ∈ Finset.Icc k₀ b, u n * g n| ≤ M * g k₀ := by
  rw [abel_summation_Icc_from k₀ b hk u g]
  have hsub_nonneg : ∀ n ∈ Finset.Ico k₀ b, 0 ≤ g n - g (n + 1) :=
    fun n hn => sub_nonneg.mpr (hg_anti n hn)
  have hterm1 : |(∑ n ∈ Finset.Icc k₀ b, u n) * g b| ≤ M * g b := by
    rw [abs_mul, abs_of_nonneg hg_nonneg]
    exact mul_le_mul_of_nonneg_right (hP b (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)) hg_nonneg
  have hterm2 : |∑ n ∈ Finset.Ico k₀ b, (∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n)| ≤
      M * (g k₀ - g b) := by
    calc
      |∑ n ∈ Finset.Ico k₀ b, (∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n)|
          ≤ ∑ n ∈ Finset.Ico k₀ b, |(∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ Finset.Ico k₀ b, |∑ i ∈ Finset.Icc k₀ n, u i| * (g n - g (n + 1)) := by
            apply Finset.sum_congr rfl
            intro n hn
            have hneg : g (n + 1) - g n = -(g n - g (n + 1)) := by ring
            rw [abs_mul, hneg, abs_neg, abs_of_nonneg (hsub_nonneg n hn)]
      _ ≤ ∑ n ∈ Finset.Ico k₀ b, M * (g n - g (n + 1)) := by
            apply Finset.sum_le_sum
            intro n hn
            have hn_mem : n ∈ Finset.Icc k₀ b := by
              have h1 := Finset.mem_Ico.mp hn
              exact Finset.mem_Icc.mpr ⟨h1.1, le_of_lt h1.2⟩
            exact mul_le_mul_of_nonneg_right (hP n hn_mem) (hsub_nonneg n hn)
      _ = M * ∑ n ∈ Finset.Ico k₀ b, (g n - g (n + 1)) := by rw [Finset.mul_sum]
      _ = M * (g k₀ - g b) := by
            have htel : ∑ n ∈ Finset.Ico k₀ b, (g n - g (n + 1)) =
                -(∑ n ∈ Finset.Ico k₀ b, (g (n + 1) - g n)) := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro n _
              ring
            rw [htel, sum_Ico_sub_eq g hk]
            ring
  have htri : |(∑ n ∈ Finset.Icc k₀ b, u n) * g b -
      ∑ n ∈ Finset.Ico k₀ b, (∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n)| ≤
      |(∑ n ∈ Finset.Icc k₀ b, u n) * g b| +
        |∑ n ∈ Finset.Ico k₀ b, (∑ i ∈ Finset.Icc k₀ n, u i) * (g (n + 1) - g n)| :=
    abs_sub _ _
  linarith

private lemma log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ (1 / δ) * x ^ δ := by
  have h1 : δ * Real.log x = Real.log (x ^ δ) := (Real.log_rpow hx δ).symm
  have h2 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  have h3 : δ * Real.log x ≤ x ^ δ := by linarith
  have h4 : Real.log x ≤ x ^ δ / δ := (le_div_iff₀ hδ).mpr (by linarith)
  simpa [div_eq_mul_inv, mul_comm] using h4

private lemma bandCancellation_implies_logBandCancellation :
    BandCancellation → LogBandCancellation := by
  intro hB ε hε
  obtain ⟨C, hC0, hC⟩ := hB (ε / 2) (by linarith)
  let σ : ℝ := 1 / 2 + ε / 2
  have hσ : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have hr_pos : 0 < 1 - (1 / 2 : ℝ) ^ σ :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hσ_pos)
  let K : ℝ := C / (1 - (1 / 2 : ℝ) ^ σ)
  have hK0 : 0 ≤ K := div_nonneg hC0 hr_pos.le
  have hpref := dyadic_prefix_bound (f := fun n => (bandTerm n : ℝ)) hσ hC0 (fun X hX => by
    have hCx := hC X hX
    rw [bandSum, Int.cast_sum] at hCx
    simpa only [σ] using hCx)
  refine ⟨4 * K * (2 / ε), by positivity, fun X hX => ?_⟩
  have hsplit : logBandSum X =
      (∑ n ∈ Finset.Icc 1 X, (bandTerm n : ℝ) * Real.log (n : ℝ)) -
        (∑ n ∈ Finset.Icc 1 (X / 2), (bandTerm n : ℝ) * Real.log (n : ℝ)) := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) (fun n => n ≤ X / 2)
      (fun n => (bandTerm n : ℝ) * Real.log (n : ℝ))
    have hs1 : (Finset.Icc 1 X).filter (fun n => n ≤ X / 2) = Finset.Icc 1 (X / 2) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hs2 : (Finset.Icc 1 X).filter (fun n => ¬ n ≤ X / 2) = Finset.Ioc (X / 2) X := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hs1, hs2] at hpart
    rw [logBandSum]
    linarith
  have hx_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_mono : ∀ n ∈ Finset.Ico 1 X, Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    apply Real.log_le_log hnpos
    exact_mod_cast Nat.le_succ n
  have hb1 : |∑ n ∈ Finset.Icc 1 X, (bandTerm n : ℝ) * Real.log (n : ℝ)| ≤
      2 * (K * (X : ℝ) ^ σ) * Real.log (X : ℝ) := by
    refine abel_bound_monotone hX (mul_nonneg hK0 (Real.rpow_nonneg hx_pos.le σ)) ?_
      (by simp) hlog_mono
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
    have h1 := hpref n hn1
    have h2 : (n : ℝ) ^ σ ≤ (X : ℝ) ^ σ :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnX) hσ_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK0)
  have hb2 : |∑ n ∈ Finset.Icc 1 (X / 2), (bandTerm n : ℝ) * Real.log (n : ℝ)| ≤
      2 * (K * (X : ℝ) ^ σ) * Real.log (X : ℝ) := by
    by_cases hhalf : 1 ≤ X / 2
    · have hhalf_le : X / 2 ≤ X := Nat.div_le_self X 2
      have hhalf_pos : (0 : ℝ) < ((X / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < X / 2)
      have hlog_le : Real.log ((X / 2 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hhalf_pos (by exact_mod_cast hhalf_le)
      have hsub := abel_bound_monotone hhalf (mul_nonneg hK0 (Real.rpow_nonneg hx_pos.le σ))
        (fun n hn => by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnX : n ≤ X := le_trans (Finset.mem_Icc.mp hn).2 hhalf_le
          have h1 := hpref n hn1
          have h2 : (n : ℝ) ^ σ ≤ (X : ℝ) ^ σ :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnX) hσ_pos.le
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hK0))
        (by simp)
        (fun n hn => hlog_mono n (Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hn).1, lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hhalf_le⟩))
      exact hsub.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    · have hhalf0 : X / 2 = 0 := by omega
      rw [hhalf0]
      simp only [Nat.lt_one_iff, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, abs_zero]
      have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
      positivity
  have hlog_bound : Real.log (X : ℝ) ≤ (2 / ε) * (X : ℝ) ^ (ε / 2) := by
    have := log_le_rpow_div hx_pos (by linarith : 0 < ε / 2)
    simpa [one_div, div_eq_mul_inv] using this
  have hexp : (X : ℝ) ^ σ * (X : ℝ) ^ (ε / 2) = (X : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
    rw [← Real.rpow_add hx_pos]
    congr 1
    dsimp [σ]
    ring
  calc
    |logBandSum X| ≤ |∑ n ∈ Finset.Icc 1 X, (bandTerm n : ℝ) * Real.log (n : ℝ)| +
        |∑ n ∈ Finset.Icc 1 (X / 2), (bandTerm n : ℝ) * Real.log (n : ℝ)| := by
          rw [hsplit]; exact abs_sub _ _
    _ ≤ 4 * K * (X : ℝ) ^ σ * Real.log (X : ℝ) := by linarith
    _ ≤ 4 * K * (X : ℝ) ^ σ * ((2 / ε) * (X : ℝ) ^ (ε / 2)) := by
          apply mul_le_mul_of_nonneg_left hlog_bound (by positivity)
    _ = 4 * K * (2 / ε) * (X : ℝ) ^ ((1 / 2 : ℝ) + ε) := by rw [← hexp]; ring

private lemma logBandCancellation_implies_bandCancellation :
    LogBandCancellation → BandCancellation := by
  intro hL ε hε
  obtain ⟨C, hC0, hC⟩ := hL ε hε
  let σ : ℝ := 1 / 2 + ε
  have hσ : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have hr_pos : 0 < 1 - (1 / 2 : ℝ) ^ σ :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hσ_pos)
  let K : ℝ := C / (1 - (1 / 2 : ℝ) ^ σ)
  have hK0 : 0 ≤ K := div_nonneg hC0 hr_pos.le
  let fLog : ℕ → ℝ := fun n => if 2 ≤ n then (bandTerm n : ℝ) * Real.log (n : ℝ) else 0
  have hfLog_band : ∀ Y : ℕ, 1 ≤ Y → |∑ n ∈ Finset.Ioc (Y / 2) Y, fLog n| ≤ C * (Y : ℝ) ^ σ := by
    intro Y hY
    have heq : ∑ n ∈ Finset.Ioc (Y / 2) Y, fLog n = logBandSum Y := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hn).1
        omega
      by_cases h2 : 2 ≤ n
      · simp [fLog, h2]
      · have hn_eq : n = 1 := by omega
        subst hn_eq
        simp [fLog]
    rw [heq]
    exact hC Y hY
  have hpref1 := dyadic_prefix_bound hσ hC0 hfLog_band
  have hpref2 : ∀ Y : ℕ, 2 ≤ Y → |∑ n ∈ Finset.Icc 2 Y, fLog n| ≤ K * (Y : ℝ) ^ σ := by
    intro Y hY
    have hclean : ∑ n ∈ Finset.Icc 1 Y, fLog n = ∑ n ∈ Finset.Icc 2 Y, fLog n := by
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 Y) (fun n => n = 1) fLog
      have hs1 : (Finset.Icc 1 Y).filter (fun n => n = 1) = {1} := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]; omega
      have hs2 : (Finset.Icc 1 Y).filter (fun n => n ≠ 1) = Finset.Icc 2 Y := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hs1, hs2, Finset.sum_singleton] at hpart
      have hf1 : fLog 1 = 0 := by simp [fLog]
      linarith
    rw [← hclean]
    exact hpref1 Y (by omega)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨max 1 (2 * (K / Real.log 2)), le_trans (by norm_num) (le_max_left _ _), fun X hX => ?_⟩
  by_cases hX2 : X < 2
  · have hX1 : X = 1 := by omega
    subst hX1
    have hb1 : |(bandSum 1 : ℝ)| = 1 := by
      have hIoc01 : Finset.Ioc 0 1 = {1} := by decide
      have : bandSum 1 = 1 := by
        simp [bandSum, hIoc01, bandTerm]
      rw [this]
      norm_num
    rw [hb1]
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    exact le_max_left 1 _
  · have h2X : 2 ≤ X := by omega
    have hsplit : (bandSum X : ℝ) =
        (∑ n ∈ Finset.Icc 2 X, (bandTerm n : ℝ)) -
          (∑ n ∈ Finset.Icc 2 (X / 2), (bandTerm n : ℝ)) := by
      have hIoc : Finset.Ioc (X / 2) X = (Finset.Icc 2 X).filter (fun n => ¬ n ≤ X / 2) := by
        ext n
        simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
        omega
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 2 X) (fun n => n ≤ X / 2)
        (fun n => (bandTerm n : ℝ))
      have hs1 : (Finset.Icc 2 X).filter (fun n => n ≤ X / 2) = Finset.Icc 2 (X / 2) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [hs1, ← hIoc] at hpart
      have hsum : (bandSum X : ℝ) = ∑ n ∈ Finset.Ioc (X / 2) X, (bandTerm n : ℝ) := by
        rw [bandSum, Int.cast_sum]
      linarith
    have hrewrite : ∀ n : ℕ, 2 ≤ n → (bandTerm n : ℝ) = fLog n * (1 / Real.log (n : ℝ)) := by
      intro n hn
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      simp only [fLog, hn, ↓reduceIte]
      field_simp [ne_of_gt hlog_pos]
    have hanti : ∀ n ∈ Finset.Ico 2 X,
        (1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤ (1 / Real.log (n : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      exact one_div_le_one_div_of_le hlog_pos (Real.log_le_log hnpos (by exact_mod_cast Nat.le_succ n))
    have hB1 : |∑ n ∈ Finset.Icc 2 X, (bandTerm n : ℝ)| ≤ (K * (X : ℝ) ^ σ) / Real.log 2 := by
      have hsum_eq : ∑ n ∈ Finset.Icc 2 X, (bandTerm n : ℝ) =
          ∑ n ∈ Finset.Icc 2 X, fLog n * (1 / Real.log (n : ℝ)) :=
        Finset.sum_congr rfl (fun n hn => hrewrite n (Finset.mem_Icc.mp hn).1)
      rw [hsum_eq]
      have hlogX : 0 ≤ 1 / Real.log (X : ℝ) := by positivity
      have hb := abel_bound_antitone (g := fun n => 1 / Real.log (n : ℝ)) h2X
        (fun n hn => by
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
          have h1 := hpref2 n hn2
          have h2 : (n : ℝ) ^ σ ≤ (X : ℝ) ^ σ :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnX) hσ_pos.le
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hK0))
        hlogX hanti
      simpa [div_eq_mul_inv, Nat.cast_ofNat] using hb
    have hB2 : |∑ n ∈ Finset.Icc 2 (X / 2), (bandTerm n : ℝ)| ≤ (K * (X : ℝ) ^ σ) / Real.log 2 := by
      by_cases hhalf : 2 ≤ X / 2
      · have hhalf_le : X / 2 ≤ X := Nat.div_le_self X 2
        have hsum_eq : ∑ n ∈ Finset.Icc 2 (X / 2), (bandTerm n : ℝ) =
            ∑ n ∈ Finset.Icc 2 (X / 2), fLog n * (1 / Real.log (n : ℝ)) :=
          Finset.sum_congr rfl (fun n hn => hrewrite n (Finset.mem_Icc.mp hn).1)
        rw [hsum_eq]
        have hlogH : 0 ≤ 1 / Real.log ((X / 2 : ℕ) : ℝ) := by
          have : 1 < ((X / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < X / 2)
          have := Real.log_pos this
          positivity
        have hb := abel_bound_antitone (g := fun n => 1 / Real.log (n : ℝ)) hhalf
          (fun n hn => by
            have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
            have hnX : n ≤ X := le_trans (Finset.mem_Icc.mp hn).2 hhalf_le
            have h1 := hpref2 n hn2
            have h2 : (n : ℝ) ^ σ ≤ (X : ℝ) ^ σ :=
              Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnX) hσ_pos.le
            exact h1.trans (mul_le_mul_of_nonneg_left h2 hK0))
          hlogH
          (fun n hn => hanti n (Finset.mem_Ico.mpr
            ⟨(Finset.mem_Ico.mp hn).1, lt_of_lt_of_le (Finset.mem_Ico.mp hn).2 hhalf_le⟩))
        simpa [div_eq_mul_inv, Nat.cast_ofNat] using hb
      · have hemt : Finset.Icc 2 (X / 2) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
        rw [hemt, Finset.sum_empty, abs_zero]
        have hx0 : 0 ≤ (X : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg X) σ
        positivity
    have hx0 : 0 ≤ (X : ℝ) ^ σ := Real.rpow_nonneg (Nat.cast_nonneg X) σ
    calc
      |(bandSum X : ℝ)| ≤ |∑ n ∈ Finset.Icc 2 X, (bandTerm n : ℝ)| +
          |∑ n ∈ Finset.Icc 2 (X / 2), (bandTerm n : ℝ)| := by
            rw [hsplit]; exact abs_sub _ _
      _ ≤ K * (X : ℝ) ^ σ / Real.log 2 + K * (X : ℝ) ^ σ / Real.log 2 := add_le_add hB1 hB2
      _ = 2 * (K / Real.log 2) * (X : ℝ) ^ σ := by ring
      _ ≤ max 1 (2 * (K / Real.log 2)) * (X : ℝ) ^ σ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hx0

/-- Exact Abel partial summation equivalence:
`SignedCofactorCancellation ↔ BandCancellation`. -/
theorem signedCofactorCancellation_iff_bandCancellation :
    SignedCofactorCancellation ↔ BandCancellation := by
  have hSC : SignedCofactorCancellation ↔ LogBandCancellation := by
    constructor <;> intro h ε hε
    · obtain ⟨C, hC0, hC⟩ := h ε hε
      refine ⟨C, hC0, fun X hX => ?_⟩
      rw [logBandSum_eq_neg_signedCofactorSum, abs_neg]
      exact hC X hX
    · obtain ⟨C, hC0, hC⟩ := h ε hε
      refine ⟨C, hC0, fun X hX => ?_⟩
      have := hC X hX
      rwa [logBandSum_eq_neg_signedCofactorSum, abs_neg] at this
  exact hSC.trans ⟨logBandCancellation_implies_bandCancellation,
    bandCancellation_implies_logBandCancellation⟩

/-! ## 5. Linear lower bound on termwise `√(X/d)` error (`≥ X / 12`) -/

private lemma abs_bandTerm_eq_one {d : ℕ} (hcop : Nat.Coprime d 6) (hsq : Squarefree d) :
    |(bandTerm d : ℝ)| = 1 := by
  have h1 : bandTerm d = ArithmeticFunction.moebius d := by simp [bandTerm, hcop]
  have h2 : |ArithmeticFunction.moebius d| = 1 :=
    ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq
  have h3 : |(bandTerm d : ℝ)| = ((|bandTerm d| : ℤ) : ℝ) := (Int.cast_abs).symm
  rw [h3, h1, h2]
  norm_num

private lemma card_filter_dvd_le (X m : ℕ) (hm : 0 < m) :
    ((Finset.Icc 1 X).filter (fun d => m ∣ d)).card ≤ X / m := by
  have hinj : ∀ a ∈ (Finset.Icc 1 X).filter (fun d => m ∣ d),
      ∀ b ∈ (Finset.Icc 1 X).filter (fun d => m ∣ d), a / m = b / m → a = b := by
    intro a ha b hb hdiv
    have hma : m ∣ a := (Finset.mem_filter.mp ha).2
    have hmb : m ∣ b := (Finset.mem_filter.mp hb).2
    calc
      a = m * (a / m) := (Nat.mul_div_cancel' hma).symm
      _ = m * (b / m) := by rw [hdiv]
      _ = b := Nat.mul_div_cancel' hmb
  have hsub : ((Finset.Icc 1 X).filter (fun d => m ∣ d)).image (fun d => d / m) ⊆
      Finset.Icc 1 (X / m) := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
    have hd_mem := Finset.mem_filter.mp hd
    have hd_rng := Finset.mem_Icc.mp hd_mem.1
    have hm_le : m ≤ d := Nat.le_of_dvd (by omega) hd_mem.2
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hm_le hm, Nat.div_le_div_right hd_rng.2⟩
  calc
    ((Finset.Icc 1 X).filter (fun d => m ∣ d)).card
        = (((Finset.Icc 1 X).filter (fun d => m ∣ d)).image (fun d => d / m)).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (X / m)).card := Finset.card_le_card hsub
    _ = X / m := by simp

private lemma sum_inv_sq_le_tenth (X : ℕ) :
    ∑ k ∈ Finset.Icc 11 X, (1 : ℝ) / ((k : ℝ) * (k : ℝ)) ≤ 1 / 10 := by
  have htel : ∑ k ∈ Finset.Icc 11 X, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 / 10 := by
    by_cases hX : 11 ≤ X
    · have hid : ∑ k ∈ Finset.Icc 11 X, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
          1 / 10 - 1 / (X : ℝ) := by
        induction X with
        | zero => omega
        | succ n ih =>
          by_cases hn : 11 ≤ n
          · rw [Finset.sum_Icc_succ_top (by omega : 11 ≤ n + 1), ih hn]
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            have hnm1 : (n : ℝ) - 1 ≠ 0 := by
              have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
              linarith
            have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast
            field_simp [hn0, hnm1, hn1]
            ring
          · have heq : n + 1 = 11 := by omega
            rw [heq]
            norm_num
      have hx0 : 0 ≤ 1 / (X : ℝ) := by positivity
      linarith
    · have hemt : Finset.Icc 11 X = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hemt, Finset.sum_empty]
      norm_num
  have hle : ∑ k ∈ Finset.Icc 11 X, (1 : ℝ) / ((k : ℝ) * (k : ℝ)) ≤
      ∑ k ∈ Finset.Icc 11 X, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk11 : 11 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      linarith
    have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
      field_simp
      ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  exact hle.trans htel

private lemma prime_ge_five_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    p = 5 ∨ p = 7 ∨ 11 ≤ p := by
  by_cases h11 : 11 ≤ p
  · exact Or.inr (Or.inr h11)
  · have hp_ge2 := hp.two_le
    interval_cases p
    all_goals first
      | exact absurd rfl hp2
      | exact absurd rfl hp3
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact absurd hp (by decide)

private lemma coprime_six_add_mul (k r : ℕ) (hr : Nat.Coprime r 6) :
    Nat.Coprime (6 * k + r) 6 := by
  rw [Nat.Coprime]
  by_contra h
  have hpos : 0 < Nat.gcd (6 * k + r) 6 := Nat.gcd_pos_of_pos_right _ (by norm_num)
  have hgt : 1 < Nat.gcd (6 * k + r) 6 := by omega
  have hdvd1 : Nat.gcd (6 * k + r) 6 ∣ 6 * k + r := Nat.gcd_dvd_left _ _
  have hdvd2 : Nat.gcd (6 * k + r) 6 ∣ 6 := Nat.gcd_dvd_right _ _
  have hdvd_mul : Nat.gcd (6 * k + r) 6 ∣ 6 * k := dvd_mul_of_dvd_left hdvd2 k
  have hdvd_r : Nat.gcd (6 * k + r) 6 ∣ r := (Nat.dvd_add_right hdvd_mul).mp hdvd1
  have hdvd_gcd : Nat.gcd (6 * k + r) 6 ∣ Nat.gcd r 6 := Nat.dvd_gcd hdvd_r hdvd2
  rw [hr.gcd_eq_one] at hdvd_gcd
  have := Nat.le_of_dvd (by norm_num) hdvd_gcd
  omega

private lemma squarefree_coprime_card_ge (X : ℕ) (hX : 20 ≤ X) :
    (X : ℝ) / 12 ≤
      (((Finset.Icc 1 X).filter (fun d => Nat.Coprime d 6 ∧ Squarefree d)).card : ℝ) := by
  let cop := (Finset.Icc 1 X).filter (fun d => Nat.Coprime d 6)
  let good := (Finset.Icc 1 X).filter (fun d => Nat.Coprime d 6 ∧ Squarefree d)
  let bad := cop.filter (fun d => ¬ Squarefree d)
  have hpart : (cop.filter (fun d => Squarefree d)).card +
      (cop.filter (fun d => ¬ Squarefree d)).card = cop.card := by
    have hdisj : Disjoint (cop.filter (fun d => Squarefree d))
        (cop.filter (fun d => ¬ Squarefree d)) :=
      Finset.disjoint_left.mpr (fun d h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2)
    have hunion : (cop.filter (fun d => Squarefree d)) ∪
        (cop.filter (fun d => ¬ Squarefree d)) = cop := by
      ext d
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hgood_eq : cop.filter (fun d => Squarefree d) = good := by
    ext d; simp [cop, good, and_assoc]
  rw [hgood_eq] at hpart
  -- Lower bound `cop.card` via `6k + 1` and `6k + 5` for `k < X / 6`
  have hcop_lb : 2 * (X / 6) ≤ cop.card := by
    let s1 := (Finset.range (X / 6)).image (fun k => 6 * k + 1)
    let s5 := (Finset.range (X / 6)).image (fun k => 6 * k + 5)
    have hdisj : Disjoint s1 s5 := by
      rw [Finset.disjoint_left]
      intro d hd1 hd5
      obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hd1
      obtain ⟨k5, _, hk5⟩ := Finset.mem_image.mp hd5
      omega
    have hs1_sub : s1 ⊆ cop := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      have hk_lt : k < X / 6 := Finset.mem_range.mp hk
      have hle : 6 * k + 1 ≤ X := by
        have h6 : 6 * (k + 1) ≤ 6 * (X / 6) := Nat.mul_le_mul_left 6 hk_lt
        have hdiv : 6 * (X / 6) ≤ X := Nat.mul_div_le X 6
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩
      exact coprime_six_add_mul k 1 (by norm_num)
    have hs5_sub : s5 ⊆ cop := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      have hk_lt : k < X / 6 := Finset.mem_range.mp hk
      have hle : 6 * k + 5 ≤ X := by
        have h6 : 6 * (k + 1) ≤ 6 * (X / 6) := Nat.mul_le_mul_left 6 hk_lt
        have hdiv : 6 * (X / 6) ≤ X := Nat.mul_div_le X 6
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩
      exact coprime_six_add_mul k 5 (by norm_num)
    have hs1_card : s1.card = X / 6 := by
      dsimp only [s1]
      rw [Finset.card_image_of_injective (Finset.range (X / 6)) (fun a b hab => by omega)]
      exact Finset.card_range _
    have hs5_card : s5.card = X / 6 := by
      dsimp only [s5]
      rw [Finset.card_image_of_injective (Finset.range (X / 6)) (fun a b hab => by omega)]
      exact Finset.card_range _
    have hsub : s1 ∪ s5 ⊆ cop := Finset.union_subset hs1_sub hs5_sub
    calc
      2 * (X / 6) = s1.card + s5.card := by rw [hs1_card, hs5_card]; omega
      _ = (s1 ∪ s5).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ cop.card := Finset.card_le_card hsub
  -- Upper bound `bad.card` by union over `p = 5`, `p = 7`, and `11 ≤ k ≤ X`
  have hbad_sub : bad ⊆
      ((Finset.Icc 1 X).filter (fun d => 25 ∣ d)) ∪
        (((Finset.Icc 1 X).filter (fun d => 49 ∣ d)) ∪
          (Finset.Icc 11 X).biUnion (fun k => (Finset.Icc 1 X).filter (fun d => k * k ∣ d))) := by
    intro d hd
    have hd_cop := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
    have hd_rng := hd_cop.1
    have hcop6 := hd_cop.2
    have hnsq := (Finset.mem_filter.mp hd).2
    have hex : ∃ p, p.Prime ∧ p * p ∣ d := by
      by_contra hnone
      apply hnsq
      exact Nat.squarefree_iff_prime_squarefree.mpr (fun p hp hdvd => hnone ⟨p, hp, hdvd⟩)
    obtain ⟨p, hp, hpp_dvd⟩ := hex
    have hp_dvd : p ∣ d := dvd_trans (dvd_mul_left p p) hpp_dvd
    have hp2 : p ≠ 2 := by
      intro h2; subst h2
      have hgcd : 2 ∣ Nat.gcd d 6 := Nat.dvd_gcd hp_dvd (by norm_num)
      rw [hcop6.gcd_eq_one] at hgcd
      omega
    have hp3 : p ≠ 3 := by
      intro h3; subst h3
      have hgcd : 3 ∣ Nat.gcd d 6 := Nat.dvd_gcd hp_dvd (by norm_num)
      rw [hcop6.gcd_eq_one] at hgcd
      omega
    rcases prime_ge_five_cases hp hp2 hp3 with rfl | rfl | hp11
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd_rng, by simpa using hpp_dvd⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd_rng, by simpa using hpp_dvd⟩))
    · have hp_le : p ≤ X := by
        have hpos : 0 < d := (Finset.mem_Icc.mp hd_rng).1
        have h1 : p * p ≤ d := Nat.le_of_dvd hpos hpp_dvd
        have h2 : p ≤ p * p := Nat.le_mul_of_pos_right p hp.pos
        exact le_trans h2 (le_trans h1 (Finset.mem_Icc.mp hd_rng).2)
      refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp11, hp_le⟩,
        Finset.mem_filter.mpr ⟨hd_rng, hpp_dvd⟩⟩
  have hbad_ub_nat : bad.card ≤
      X / 25 + X / 49 + ∑ k ∈ Finset.Icc 11 X, (X / (k * k)) := by
    have h1 := Finset.card_le_card hbad_sub
    have h2 := Finset.card_union_le ((Finset.Icc 1 X).filter (fun d => 25 ∣ d))
      (((Finset.Icc 1 X).filter (fun d => 49 ∣ d)) ∪
        (Finset.Icc 11 X).biUnion (fun k => (Finset.Icc 1 X).filter (fun d => k * k ∣ d)))
    have h3 := Finset.card_union_le ((Finset.Icc 1 X).filter (fun d => 49 ∣ d))
      ((Finset.Icc 11 X).biUnion (fun k => (Finset.Icc 1 X).filter (fun d => k * k ∣ d)))
    have h4 : ((Finset.Icc 11 X).biUnion
        (fun k => (Finset.Icc 1 X).filter (fun d => k * k ∣ d))).card ≤
        ∑ k ∈ Finset.Icc 11 X, (X / (k * k)) := by
      refine Finset.card_biUnion_le.trans ?_
      apply Finset.sum_le_sum
      intro k hk
      have hk_pos : 0 < k * k := by
        have : 11 ≤ k := (Finset.mem_Icc.mp hk).1
        positivity
      exact card_filter_dvd_le X (k * k) hk_pos
    have c25 := card_filter_dvd_le X 25 (by norm_num)
    have c49 := card_filter_dvd_le X 49 (by norm_num)
    omega
  have hbad_ub : (bad.card : ℝ) ≤ (X : ℝ) / 6 := by
    have hbad_cast : (bad.card : ℝ) ≤
        ((X / 25 : ℕ) : ℝ) + ((X / 49 : ℕ) : ℝ) +
          ∑ k ∈ Finset.Icc 11 X, ((X / (k * k) : ℕ) : ℝ) := by
      exact_mod_cast hbad_ub_nat
    have hdiv_le : ∀ m : ℕ, 0 < m → ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
      intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      rw [le_div_iff₀ hm_pos]
      exact_mod_cast Nat.div_mul_le_self X m
    have h25 := hdiv_le 25 (by norm_num)
    have h49 := hdiv_le 49 (by norm_num)
    have hkk : ∑ k ∈ Finset.Icc 11 X, ((X / (k * k) : ℕ) : ℝ) ≤
        (X : ℝ) * ∑ k ∈ Finset.Icc 11 X, (1 : ℝ) / ((k : ℝ) * (k : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hk11 : 11 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpos : 0 < k * k := by positivity
      calc
        ((X / (k * k) : ℕ) : ℝ) ≤ (X : ℝ) / ((k * k : ℕ) : ℝ) := hdiv_le (k * k) hpos
        _ = (X : ℝ) * ((1 : ℝ) / ((k : ℝ) * (k : ℝ))) := by
              push_cast; ring
    have hx_nonneg : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
    have hsum10 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_tenth X) hx_nonneg
    norm_num at h25 h49
    linarith
  have hcop_real : ((X : ℝ) - 5) / 3 ≤ (cop.card : ℝ) := by
    have hdiv : X - 5 ≤ 6 * (X / 6) := by
      have h := Nat.div_add_mod X 6
      have hm := Nat.mod_lt X (by norm_num : 0 < 6)
      omega
    have hdivR : (X : ℝ) - 5 ≤ 6 * ((X / 6 : ℕ) : ℝ) := by
      have : (X : ℝ) ≤ 6 * ((X / 6 : ℕ) : ℝ) + 5 := by exact_mod_cast (by omega : X ≤ 6 * (X / 6) + 5)
      linarith
    have hcop_cast : (2 : ℝ) * ((X / 6 : ℕ) : ℝ) ≤ (cop.card : ℝ) := by exact_mod_cast hcop_lb
    linarith
  have hpartR : (good.card : ℝ) + (bad.card : ℝ) = (cop.card : ℝ) := by exact_mod_cast hpart
  have hX_real : (20 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  linarith

/-- Linear lower bound on termwise `√(X/d)` error:
`(X : ℝ) / 12 ≤ ∑ d ∈ Finset.Icc 1 X, |(bandTerm d : ℝ)| * Real.sqrt ((X : ℝ) / d)`
for every `X ≥ 1`. -/
theorem termwise_sqrt_cofactor_sum_ge_linear (X : ℕ) (hX : 1 ≤ X) :
    (X : ℝ) / 12 ≤
      ∑ d ∈ Finset.Icc 1 X, |(bandTerm d : ℝ)| * Real.sqrt ((X : ℝ) / (d : ℝ)) := by
  let f : ℕ → ℝ := fun d => |(bandTerm d : ℝ)| * Real.sqrt ((X : ℝ) / (d : ℝ))
  have hf_nonneg : ∀ d ∈ Finset.Icc 1 X, 0 ≤ f d := by
    intro d _
    exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  by_cases hsmall : X ≤ 144
  · have h1mem : 1 ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨le_rfl, hX⟩
    have hf1_le : f 1 ≤ ∑ d ∈ Finset.Icc 1 X, f d :=
      Finset.single_le_sum hf_nonneg h1mem
    have hf1_eq : f 1 = Real.sqrt (X : ℝ) := by
      have hb1 : |(bandTerm 1 : ℝ)| = 1 := abs_bandTerm_eq_one (by norm_num) squarefree_one
      simp [f, hb1]
    have hsq_le : ((X : ℝ) / 12) ^ 2 ≤ (X : ℝ) := by
      have hx0 : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
      have hx144 : (X : ℝ) ≤ 144 := by exact_mod_cast hsmall
      nlinarith
    have hsqrt : (X : ℝ) / 12 ≤ Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (X : ℝ) / 12)]
      exact Real.sqrt_le_sqrt hsq_le
    exact hsqrt.trans (hf1_eq ▸ hf1_le)
  · have hbig : 20 ≤ X := by omega
    let good := (Finset.Icc 1 X).filter (fun d => Nat.Coprime d 6 ∧ Squarefree d)
    have hgood_sub : good ⊆ Finset.Icc 1 X := Finset.filter_subset _ _
    have hones : (good.card : ℝ) ≤ ∑ d ∈ good, f d := by
      calc
        (good.card : ℝ) = ∑ _d ∈ good, (1 : ℝ) := by simp
        _ ≤ ∑ d ∈ good, f d := by
            apply Finset.sum_le_sum
            intro d hd
            have hd_mem := Finset.mem_filter.mp hd
            have hd_rng := Finset.mem_Icc.mp hd_mem.1
            have hb : |(bandTerm d : ℝ)| = 1 :=
              abs_bandTerm_eq_one hd_mem.2.1 hd_mem.2.2
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_rng.1
            have hd_le : (d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hd_rng.2
            have hdiv : 1 ≤ (X : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr hd_le
            have hsqrt1 : 1 ≤ Real.sqrt ((X : ℝ) / (d : ℝ)) := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt hdiv
            simpa [f, hb] using hsqrt1
    have hsum_le : ∑ d ∈ good, f d ≤ ∑ d ∈ Finset.Icc 1 X, f d :=
      Finset.sum_le_sum_of_subset_of_nonneg hgood_sub (fun d hd _ => hf_nonneg d hd)
    exact (squarefree_coprime_card_ge X hbig).trans (hones.trans hsum_le)

end PrimeConvolutionStage2

#print axioms PrimeConvolutionStage2.moebius_mul_vonMangoldt_eq_neg_mul_log
#print axioms PrimeConvolutionStage2.logBandSum_eq_neg_signedCofactorSum
#print axioms PrimeConvolutionStage2.signedCofactorCancellation_iff_bandCancellation
#print axioms PrimeConvolutionStage2.termwise_sqrt_cofactor_sum_ge_linear
