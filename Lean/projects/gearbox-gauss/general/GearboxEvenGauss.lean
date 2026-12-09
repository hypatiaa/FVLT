import GearboxMetaplecticGeneral
import GearboxGauss720
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Universal Even-Wheel Gearbox Gauss Identity & Proposition 8.39 Order-Two Sign

Proves unconditionally (zero RH, GRH, or ERH assumptions) for every even integer `n ≥ 2`
and every factorial shell `k! ≥ 2` (`k ≥ 2`):
- `gauss_even`: `G n = exp (π * i / 4) * √n` via the Landsberg-Schaar double Poisson-summation limit;
- `U_cube_even`: `(U n) ^ 3 = exp (π * i / 4) • 1`;
- `U_pow_twelve_even`: `(U n) ^ 12 = -1`;
- `U_prop839_sign_even`: `(U n) ^ 12 = (omega n ^ (n / 2)) • 1`;
- `U_pow_twentyfour_even`: `(U n) ^ 24 = 1`;
- `U_factorial_prop839_sign`: simultaneous universal Prop 8.39 sign on every factorial shell `k!`;
- `metaplectic_order_two_kernel_even`: order-two scalar kernel element `(U n)^12` intertwining `1 ∈ SL(2, ℤ)`;
- `gauss720_of_gauss_even`: clean 3-line recovery of `G 720 = 6 (1 + i) √10`.
-/

noncomputable section

namespace Ratioque.GearboxGauss

open Complex Filter Real
open scoped BigOperators Topology

section AnalyticHelpers

private theorem ofReal_pos_mul_cpow {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) (r : ℂ) :
    ((a : ℂ) * z) ^ r = (a : ℂ) ^ r * z ^ r := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hz), Complex.log_ofReal_mul ha hz,
    add_mul, Complex.exp_add, Complex.ofReal_log ha.le, ← Complex.cpow_def_of_ne_zero ha0,
    ← Complex.cpow_def_of_ne_zero hz]

private def intPosNegEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl m => (m : ℤ)
    | Sum.inr m => -((m + 1 : ℕ) : ℤ)
  invFun k := if 0 ≤ k then Sum.inl k.toNat else Sum.inr ((-k - 1).toNat)
  left_inv x := by
    cases x with
    | inl m => simp
    | inr m =>
      dsimp only
      split_ifs with h
      · omega
      · congr 1
        omega
  right_inv k := by
    dsimp only
    split_ifs with h
    · exact Int.toNat_of_nonneg h
    · have hnn : 0 ≤ -k - 1 := by omega
      have hcast : (((-k - 1).toNat : ℕ) : ℤ) = -k - 1 := Int.toNat_of_nonneg hnn
      dsimp only
      omega

private lemma natAbs_le_sq_real (k : ℤ) : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
  have h1 : k.natAbs ≤ k.natAbs ^ 2 := Nat.le_self_pow (by decide) k.natAbs
  have hnat : (k.natAbs : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
    have hZ : ((k.natAbs : ℤ) : ℝ) = |(k : ℝ)| := by
      have h0 : (k.natAbs : ℤ) = |k| := Int.natCast_natAbs k
      rw [h0, Int.cast_abs]
    calc
      (k.natAbs : ℝ) ^ 2 = ((k.natAbs : ℤ) : ℝ) ^ 2 := by norm_cast
      _ = |(k : ℝ)| ^ 2 := by rw [hZ]
      _ = (k : ℝ) ^ 2 := sq_abs (k : ℝ)
  calc
    (k.natAbs : ℝ) ≤ ((k.natAbs ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (k.natAbs : ℝ) ^ 2 := by push_cast; rfl
    _ = (k : ℝ) ^ 2 := hnat

private lemma summable_exp_neg_mul_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℤ => r ^ k.natAbs) := by
  rw [← intPosNegEquiv.summable_iff]
  let f : ℕ ⊕ ℕ → ℝ := fun c => r ^ (intPosNegEquiv c).natAbs
  change Summable f
  have hs1 : Summable (fun m : ℕ => r ^ m) := summable_geometric_of_lt_one hr0 hr1
  have hs2 : Summable (fun m : ℕ => r ^ (m + 1)) := hs1.comp_injective Nat.succ_injective
  have hL : (f ∘ Sum.inl) = fun m : ℕ => r ^ m := by
    ext m
    dsimp [f, intPosNegEquiv]
  have hR : (f ∘ Sum.inr) = fun m : ℕ => r ^ (m + 1) := by
    ext m
    dsimp [f, intPosNegEquiv]
    have hneg : (-((m : ℤ) + 1)).natAbs = m + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hneg]
  have hs1' : Summable (f ∘ Sum.inl) := hL ▸ hs1
  have hs2' : Summable (f ∘ Sum.inr) := hR ▸ hs2
  exact (hs1'.hasSum.sum hs2'.hasSum).summable

private lemma summable_tail_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else r ^ k.natAbs) := by
  refine Summable.of_nonneg_of_le
    (fun k => by split_ifs <;> [exact le_rfl; exact pow_nonneg hr0 _])
    (fun k => by split_ifs <;> [exact pow_nonneg hr0 _; exact le_rfl])
    (summable_exp_neg_mul_natAbs hr0 hr1)

private lemma tsum_tail_bound_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else r ^ k.natAbs) = 2 * (r / (1 - r)) := by
  let g : ℤ → ℝ := fun k => if k = 0 then 0 else r ^ k.natAbs
  have hg : Summable g := summable_tail_bound hr0 hr1
  rw [← intPosNegEquiv.tsum_eq g]
  have hg' : Summable (g ∘ intPosNegEquiv) := intPosNegEquiv.summable_iff.mpr hg
  have h1 : Summable ((g ∘ intPosNegEquiv) ∘ Sum.inl) := hg'.comp_injective Sum.inl_injective
  have h2 : Summable ((g ∘ intPosNegEquiv) ∘ Sum.inr) := hg'.comp_injective Sum.inr_injective
  change (∑' c : ℕ ⊕ ℕ, (g ∘ intPosNegEquiv) c) = _
  rw [Summable.tsum_sum h1 h2]
  have hpos : (∑' m : ℕ, g (intPosNegEquiv (Sum.inl m))) = r / (1 - r) := by
    have hsplit : (∑' m : ℕ, g (intPosNegEquiv (Sum.inl m))) =
        g (intPosNegEquiv (Sum.inl 0)) + ∑' m : ℕ, g (intPosNegEquiv (Sum.inl (m + 1))) :=
      h1.tsum_eq_zero_add
    rw [hsplit]
    have hz : g (intPosNegEquiv (Sum.inl 0)) = 0 := by simp [g, intPosNegEquiv]
    have hrest : (fun m : ℕ => g (intPosNegEquiv (Sum.inl (m + 1)))) = fun m : ℕ => r * r ^ m := by
      ext m
      dsimp [g, intPosNegEquiv]
      have hne : ((m : ℤ) + 1) ≠ 0 := by omega
      have hnat : ((m : ℤ) + 1).natAbs = m + 1 := by
        rw [← Nat.cast_one, ← Nat.cast_add, Int.natAbs_natCast]
      simp only [hne, ↓reduceIte]
      rw [hnat, pow_succ']
    rw [hz, zero_add, hrest, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hneg : (∑' m : ℕ, g (intPosNegEquiv (Sum.inr m))) = r / (1 - r) := by
    have hrest : (fun m : ℕ => g (intPosNegEquiv (Sum.inr m))) = fun m : ℕ => r * r ^ m := by
      ext m
      dsimp [g, intPosNegEquiv]
      have hneg' : -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) := by
        rw [← Nat.cast_one, ← Nat.cast_add]
      have hne : -((m : ℤ) + 1) ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      rw [hneg', Int.natAbs_neg, Int.natAbs_natCast, pow_succ']
    rw [hrest, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  change (∑' m : ℕ, g (intPosNegEquiv (Sum.inl m))) +
      (∑' m : ℕ, g (intPosNegEquiv (Sum.inr m))) = 2 * (r / (1 - r))
  rw [hpos, hneg]
  ring

private lemma summable_exp_quadratic_decay (C : ℝ) (hC : 0 < C) (φ : ℤ → ℝ) :
    Summable (fun k : ℤ => Complex.exp (-((C : ℂ) * (k : ℂ) ^ 2) + Complex.I * (φ k : ℂ))) := by
  let r := Real.exp (-C)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hC)
  refine Summable.of_norm_bounded (summable_exp_neg_mul_natAbs hr0 hr1) ?_
  intro k
  rw [Complex.norm_exp]
  have hre : (-((C : ℂ) * (k : ℂ) ^ 2) + Complex.I * (φ k : ℂ)).re = -C * (k : ℝ) ^ 2 := by
    simp [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re]
    norm_cast
    simp
  rw [hre]
  calc
    Real.exp (-C * (k : ℝ) ^ 2) ≤ Real.exp ((k.natAbs : ℝ) * (-C)) := by
      apply Real.exp_le_exp.mpr
      have hle := natAbs_le_sq_real k
      nlinarith
    _ = r ^ k.natAbs := Real.exp_nat_mul (-C) k.natAbs

private theorem tsum_exp_neg_div_tendsto_one (C : ℝ) (hC : 0 < C) (φ : ℤ → ℝ) (hφ : φ 0 = 0) :
    Tendsto
      (fun ε : ℝ => ∑' k : ℤ, Complex.exp (-(((C / ε : ℝ) : ℂ) * (k : ℂ) ^ 2) + Complex.I * (φ k : ℂ)))
      (𝓝[>] 0) (𝓝 1) := by
  let term : ℝ → ℤ → ℂ :=
    fun ε k => Complex.exp (-(((C / ε : ℝ) : ℂ) * (k : ℂ) ^ 2) + Complex.I * (φ k : ℂ))
  let delta0 : ℤ → ℂ := fun k => if k = 0 then 1 else 0
  have hdelta_sum : Summable delta0 := (hasSum_ite_eq 0 (1 : ℂ)).summable
  have hdelta_tsum : (∑' k : ℤ, delta0 k) = 1 := tsum_ite_eq 0 (fun _ => (1 : ℂ))
  have hbound : Tendsto (fun ε : ℝ => 2 * (Real.exp (-C / ε) / (1 - Real.exp (-C / ε)))) (𝓝[>] 0) (𝓝 0) := by
    have hexp_lim : Tendsto (fun ε : ℝ => Real.exp (-C / ε)) (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun ε : ℝ => -C * ε⁻¹) (𝓝[>] 0) Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hC) tendsto_inv_nhdsGT_zero
      have hcomp : Tendsto (fun ε : ℝ => Real.exp (-C * ε⁻¹)) (𝓝[>] 0) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hdiv
      convert hcomp using 1
      ext ε
      rw [neg_div, div_eq_mul_inv, neg_mul]
    have hcalc : Tendsto (fun ε : ℝ => 2 * (Real.exp (-C / ε) / (1 - Real.exp (-C / ε))))
        (𝓝[>] 0) (𝓝 (2 * (0 / (1 - 0)))) :=
      (tendsto_const_nhds.mul (hexp_lim.div (tendsto_const_nhds.sub hexp_lim) (by norm_num)))
    simpa using hcalc
  rw [Metric.tendsto_nhds] at *
  intro δ hδ
  have hbound_ev := hbound δ hδ
  filter_upwards [self_mem_nhdsWithin, hbound_ev] with ε hε_pos hε_lt
  have hε : 0 < ε := hε_pos
  have hCe : 0 < C / ε := div_pos hC hε
  have hterm_sum : Summable (term ε) := summable_exp_quadratic_decay (C / ε) hCe φ
  have hsub : (∑' k : ℤ, term ε k) - 1 = ∑' k : ℤ, (term ε k - delta0 k) := by
    rw [← hdelta_tsum, hterm_sum.tsum_sub hdelta_sum]
  let r := Real.exp (-C / ε)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hC) hε)
  have hnorm_le (k : ℤ) : ‖term ε k - delta0 k‖ ≤ if k = 0 then (0 : ℝ) else r ^ k.natAbs := by
    by_cases hk : k = 0
    · subst hk
      simp [term, delta0, hφ]
    · simp only [delta0, ite_eq_right hk, sub_zero, term, Complex.norm_exp]
      have hre : (-(((C / ε : ℝ) : ℂ) * (k : ℂ) ^ 2) + Complex.I * (φ k : ℂ)).re =
          -(C / ε) * (k : ℝ) ^ 2 := by
        simp [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re]
        norm_cast
        simp
      rw [hre]
      calc
        Real.exp (-(C / ε) * (k : ℝ) ^ 2) ≤ Real.exp ((k.natAbs : ℝ) * (-C / ε)) := by
          apply Real.exp_le_exp.mpr
          have hle := natAbs_le_sq_real k
          have : -(C / ε) = -C / ε := by ring
          nlinarith
        _ = r ^ k.natAbs := Real.exp_nat_mul (-C / ε) k.natAbs
  have hdiff_norm_sum : Summable (fun k : ℤ => ‖term ε k - delta0 k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hnorm_le (summable_tail_bound hr0 hr1)
  have hdist : dist (∑' k : ℤ, term ε k) 1 ≤ 2 * (r / (1 - r)) := by
    rw [dist_eq_norm, hsub]
    calc
      ‖∑' k : ℤ, (term ε k - delta0 k)‖ ≤ ∑' k : ℤ, ‖term ε k - delta0 k‖ :=
        norm_tsum_le_tsum_norm hdiff_norm_sum
      _ ≤ ∑' k : ℤ, (if k = 0 then (0 : ℝ) else r ^ k.natAbs) :=
        Summable.tsum_le_tsum hnorm_le hdiff_norm_sum (summable_tail_bound hr0 hr1)
      _ = 2 * (r / (1 - r)) := tsum_tail_bound_eq hr0 hr1
  have hnonneg : 0 ≤ 2 * (r / (1 - r)) := by
    have : 0 < 1 - r := sub_pos.mpr hr1
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hε_lt
  exact lt_of_le_of_lt hdist hε_lt

private theorem residue_class_theta_limit (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    Tendsto
      (fun ε : ℝ => (Real.sqrt ε : ℂ) * ∑' m : ℤ, Complex.exp (-Real.pi * ε * ((n : ℂ) * m + j.val) ^ 2))
      (𝓝[>] 0) (𝓝 ((n : ℂ)⁻¹)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_c : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlim_one :
      Tendsto (fun ε : ℝ => (n : ℂ)⁻¹ *
          ∑' m : ℤ, Complex.exp (-(((Real.pi / (n : ℝ) ^ 2 / ε : ℝ) : ℂ) * (m : ℂ) ^ 2) +
            Complex.I * (((-2 * Real.pi * (j.val : ℝ) / (n : ℝ) : ℝ) * (m : ℝ) : ℝ) : ℂ)))
        (𝓝[>] 0) (𝓝 ((n : ℂ)⁻¹ * 1)) := by
    refine tendsto_const_nhds.mul (tsum_exp_neg_div_tendsto_one (Real.pi / (n : ℝ) ^ 2)
      (div_pos Real.pi_pos (sq_pos_of_pos hn_pos))
      (fun m => (-2 * Real.pi * (j.val : ℝ) / (n : ℝ)) * (m : ℝ)) (by simp))
  rw [mul_one] at hlim_one
  refine hlim_one.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε_pos
  have hε : 0 < ε := hε_pos
  let a' : ℂ := (((ε * (n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)
  let b' : ℂ := -(Complex.I * (j.val : ℂ) / (n : ℂ))
  have ha' : 0 < a'.re := by
    simp only [a', Complex.ofReal_re]
    positivity
  have hpois := Complex.tsum_exp_neg_quadratic ha' b'
  have hsqrt_inv : (1 : ℂ) / a' ^ (1 / 2 : ℂ) = (Real.sqrt ε : ℂ) * (n : ℂ) := by
    have hpos_val : 0 < (ε * (n : ℝ) ^ 2)⁻¹ := inv_pos.mpr (mul_pos hε (sq_pos_of_pos hn_pos))
    have hcpow : a' ^ (1 / 2 : ℂ) = (Real.sqrt ((ε * (n : ℝ) ^ 2)⁻¹) : ℂ) := by
      have : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      rw [← this, ← Complex.ofReal_cpow hpos_val.le, ← Real.sqrt_eq_rpow]
    rw [hcpow, Real.sqrt_inv, Real.sqrt_mul hε.le, Real.sqrt_sq hn_pos.le]
    push_cast
    have hsε : (Real.sqrt ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
    field_simp
  have hlhs_eq : (∑' m : ℤ, Complex.exp (-Real.pi * a' * (m : ℂ) ^ 2 + 2 * Real.pi * b' * (m : ℂ))) =
      ∑' m : ℤ, Complex.exp (-(((Real.pi / (n : ℝ) ^ 2 / ε : ℝ) : ℂ) * (m : ℂ) ^ 2) +
        Complex.I * (((-2 * Real.pi * (j.val : ℝ) / (n : ℝ) : ℝ) * (m : ℝ) : ℝ) : ℂ)) := by
    congr 1; ext m; congr 1
    simp only [a', b']
    push_cast
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    field_simp
  have hrhs_eq : (∑' m : ℤ, Complex.exp (-Real.pi / a' * ((m : ℂ) + Complex.I * b') ^ 2)) =
      ∑' m : ℤ, Complex.exp (-Real.pi * ε * ((n : ℂ) * m + j.val) ^ 2) := by
    congr 1; ext m; congr 1
    simp only [a', b']
    push_cast
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [← hlhs_eq, hpois, hsqrt_inv, hrhs_eq]
  have hn0 : (n : ℂ) ≠ 0 := hn_c
  field_simp

private def divModEquiv (n : ℕ) (hn : 2 ≤ n) : Fin n × ℤ ≃ ℤ where
  toFun p := (n : ℤ) * p.2 + (p.1.val : ℤ)
  invFun k :=
    (⟨(k % (n : ℤ)).toNat, by
      have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hnP : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
      have h1 := Int.emod_nonneg k hn0
      have h2 := Int.emod_lt_of_pos k hnP
      omega⟩, k / (n : ℤ))
  left_inv p := by
    rcases p with ⟨j, m⟩
    have hnP : (0 : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : 0 < n)
    have hmod : ((n : ℤ) * m + (j.val : ℤ)) % (n : ℤ) = (j.val : ℤ) := by
      rw [Int.add_comm, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast j.isLt)]
    have hdiv : ((n : ℤ) * m + (j.val : ℤ)) / (n : ℤ) = m := by
      rw [Int.mul_add_ediv_left _ _ hnP.ne', Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast j.isLt),
        add_zero]
    ext
    · simp only [hmod, Int.toNat_natCast]
    · simp only [hdiv]
  right_inv k := by
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn0
    simp only [Int.toNat_of_nonneg hnn]
    exact Int.mul_ediv_add_emod k n

private theorem lhs_gauss_limit (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    Tendsto
      (fun ε : ℝ => (Real.sqrt ε : ℂ) * ∑' k : ℤ, Complex.exp (-Real.pi * ((ε : ℂ) - Complex.I / n) * (k : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (G n / n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnotodd : n % 2 ≠ 1 := by
    rcases heven with ⟨m, rfl⟩
    omega
  have hsum_fin : Tendsto
      (fun ε : ℝ => ∑ j : Fin n,
        tau n ^ (j.val ^ 2) *
          ((Real.sqrt ε : ℂ) * ∑' m : ℤ, Complex.exp (-Real.pi * ε * ((n : ℂ) * m + j.val) ^ 2)))
      (𝓝[>] 0) (𝓝 (∑ j : Fin n, tau n ^ (j.val ^ 2) * (n : ℂ)⁻¹)) :=
    tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_const_nhds.mul (residue_class_theta_limit n hn j)
  have hlim_eq : (∑ j : Fin n, tau n ^ (j.val ^ 2) * (n : ℂ)⁻¹) = G n / n := by
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    rfl
  rw [hlim_eq] at hsum_fin
  refine hsum_fin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε_pos
  have hε : 0 < ε := hε_pos
  let f : ℤ → ℂ := fun k => Complex.exp (-Real.pi * ((ε : ℂ) - Complex.I / n) * (k : ℂ) ^ 2)
  have hf_sum : Summable f := by
    have hC : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
    have hs := summable_exp_quadratic_decay (Real.pi * ε) hC
      (fun k => (Real.pi / (n : ℝ)) * (k : ℝ) ^ 2)
    convert hs using 1
    ext k
    dsimp only [f]
    congr 1
    push_cast
    ring
  have hprod_sum : Summable (fun p : Fin n × ℤ => f (divModEquiv n hn p)) :=
    (divModEquiv n hn).summable_iff.mpr hf_sum
  rw [← (divModEquiv n hn).tsum_eq f, hprod_sum.tsum_prod, tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hterm (m : ℤ) : f (divModEquiv n hn (j, m)) =
      tau n ^ (j.val ^ 2) * Complex.exp (-Real.pi * ε * ((n : ℂ) * m + j.val) ^ 2) := by
    have htau_pow : Complex.exp (Real.pi * Complex.I * (((j.val : ℤ) + (n : ℤ) * m : ℤ) : ℂ) ^ 2 / n) =
        tau n ^ (j.val ^ 2) := by
      have htau_e : tau n = Complex.exp (Real.pi * Complex.I / n) := by rw [tau, ite_eq_right hnotodd]
      have hper := tau_sq_periodic_z n hn (j.val : ℤ) m
      rw [← zpow_natCast (tau n) (j.val ^ 2),
        show ((j.val ^ 2 : ℕ) : ℤ) = (j.val : ℤ) ^ 2 by push_cast; ring, ← hper,
        htau_e, ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    simp only [f, divModEquiv, Equiv.coe_fn_mk]
    have hexp_split : -Real.pi * ((ε : ℂ) - Complex.I / n) * ((((n : ℤ) * m + (j.val : ℤ) : ℤ) : ℂ)) ^ 2 =
        Real.pi * Complex.I * (((j.val : ℤ) + (n : ℤ) * m : ℤ) : ℂ) ^ 2 / n +
          (-Real.pi * ε * ((n : ℂ) * m + j.val) ^ 2) := by
      push_cast
      ring
    rw [hexp_split, Complex.exp_add, htau_pow]
  simp_rw [hterm, tsum_mul_left]
  ring

private theorem rhs_gauss_limit (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    Tendsto
      (fun ε : ℝ => (Real.sqrt ε : ℂ) * ∑' k : ℤ, Complex.exp (-Real.pi * ((ε : ℂ) - Complex.I / n) * (k : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 (Complex.exp (Real.pi * Complex.I / 4) / (Real.sqrt n : ℂ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_c : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let aFn : ℝ → ℂ := fun ε => (ε : ℂ) - Complex.I / (n : ℂ)
  let zFn : ℝ → ℂ := fun ε => -(Complex.I * (n : ℂ)) / aFn ε
  have ha_lim : Tendsto aFn (𝓝[>] 0) (𝓝 (-(Complex.I / (n : ℂ)))) := by
    have h0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [aFn, zero_sub] using h0.sub tendsto_const_nhds
  have hz_lim : Tendsto zFn (𝓝[>] 0) (𝓝 ((n : ℂ) ^ 2)) := by
    have ha_ne : -(Complex.I / (n : ℂ)) ≠ 0 := by
      simp [Complex.I_ne_zero, hn_c]
    have hconst : Tendsto (fun _ : ℝ => -(Complex.I * (n : ℂ))) (𝓝[>] 0) (𝓝 (-(Complex.I * (n : ℂ)))) :=
      tendsto_const_nhds
    have hq := hconst.div ha_lim ha_ne
    have hval : -(Complex.I * (n : ℂ)) / (-(Complex.I / (n : ℂ))) = (n : ℂ) ^ 2 := by
      field_simp [Complex.I_ne_zero]
    rwa [hval] at hq
  have ha_slit : -(Complex.I / (n : ℂ)) ∈ Complex.slitPlane := by
    right
    simp only [Complex.neg_im, div_eq_mul_inv, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.inv_re, Complex.natCast_re, Complex.normSq_natCast,
      Complex.inv_im, Complex.natCast_im, neg_zero, mul_zero]
    have hpos : 0 < (n : ℝ) * ((n : ℝ) * (n : ℝ))⁻¹ := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    exact ne_of_lt (by linarith)
  have hz_slit : (n : ℂ) ^ 2 ∈ Complex.slitPlane := by
    left
    have : ((n : ℂ) ^ 2).re = (n : ℝ) ^ 2 := by norm_cast
    rw [this]
    positivity
  have ha_cpow : Tendsto (fun ε => aFn ε ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 ((-(Complex.I / (n : ℂ))) ^ (1 / 2 : ℂ))) :=
    ha_lim.cpow tendsto_const_nhds ha_slit
  have hz_cpow : Tendsto (fun ε => zFn ε ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 (((n : ℂ) ^ 2) ^ (1 / 2 : ℂ))) :=
    hz_lim.cpow tendsto_const_nhds hz_slit
  have ha_val : (-(Complex.I / (n : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt n : ℂ)⁻¹ * Complex.exp (-Real.pi * Complex.I / 4) := by
    have hmul : -(Complex.I / (n : ℂ)) = (((n : ℝ)⁻¹ : ℝ) : ℂ) * (-Complex.I) := by
      push_cast; ring
    rw [hmul, ofReal_pos_mul_cpow (inv_pos.mpr hn_pos) (neg_ne_zero.mpr Complex.I_ne_zero)]
    have h1 : ((((n : ℝ)⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt n : ℂ)⁻¹ := by
      have : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      rw [← this, ← Complex.ofReal_cpow (inv_pos.mpr hn_pos).le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
      push_cast; rfl
    have h2 : (-Complex.I) ^ (1 / 2 : ℂ) = Complex.exp (-Real.pi * Complex.I / 4) := by
      rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)]
      have hlog : Complex.log (-Complex.I) = -((Real.pi : ℂ) / 2) * Complex.I := by
        rw [Complex.log, norm_neg, Complex.norm_I, Real.log_one, Complex.ofReal_zero,
          zero_add, Complex.arg_neg_I]
        simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [hlog]
      congr 1
      ring
    rw [h1, h2]
  have hz_val : ((n : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (n : ℂ) := by
    have hsq : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hsq, hhalf, ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hn_pos.le]
    push_cast; rfl
  have hprod_den : (-(Complex.I / (n : ℂ))) ^ (1 / 2 : ℂ) * ((n : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
      (Real.sqrt n : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) := by
    rw [ha_val, hz_val]
    have hs_sq : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by
      exact_mod_cast Real.sq_sqrt hn_pos.le
    have hs_ne : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
    calc
      ((Real.sqrt n : ℂ)⁻¹ * Complex.exp (-Real.pi * Complex.I / 4)) * (n : ℂ) =
          ((Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ) ^ 2) * Complex.exp (-Real.pi * Complex.I / 4) := by
        rw [hs_sq]; ring
      _ = (Real.sqrt n : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) := by field_simp
  have hden_ne : (Real.sqrt n : ℂ) * Complex.exp (-Real.pi * Complex.I / 4) ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
  have hsum_lim :
      Tendsto (fun ε : ℝ =>
          ∑' k : ℤ, Complex.exp (-(((Real.pi / (n : ℝ) ^ 2 / ε : ℝ) : ℂ) * (k : ℂ) ^ 2) +
            Complex.I * (((-(Real.pi / (n : ℝ)) : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ)))
        (𝓝[>] 0) (𝓝 1) :=
    tsum_exp_neg_div_tendsto_one (Real.pi / (n : ℝ) ^ 2) (div_pos Real.pi_pos (sq_pos_of_pos hn_pos))
      (fun k => -(Real.pi / (n : ℝ)) * (k : ℝ) ^ 2) (by simp)
  have hpre_lim :
      Tendsto (fun ε : ℝ => (1 : ℂ) / (aFn ε ^ (1 / 2 : ℂ) * zFn ε ^ (1 / 2 : ℂ)))
        (𝓝[>] 0) (𝓝 (Complex.exp (Real.pi * Complex.I / 4) / (Real.sqrt n : ℂ))) := by
    have hmul_den := ha_cpow.mul hz_cpow
    rw [hprod_den] at hmul_den
    have hdiv := Tendsto.div (tendsto_const_nhds (x := (1 : ℂ))) hmul_den hden_ne
    have hval : (1 : ℂ) / ((Real.sqrt n : ℂ) * Complex.exp (-Real.pi * Complex.I / 4)) =
        Complex.exp (Real.pi * Complex.I / 4) / (Real.sqrt n : ℂ) := by
      have hexp : (Complex.exp (-Real.pi * Complex.I / 4))⁻¹ = Complex.exp (Real.pi * Complex.I / 4) := by
        rw [← Complex.exp_neg]
        congr 1
        ring
      rw [div_eq_mul_inv, one_mul, mul_inv, hexp, mul_comm, ← div_eq_mul_inv]
    rwa [hval] at hdiv
  have hfull_lim := hpre_lim.mul hsum_lim
  rw [mul_one] at hfull_lim
  refine hfull_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε_pos
  have hε : 0 < ε := hε_pos
  let a : ℂ := aFn ε
  have ha_re : 0 < a.re := by
    simpa [a, aFn, Complex.sub_re, Complex.ofReal_re, div_eq_mul_inv] using hε
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at ha_re
    exact (lt_irrefl 0) ha_re
  let z : ℂ := zFn ε
  have hz_ne : z ≠ 0 := by
    dsimp [z, zFn]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hn_c)) ha_ne
  let c : ℂ := 1 / a - Complex.I * (n : ℂ)
  have hc_mul : c = (ε : ℂ) * z := by
    dsimp [c, z, zFn, a, aFn]
    have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hden : (ε : ℂ) - Complex.I / (n : ℂ) ≠ 0 := ha_ne
    have hlhs : 1 / ((ε : ℂ) - Complex.I / (n : ℂ)) - Complex.I * (n : ℂ) =
        (-(Complex.I * (n : ℂ) * (ε : ℂ))) / ((ε : ℂ) - Complex.I / (n : ℂ)) := by
      rw [div_sub' hden]
      congr 1
      calc
        1 - ((ε : ℂ) - Complex.I / (n : ℂ)) * (Complex.I * (n : ℂ)) =
            (1 + Complex.I ^ 2 * ((n : ℂ) / (n : ℂ))) - Complex.I * (n : ℂ) * (ε : ℂ) := by ring
        _ = (1 + (-1) * 1) - Complex.I * (n : ℂ) * (ε : ℂ) := by
          rw [Complex.I_sq, div_self hn_c]
        _ = -(Complex.I * (n : ℂ) * (ε : ℂ)) := by ring
    rw [hlhs]
    ring
  have ha_norm : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha_ne
  have hc_re : 0 < c.re := by
    have hre1 : (1 / a).re = a.re / Complex.normSq a := by
      rw [one_div, Complex.inv_re]
    have hc_re_eq : c.re = a.re / Complex.normSq a := by
      simp only [c, Complex.sub_re, hre1]
      have him : (Complex.I * (n : ℂ)).re = 0 := by simp
      linarith
    rw [hc_re_eq]
    exact div_pos ha_re ha_norm
  have hc_cpow : c ^ (1 / 2 : ℂ) = (Real.sqrt ε : ℂ) * z ^ (1 / 2 : ℂ) := by
    rw [hc_mul, ofReal_pos_mul_cpow hε hz_ne]
    congr 1
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow hε.le, ← Real.sqrt_eq_rpow]
  have hpois1 := Complex.tsum_exp_neg_mul_int_sq ha_re
  have hpois2 := Complex.tsum_exp_neg_mul_int_sq hc_re
  have hmid_eq : (∑' k : ℤ, Complex.exp (-Real.pi / a * (k : ℂ) ^ 2)) =
      ∑' k : ℤ, Complex.exp (-Real.pi * c * (k : ℂ) ^ 2) := by
    rcases heven with ⟨m, rfl⟩
    congr 1; ext k
    have hexp_shift : -Real.pi / a * (k : ℂ) ^ 2 =
        (-Real.pi * c * (k : ℂ) ^ 2) + ((-((m : ℤ) * k ^ 2) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hc_eq : 1 / a = c + Complex.I * (((m + m : ℕ) : ℂ)) := by
        dsimp [c]; ring
      rw [div_eq_mul_inv, ← one_div, neg_mul, hc_eq]
      push_cast
      ring
    rw [hexp_shift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hinv_c : (∑' k : ℤ, Complex.exp (-Real.pi / c * (k : ℂ) ^ 2)) =
      ∑' k : ℤ, Complex.exp (-(((Real.pi / (n : ℝ) ^ 2 / ε : ℝ) : ℂ) * (k : ℂ) ^ 2) +
        Complex.I * (((-(Real.pi / (n : ℝ)) : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ)) := by
    congr 1; ext k; congr 1
    have h1c : 1 / c = (((((n : ℝ) ^ 2 * ε)⁻¹ : ℝ) : ℂ)) + Complex.I / (n : ℂ) := by
      dsimp [c, a, aFn]
      have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      have hdenom : 1 / ((ε : ℂ) - Complex.I / (n : ℂ)) - Complex.I * (n : ℂ) =
          -(Complex.I * (n : ℂ) * (ε : ℂ)) / ((ε : ℂ) - Complex.I / (n : ℂ)) := by
        have hden : (ε : ℂ) - Complex.I / (n : ℂ) ≠ 0 := ha_ne
        rw [div_sub' hden]
        congr 1
        calc
          1 - ((ε : ℂ) - Complex.I / (n : ℂ)) * (Complex.I * (n : ℂ)) =
              (1 + Complex.I ^ 2 * ((n : ℂ) / (n : ℂ))) - Complex.I * (n : ℂ) * (ε : ℂ) := by ring
          _ = (1 + (-1) * 1) - Complex.I * (n : ℂ) * (ε : ℂ) := by
            rw [Complex.I_sq, div_self hn_c]
          _ = -(Complex.I * (n : ℂ) * (ε : ℂ)) := by ring
      rw [hdenom, one_div, inv_div]
      push_cast
      have : ((ε : ℂ) - Complex.I / (n : ℂ)) / -(Complex.I * (n : ℂ) * (ε : ℂ)) =
          ((n : ℂ) ^ 2 * (ε : ℂ))⁻¹ + Complex.I / (n : ℂ) := by
        have hmul : -(Complex.I * (n : ℂ) * (ε : ℂ)) ≠ 0 := by
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hn_c) hε0)
        rw [div_eq_iff hmul]
        calc
          (ε : ℂ) - Complex.I / (n : ℂ) =
              -(Complex.I * (n : ℂ) * (ε : ℂ)) / ((n : ℂ) ^ 2 * (ε : ℂ)) -
                Complex.I ^ 2 * (n : ℂ) * (ε : ℂ) / (n : ℂ) := by
            rw [Complex.I_sq]
            field_simp
            ring
          _ = (((n : ℂ) ^ 2 * (ε : ℂ))⁻¹ + Complex.I / (n : ℂ)) * -(Complex.I * (n : ℂ) * (ε : ℂ)) := by
            field_simp
            ring
      rw [this]
    rw [div_eq_mul_inv, ← one_div, neg_mul, h1c]
    push_cast
    field_simp
    ring
  change (1 / (a ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ))) *
      (∑' k : ℤ, Complex.exp (-(((Real.pi / (n : ℝ) ^ 2 / ε : ℝ) : ℂ) * (k : ℂ) ^ 2) +
        Complex.I * (((-(Real.pi / (n : ℝ)) : ℝ) * (k : ℝ) ^ 2 : ℝ) : ℂ))) =
      (Real.sqrt ε : ℂ) * ∑' k : ℤ, Complex.exp (-Real.pi * a * (k : ℂ) ^ 2)
  rw [← hinv_c, hpois1, hmid_eq, hpois2, hc_cpow]
  have hsε : (Real.sqrt ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne'
  have ha_pow_ne : a ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero ha_ne]
    exact Complex.exp_ne_zero _
  have hz_pow_ne : z ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hz_ne]
    exact Complex.exp_ne_zero _
  field_simp

end AnalyticHelpers

section UniversalEvenGauss

/-- Exact quadratic Gauss sum on every even `n`-tooth wheel (`n ≥ 2`). -/
theorem gauss_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    G n = Complex.exp (Real.pi * Complex.I / 4) * (Real.sqrt n : ℂ) := by
  have huniq : G n / (n : ℂ) = Complex.exp (Real.pi * Complex.I / 4) / (Real.sqrt n : ℂ) :=
    tendsto_nhds_unique (lhs_gauss_limit n hn heven) (rhs_gauss_limit n hn heven)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_c : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hs_ne : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
  have hs2 : (Real.sqrt n : ℂ) ^ 2 = (n : ℂ) := by
    exact_mod_cast Real.sq_sqrt hn_pos.le
  calc
    G n = (n : ℂ) * (G n / (n : ℂ)) := by field_simp
    _ = (n : ℂ) * (Complex.exp (Real.pi * Complex.I / 4) / (Real.sqrt n : ℂ)) := by rw [huniq]
    _ = Complex.exp (Real.pi * Complex.I / 4) * ((Real.sqrt n : ℂ) ^ 2 / (Real.sqrt n : ℂ)) := by
      rw [hs2]; ring
    _ = Complex.exp (Real.pi * Complex.I / 4) * (Real.sqrt n : ℂ) := by field_simp

/-- Normalized cube `(U n)^3 = exp (π * i / 4) • 1` on every even wheel (`n ≥ 2`). -/
theorem U_cube_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    (U n) ^ 3 = Complex.exp (Real.pi * Complex.I / 4) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs_ne : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
  rw [U_cube_eq n hn, gauss_even n hn heven]
  congr 1
  field_simp

/-- Twelfth power `(U n)^12 = -1` on every even wheel (`n ≥ 2`). -/
theorem U_pow_twelve_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    (U n) ^ 12 = -(1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [show (12 : ℕ) = 3 * 4 by decide, pow_mul, U_cube_even n hn heven, smul_pow, one_pow,
    ← Complex.exp_nat_mul]
  have hexp : ((4 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_pi_mul_I, neg_one_smul]

/-- Universal Proposition 8.39 order-two sign `(U n)^12 = (omega n ^ (n/2)) • 1` for every even `n ≥ 2`. -/
theorem U_prop839_sign_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    (U n) ^ 12 = (omega n ^ (n / 2)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rcases heven with ⟨m, rfl⟩
  have hm0 : ((m + m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + m ≠ 0)
  have hm_div : (m + m) / 2 = m := by omega
  have homega_half : omega (m + m) ^ m = -1 := by
    rw [omega, ← Complex.exp_nat_mul]
    have hexp : (m : ℂ) * (2 * Real.pi * Complex.I / ((m + m : ℕ) : ℂ)) = Real.pi * Complex.I := by
      push_cast
      have hm_c : (m : ℂ) ≠ 0 := by
        intro h0
        have hm' : m = 0 := Nat.cast_eq_zero.mp h0
        omega
      field_simp
      ring
    rw [hexp, Complex.exp_pi_mul_I]
  rw [U_pow_twelve_even (m + m) hn ⟨m, rfl⟩, hm_div, homega_half, neg_one_smul]

/-- Order 24 on every even wheel (`n ≥ 2`): `(U n)^24 = 1`. -/
theorem U_pow_twentyfour_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    (U n) ^ 24 = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [show (24 : ℕ) = 12 * 2 by decide, pow_mul, U_pow_twelve_even n hn heven]
  norm_num

/-- Universal factorial-shell Prop 8.39 order-two sign for every factorial `k!`, `k ≥ 2`. -/
theorem U_factorial_prop839_sign (k : ℕ) (hk : 2 ≤ k) :
    (U k.factorial) ^ 12 = (omega k.factorial ^ (k.factorial / 2)) • (1 : Matrix (Fin k.factorial) (Fin k.factorial) ℂ) ∧
      (U k.factorial) ^ 12 = -(1 : Matrix (Fin k.factorial) (Fin k.factorial) ℂ) := by
  have hk_ge : 2 ≤ k.factorial := by
    calc
      2 = Nat.factorial 2 := by decide
      _ ≤ k.factorial := Nat.factorial_le hk
  have hk_even : Even k.factorial := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', hk'⟩
    have hk_ne1 : k ≠ 1 := by omega
    have h2dvd : 2 ∣ k.factorial := Nat.dvd_factorial (by decide) hk
    exact even_iff_two_dvd.mpr h2dvd
  exact ⟨U_prop839_sign_even k.factorial hk_ge hk_even, U_pow_twelve_even k.factorial hk_ge hk_even⟩

/-- `(U n)^12` sits in the metaplectic kernel of the `SL(2, ℤ)` Weyl action and realizes `-1 = ω^(n/2) • 1`. -/
theorem metaplectic_order_two_kernel_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    IsWeylIntertwiner n hn ((U n) ^ 12) 1 ∧
      (U n) ^ 12 = -(1 : Matrix (Fin n) (Fin n) ℂ) ∧
      (U n) ^ 12 = (omega n ^ (n / 2)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hint : IsWeylIntertwiner n hn ((U n) ^ 12) 1 := by
    rw [show (12 : ℕ) = 3 * 4 by decide, pow_mul]
    simpa only [one_pow] using intertwiner_pow n hn (U_cube_intertwines_one n hn) 4
  exact ⟨hint, U_pow_twelve_even n hn heven, U_prop839_sign_even n hn heven⟩

/-- Specialization of `gauss_even` to `n = 720` matching `GearboxGauss720.gauss720`. -/
theorem gauss720_of_gauss_even :
    G 720 = 6 * (1 + Complex.I) * (Real.sqrt 10 : ℂ) := by
  have h := gauss_even 720 (by decide) ⟨360, by decide⟩
  have hexp : Complex.exp (Real.pi * Complex.I / 4) = (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I) := by
    rw [show (Real.pi * Complex.I / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  have hs : Real.sqrt ((720 : ℕ) : ℝ) = 12 * Real.sqrt 5 := by
    rw [show ((720 : ℕ) : ℝ) = (12 : ℝ) ^ 2 * 5 by norm_num, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hs25 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hs25c : (Real.sqrt 2 : ℂ) * (Real.sqrt 5 : ℂ) = (Real.sqrt 10 : ℂ) := by exact_mod_cast hs25
  rw [h, hexp, hs]
  push_cast
  calc
    (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I) * (12 * (Real.sqrt 5 : ℂ)) =
        6 * (1 + Complex.I) * ((Real.sqrt 2 : ℂ) * (Real.sqrt 5 : ℂ)) := by ring
    _ = 6 * (1 + Complex.I) * (Real.sqrt 10 : ℂ) := by rw [hs25c]

end UniversalEvenGauss

#print axioms gauss_even
#print axioms U_cube_even
#print axioms U_pow_twelve_even
#print axioms U_prop839_sign_even
#print axioms U_pow_twentyfour_even
#print axioms U_factorial_prop839_sign
#print axioms metaplectic_order_two_kernel_even
#print axioms gauss720_of_gauss_even

end Ratioque.GearboxGauss

