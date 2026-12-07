import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.MultiplicativeLargeSieve

/-!
Primitive Pólya–Vinogradov, extracted from Section A of the FVLT Liu–Sernau
assembly v0.5 (`PartVIProp46_2_MeanSquare.lean`). The Gauss norm is supplied by
the pinned Alpöge library to use one Lean 4.33.1 environment.
-/

noncomputable section
namespace FareyAnchorSieve
open Complex Real Finset ZMod AddChar DirichletCharacter
open scoped Classical

private lemma harmonic_sum_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℝ)) ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log (k + 1 : ℕ) - Real.log k := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [hsub] at hlog
      linarith
    push_cast at hstep ⊢
    linarith

private lemma norm_exp_two_mul_I_sub_one {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    Complex.exp ((2 * θ : ℝ) * Complex.I) ≠ 1 ∧
      ‖Complex.exp ((2 * θ : ℝ) * Complex.I) - 1‖ = 2 * Real.sin θ := by
  have hid : Complex.exp ((2 * θ : ℝ) * Complex.I) - 1 =
      Complex.exp ((θ : ℝ) * Complex.I) * ((2 : ℂ) * Complex.I * (Real.sin θ : ℂ)) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ]
    have hsin : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    rw [hcos, hsin]
    push_cast
    linear_combination -(2 * Complex.sin ↑θ ^ 2) * Complex.I_sq
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hnorm : ‖Complex.exp ((2 * θ : ℝ) * Complex.I) - 1‖ = 2 * Real.sin θ := by
    rw [hid, norm_mul, norm_mul, norm_mul]
    have h1 : ‖Complex.exp ((θ : ℝ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I θ
    rw [h1, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le]
    ring
  refine ⟨fun h => ?_, hnorm⟩
  rw [h, sub_self, norm_zero] at hnorm
  linarith

private lemma norm_geom_Icc_le_inv_sin {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (N : ℕ) :
    ‖∑ d ∈ Finset.Icc 1 N, Complex.exp ((2 * θ : ℝ) * Complex.I) ^ d‖ ≤ (Real.sin θ)⁻¹ := by
  set ζ : ℂ := Complex.exp ((2 * θ : ℝ) * Complex.I)
  obtain ⟨hζ_ne, hζ_norm⟩ := norm_exp_two_mul_I_sub_one hθ0 hθπ
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have h_sum_eq : ∑ d ∈ Finset.Icc 1 N, ζ ^ d = ζ * ∑ j ∈ Finset.range N, ζ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => d - 1)
      (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
      (fun d₁ hd₁ d₂ hd₂ h => by
        have h1 := Finset.mem_Icc.mp hd₁
        have h2 := Finset.mem_Icc.mp hd₂
        omega)
      (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
      (fun d hd => by
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [← pow_succ', Nat.sub_add_cancel hd1])
  rw [h_sum_eq, geom_sum_eq hζ_ne, norm_mul, norm_div]
  have hζ1 : ‖ζ‖ = 1 := by simpa [ζ, mul_comm] using Complex.norm_exp_ofReal_mul_I (2 * θ)
  have hnum : ‖ζ ^ N - 1‖ ≤ 2 := by
    calc
      ‖ζ ^ N - 1‖ ≤ ‖ζ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖ζ‖ ^ N + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hζ1, one_pow]; norm_num
  rw [hζ1, one_mul, hζ_norm]
  rw [div_le_iff₀ (by positivity)]
  calc
    ‖ζ ^ N - 1‖ ≤ 2 := hnum
    _ = (Real.sin θ)⁻¹ * (2 * Real.sin θ) := by field_simp [hsin_pos.ne']

theorem polya_vinogradov_primitive {f : ℕ} [NeZero f] (hf : 1 < f)
    {Φ₀ : DirichletCharacter ℂ f} (hΦ₀ : Φ₀.IsPrimitive) (N : ℕ) :
    ‖∑ d ∈ Finset.Icc 1 N, Φ₀ (d : ZMod f)‖ ≤ Real.sqrt f * (1 + Real.log f) := by
  have hf_pos : (0 : ℝ) < (f : ℝ) := by positivity
  let G : ℂ := gaussSum (Φ₀⁻¹) (stdAddChar : AddChar (ZMod f) ℂ)
  have hΦi_prim : (Φ₀⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
    exact hΦ₀
  have hG_sq : ‖G‖ ^ 2 = (f : ℝ) := GlobalTheory.MultSieve.norm_sq_gaussSum hΦi_prim
  have hG_norm : ‖G‖ = Real.sqrt f := by
    rw [← Real.sqrt_sq (norm_nonneg G), hG_sq]
  have hG_pos : 0 < ‖G‖ := by rw [hG_norm]; exact Real.sqrt_pos.mpr hf_pos
  have h_mul_eq : ∀ d : ℕ, G * Φ₀ (d : ZMod f) =
      ∑ k : ZMod f, Φ₀⁻¹ k * ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k)) := by
    intro d
    have hg := _root_.gaussSum_mulShift_of_isPrimitive (stdAddChar : AddChar (ZMod f) ℂ)
      hΦi_prim (d : ZMod f)
    rw [inv_inv] at hg
    calc
      G * Φ₀ (d : ZMod f) = Φ₀ (d : ZMod f) * G := mul_comm _ _
      _ = gaussSum (Φ₀⁻¹) ((stdAddChar : AddChar (ZMod f) ℂ).mulShift (d : ZMod f)) := hg.symm
      _ = ∑ k : ZMod f, Φ₀⁻¹ k * ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k)) := by
            simp only [gaussSum, AddChar.mulShift_apply]
  have h_sum_eq : G * ∑ d ∈ Finset.Icc 1 N, Φ₀ (d : ZMod f) =
      ∑ k : ZMod f, Φ₀⁻¹ k * ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k)) := by
    rw [Finset.mul_sum]
    simp_rw [h_mul_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  have h_k0 : Φ₀⁻¹ (0 : ZMod f) = 0 := by
    refine MulChar.map_nonunit _ fun hu => ?_
    have hv := congrArg ZMod.val (isUnit_zero_iff.mp hu)
    rw [ZMod.val_zero, ZMod.val_one'' hf.ne'] at hv
    exact Nat.zero_ne_one hv
  have h_term_bd : ∀ k : ZMod f, k ≠ 0 →
      ‖Φ₀⁻¹ k * ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k))‖ ≤
        (Real.sin (Real.pi * (k.val : ℝ) / f))⁻¹ := by
    intro k hk
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h => hk (by
      rw [← ZMod.natCast_zmod_val k, h]; simp)
    have hk_lt : k.val < f := ZMod.val_lt k
    have hθ0 : 0 < Real.pi * (k.val : ℝ) / f := by positivity
    have hθπ : Real.pi * (k.val : ℝ) / f < Real.pi := by
      rw [div_lt_iff₀ hf_pos]
      have : (k.val : ℝ) < (f : ℝ) := by exact_mod_cast hk_lt
      nlinarith [Real.pi_pos]
    have h_inner : ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k)) =
        ∑ d ∈ Finset.Icc 1 N, Complex.exp ((2 * (Real.pi * (k.val : ℝ) / f) : ℝ) * Complex.I) ^ d := by
      refine Finset.sum_congr rfl fun d _ => ?_
      have hstd := ZMod.stdAddChar_coe (N := f) ((d * k.val : ℕ) : ℤ)
      push_cast at hstd
      rw [ZMod.natCast_zmod_val] at hstd
      rw [hstd, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [norm_mul, h_inner]
    calc
      ‖Φ₀⁻¹ k‖ * ‖∑ d ∈ Finset.Icc 1 N, Complex.exp ((2 * (Real.pi * (k.val : ℝ) / f) : ℝ) * Complex.I) ^ d‖
          ≤ 1 * (Real.sin (Real.pi * (k.val : ℝ) / f))⁻¹ := by
            gcongr
            · exact (Φ₀⁻¹).norm_le_one k
            · exact norm_geom_Icc_le_inv_sin hθ0 hθπ N
      _ = (Real.sin (Real.pi * (k.val : ℝ) / f))⁻¹ := one_mul _
  have h_sum_bd : ‖G‖ * ‖∑ d ∈ Finset.Icc 1 N, Φ₀ (d : ZMod f)‖ ≤
      ∑ m ∈ Finset.Ico 1 f, (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ := by
    rw [← norm_mul, h_sum_eq]
    calc
      ‖∑ k : ZMod f, Φ₀⁻¹ k * ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k))‖
          ≤ ∑ k : ZMod f, ‖Φ₀⁻¹ k * ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k))‖ :=
            norm_sum_le _ _
      _ = ∑ k ∈ Finset.univ.filter (fun k : ZMod f => k ≠ 0),
            ‖Φ₀⁻¹ k * ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k))‖ := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : ZMod f => k ≠ 0)]
            have hzero : ∑ k ∈ Finset.univ.filter (fun k : ZMod f => ¬ k ≠ 0),
                ‖Φ₀⁻¹ k * ∑ d ∈ Finset.Icc 1 N, ((stdAddChar : AddChar (ZMod f) ℂ) ((d : ZMod f) * k))‖ = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hkeq : k = 0 := not_not.mp (Finset.mem_filter.mp hk).2
              simp [hkeq, h_k0]
            rw [hzero, add_zero]
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : ZMod f => k ≠ 0),
            (Real.sin (Real.pi * (k.val : ℝ) / f))⁻¹ := by
            refine Finset.sum_le_sum fun k hk => h_term_bd k (Finset.mem_filter.mp hk).2
      _ = ∑ m ∈ Finset.Ico 1 f, (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ := by
            refine Finset.sum_bij (fun k _ => k.val)
              (fun k hk => Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h =>
                (Finset.mem_filter.mp hk).2 (by rw [← ZMod.natCast_zmod_val k, h]; simp), ZMod.val_lt k⟩)
              (fun k₁ _ k₂ _ h => ZMod.val_injective f h)
              (fun m hm => ⟨(m : ZMod f), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by
                have hmv := congrArg ZMod.val h
                rw [ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hm).2, ZMod.val_zero] at hmv
                have := (Finset.mem_Ico.mp hm).1
                omega⟩, ZMod.val_natCast_of_lt (Finset.mem_Ico.mp hm).2⟩)
              (fun _ _ => rfl)
  -- Split `Ico 1 f` into `m ≤ f / 2` and `f / 2 < m`
  have h_sin_bd : ∑ m ∈ Finset.Ico 1 f, (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ ≤
      (f : ℝ) * (1 + Real.log f) := by
    have hsplit_ico : Finset.Ico 1 f = Finset.Icc 1 (f / 2) ∪ Finset.Ico (f / 2 + 1) f := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj_ico : Disjoint (Finset.Icc 1 (f / 2)) (Finset.Ico (f / 2 + 1) f) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hm1 hm2; omega
    have h_half_le : ∀ m ∈ Finset.Icc 1 (f / 2),
        (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ ≤ (f : ℝ) / 2 * (1 / (m : ℝ)) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm2 : m ≤ f / 2 := (Finset.mem_Icc.mp hm).2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hθ0 : 0 ≤ Real.pi * (m : ℝ) / f := by positivity
      have hθπ2 : Real.pi * (m : ℝ) / f ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hf_pos zero_lt_two]
        have h2m : (2 : ℝ) * m ≤ (f : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ f)
        nlinarith [Real.pi_pos]
      have hjord : 2 * (m : ℝ) / f ≤ Real.sin (Real.pi * (m : ℝ) / f) := by
        have h := Real.mul_le_sin hθ0 hθπ2
        calc
          2 * (m : ℝ) / f = 2 / Real.pi * (Real.pi * (m : ℝ) / f) := by
            field_simp [Real.pi_ne_zero]
          _ ≤ Real.sin (Real.pi * (m : ℝ) / f) := h
      rw [inv_le_iff_one_le_mul₀ (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (lt_of_le_of_lt hθπ2 (by linarith [Real.pi_pos])))]
      calc
        1 = (f : ℝ) / 2 * (1 / (m : ℝ)) * (2 * (m : ℝ) / f) := by
          field_simp [hf_pos.ne', hm_pos.ne']
        _ ≤ (f : ℝ) / 2 * (1 / (m : ℝ)) * Real.sin (Real.pi * (m : ℝ) / f) := by
          gcongr
    have h_upper_le : ∑ m ∈ Finset.Ico (f / 2 + 1) f, (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ ≤
        ∑ m ∈ Finset.Icc 1 (f / 2), (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ := by
      let T : Finset ℕ := (Finset.Ico (f / 2 + 1) f).image (fun m => f - m)
      have h_eq1 : ∑ m ∈ Finset.Ico (f / 2 + 1) f, (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ =
          ∑ t ∈ T, (Real.sin (Real.pi * (t : ℝ) / f))⁻¹ := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hm2 : m < f := (Finset.mem_Ico.mp hm).2
          have harg : Real.pi * ((f - m : ℕ) : ℝ) / f = Real.pi - Real.pi * (m : ℝ) / f := by
            rw [Nat.cast_sub hm2.le]
            field_simp [hf_pos.ne']
          rw [harg, Real.sin_pi_sub]
        · intro m₁ hm₁ m₂ hm₂ h
          dsimp only at h
          have h1 := Finset.mem_Ico.mp hm₁
          have h2 := Finset.mem_Ico.mp hm₂
          omega
      have hsub : T ⊆ Finset.Icc 1 (f / 2) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
        have hm' := Finset.mem_Ico.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [h_eq1]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm2 : m ≤ f / 2 := (Finset.mem_Icc.mp hm).2
      have hθ0 : 0 < Real.pi * (m : ℝ) / f := by positivity
      have hθπ : Real.pi * (m : ℝ) / f < Real.pi := by
        rw [div_lt_iff₀ hf_pos]
        have : (m : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : m < f)
        nlinarith [Real.pi_pos]
      exact inv_nonneg.mpr (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ).le
    rw [hsplit_ico, Finset.sum_union hdisj_ico]
    calc
      (∑ m ∈ Finset.Icc 1 (f / 2), (Real.sin (Real.pi * (m : ℝ) / f))⁻¹) +
          (∑ m ∈ Finset.Ico (f / 2 + 1) f, (Real.sin (Real.pi * (m : ℝ) / f))⁻¹)
          ≤ 2 * ∑ m ∈ Finset.Icc 1 (f / 2), (Real.sin (Real.pi * (m : ℝ) / f))⁻¹ := by linarith
      _ ≤ 2 * ∑ m ∈ Finset.Icc 1 (f / 2), ((f : ℝ) / 2 * (1 / (m : ℝ))) := by
            gcongr with m hm
            exact h_half_le m hm
      _ = (f : ℝ) * ∑ m ∈ Finset.Icc 1 (f / 2), (1 / (m : ℝ)) := by
            rw [← Finset.mul_sum]; ring
      _ ≤ (f : ℝ) * (1 + Real.log f) := by
            gcongr
            by_cases hf2 : f / 2 = 0
            · exfalso; omega
            · calc
                ∑ m ∈ Finset.Icc 1 (f / 2), (1 / (m : ℝ)) ≤ 1 + Real.log (f / 2 : ℕ) :=
                  harmonic_sum_le_one_add_log (f / 2) (Nat.pos_of_ne_zero hf2)
                _ ≤ 1 + Real.log f := by
                    have hlog : Real.log ((f / 2 : ℕ) : ℝ) ≤ Real.log (f : ℝ) :=
                      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hf2)
                        (by exact_mod_cast Nat.div_le_self f 2)
                    linarith
  calc
    ‖∑ d ∈ Finset.Icc 1 N, Φ₀ (d : ZMod f)‖
        = (‖G‖ * ‖∑ d ∈ Finset.Icc 1 N, Φ₀ (d : ZMod f)‖) / ‖G‖ := by
          rw [mul_div_cancel_left₀ _ hG_pos.ne']
    _ ≤ ((f : ℝ) * (1 + Real.log f)) / Real.sqrt f := by
          have h_bd : Real.sqrt f * ‖∑ d ∈ Finset.Icc 1 N, Φ₀ (d : ZMod f)‖ ≤
              (f : ℝ) * (1 + Real.log f) := by
            rw [← hG_norm]; exact h_sum_bd.trans h_sin_bd
          rw [hG_norm]
          exact div_le_div_of_nonneg_right h_bd (Real.sqrt_nonneg f)
    _ = Real.sqrt f * (1 + Real.log f) := by
          have hsqf : 0 < Real.sqrt f := Real.sqrt_pos.mpr hf_pos
          rw [div_eq_mul_inv, mul_assoc, mul_comm (1 + Real.log f), ← mul_assoc]
          congr 1
          calc
            (f : ℝ) * (Real.sqrt f)⁻¹ = (Real.sqrt f * Real.sqrt f) * (Real.sqrt f)⁻¹ := by
              rw [Real.mul_self_sqrt hf_pos.le]
            _ = Real.sqrt f := by rw [mul_assoc, mul_inv_cancel₀ hsqf.ne', mul_one]

end FareyAnchorSieve
