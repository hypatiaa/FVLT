import ThreeSlope

/-! The twisted three-point inequality. Adapt the arithmetic-Fourier zeta logarithmic exclusion to the signs 0, +1, and −1, keeping the two exterior zeta slopes. -/

noncomputable section
namespace AtlasLog
open RHConnections RHConnections.ChebyshevCriterion RHConnections.PerronRampBounds
open RHConnections.ZetaZeroFreeRegion DirichletCharacter
open scoped LSeries.notation

private theorem vertical_re (σ t : ℝ) : (vertical σ t).re = σ := by
  simp [vertical,Complex.add_re,Complex.mul_re]

private theorem lseries_term_real (σ t : ℝ) (n : ℕ) :
    (LSeries.term mangoldtCoeff (vertical σ t) n).re =
      ArithmeticFunction.vonMangoldt n * Real.exp (-(σ*Real.log n)) *
        Real.cos (t*Real.log n) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hnC : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hnC,
    ← Complex.natCast_log,div_eq_mul_inv,← Complex.exp_neg]
  simp only [mangoldtCoeff,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.exp_re,Complex.neg_re,Complex.neg_im,vertical,Complex.add_re,Complex.add_im,
    Complex.mul_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_add,Real.cos_neg]
  rw [mul_comm (Real.log n) σ,mul_comm (Real.log n) t]
  ring

private theorem von_mangoldt_real_hasSum (σ t : ℝ) (hσ : 1 < σ) :
    HasSum (fun n : ℕ => (LSeries.term mangoldtCoeff (vertical σ t) n).re)
      (zetaSlope (vertical σ t)).re := by
  have hs : 1 < (vertical σ t).re := by rwa [vertical_re]
  have h : HasSum (LSeries.term mangoldtCoeff (vertical σ t)) (LSeries mangoldtCoeff (vertical σ t)) :=
    (show Summable (LSeries.term mangoldtCoeff (vertical σ t)) from
      ArithmeticFunction.LSeriesSummable_vonMangoldt hs).hasSum
  have he : LSeries mangoldtCoeff (vertical σ t) = zetaSlope (vertical σ t) :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  rw [he] at h
  exact Complex.hasSum_re h

private abbrev tc : ℕ → ℂ := ↗chi3 * ↗ArithmeticFunction.vonMangoldt

private theorem twisted_sum (σ t : ℝ) (hσ : 1 < σ) :
    HasSum (fun n : ℕ => (LSeries.term tc (vertical σ t) n).re) (threeSlope (vertical σ t)).re := by
  have hs : 1 < (vertical σ t).re := by rwa [vertical_re]
  have h : HasSum (LSeries.term tc (vertical σ t)) (LSeries tc (vertical σ t)) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi3 hs).hasSum
  rw [show LSeries tc (vertical σ t) = threeSlope (vertical σ t) by
    rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq chi3 hs,threeSlope,logDeriv_apply,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries chi3 hs,chi3.LFunction_eq_LSeries hs,neg_div]] at h
  exact Complex.hasSum_re h

private theorem twisted_real (σ t : ℝ) (n : ℕ) :
    (LSeries.term tc (vertical σ t) n).re =
    (weight3 (n:ZMod 3):ℝ)*(LSeries.term mangoldtCoeff (vertical σ t) n).re := by
  by_cases hn : n=0
  · simp [hn]
  · rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn]
    change (((weight3 (n:ZMod 3):ℂ)*mangoldtCoeff n)/_).re = _
    rw [mul_div_assoc,Complex.mul_re]; simp

theorem three_slope_positivity (σ t : ℝ) (hσ : 1 < σ) :
    0 ≤ 3*(zetaSlope (vertical σ 0)).re +
      4*(threeSlope (vertical σ t)).re + (zetaSlope (vertical σ (2*t))).re := by
  have h := (((von_mangoldt_real_hasSum σ 0 hσ).mul_left 3).add
    ((twisted_sum σ t hσ).mul_left 4)).add (von_mangoldt_real_hasSum σ (2*t) hσ)
  rw [←h.tsum_eq]; apply tsum_nonneg; intro n
  simp only [twisted_real,lseries_term_real,zero_mul,Real.cos_zero,mul_one]
  rw [show 2*t*Real.log n = 2*(t*Real.log n) by ring,Real.cos_two_mul]
  let u := Real.cos (t*Real.log n)
  let a := ArithmeticFunction.vonMangoldt n * Real.exp (-(σ*Real.log n))
  have ha : 0 ≤ a := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
  have val : ∀ z : ZMod 3, weight3 z=0 ∨ weight3 z=1 ∨ weight3 z= -1 := by decide
  change 0 ≤ 3*a+4*((weight3 (n:ZMod 3):ℝ)*(a*u))+a*(2*u^2-1)
  rcases val (n:ZMod 3) with q|q|q <;> rw [q] <;> push_cast <;>
    nlinarith only [ha,mul_nonneg ha (sq_nonneg u),mul_nonneg ha (sq_nonneg (1+u)),mul_nonneg ha (sq_nonneg (1-u))]

private theorem vertical_im (σ t : ℝ) : (vertical σ t).im=t := by simp [vertical,Complex.add_im,Complex.mul_im]

private theorem inv_vertical_sub_one_re_le_one {σ t : ℝ} (ht : 1 ≤ |t|) :
    (((vertical σ t)-1)⁻¹).re ≤ 1 := by
  have hnorm : 1 ≤ ‖(vertical σ t)-1‖ := by
    have him := Complex.abs_im_le_norm ((vertical σ t)-1)
    rw [Complex.sub_im, Complex.one_im, sub_zero,vertical_im] at him
    exact ht.trans him
  exact (Complex.re_le_norm _).trans (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hnorm)

theorem three_high_zero_exclusion :
    ∃ c : ℝ, 0 < c ∧ ∀ rho : ℂ, 0 < rho.re → LFunction chi3 rho = 0 → 1 ≤ |rho.im| →
      rho.re ≤ 1-c/(1+Real.log (4+2*|rho.im|)) := by
  obtain ⟨C₀,hC₀,hUp,_⟩ := slope_upper_with_zero_contribution
  obtain ⟨Cχ,hCχ,hUpZero⟩ := three_slope_with_zero
  let C := max C₀ Cχ
  have hC := hC₀.trans (le_max_left C₀ Cχ)
  let D := C+9
  have hD : 1 ≤ D := by dsimp [D]; linarith
  refine ⟨(112*D)⁻¹,by positivity,?_⟩
  intro rho hr hz ht
  have hr1 : rho.re < 1 := lt_of_not_ge (fun g => three_nonzero_on_one g hz)
  let t := rho.im
  let Q := 1+Real.log (4+2*|t|)
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    linarith [Real.log_nonneg (show 1 ≤ 4+2*|t| by linarith [abs_nonneg t])]
  let A := D*Q
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hD hQ
  let e := (16*A)⁻¹
  let σ := 1+e
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hσ : 1 < σ := by dsimp [σ]; linarith
  have hσ2 : σ ≤ 2 := by dsimp [σ]; linarith
  have hstrip (u : ℝ) : 1 < (vertical σ u).re ∧ (vertical σ u).re ≤ 2 := by
    rw [vertical_re]
    exact ⟨hσ,hσ2⟩
  have hb (u : ℝ) (hu : |u| ≤ 2*|t|) :
      C+1+8*Real.log (3+|u|) ≤ A := by
    have hl := Real.log_le_log (by positivity : 0 < 3+|u|) (by linarith : 3+|u| ≤ 4+2*|t|)
    have hlog : 0 ≤ Real.log (4+2*|t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    dsimp [A,D,Q]
    nlinarith [mul_nonneg (show 0 ≤ C+1 by linarith) hlog]
  have h0Inv : (((vertical σ 0)-1)⁻¹).re = e⁻¹ := by
    have heq : vertical σ 0-1 = (e:ℂ) := by
      apply Complex.ext
      · simp [vertical_re,Complex.sub_re,σ]
      · simp [vertical_im,Complex.sub_im]
    rw [heq,← Complex.ofReal_inv,Complex.ofReal_re]
  have hδ : 0 < σ-rho.re := by linarith [hr1]
  have hρInv : (((vertical σ t)-rho)⁻¹).re = (σ-rho.re)⁻¹ := by
    have heq : vertical σ t-rho = ((σ-rho.re:ℝ):ℂ) := by
      apply Complex.ext
      · simp [vertical_re,Complex.sub_re]
      · simp [vertical_im,Complex.sub_im,t]
    rw [heq,← Complex.ofReal_inv,Complex.ofReal_re]
  have h0 := hUp (vertical σ 0) (hstrip 0).1 (hstrip 0).2
  rw [h0Inv,vertical_im] at h0
  have h0' : (zetaSlope (vertical σ 0)).re ≤ e⁻¹ + A := by
    have hbase := hb (0:ℝ) (by simp)
    simp only [abs_zero,add_zero] at h0 hbase
    linarith only [h0,hbase,le_max_left C₀ Cχ]
  have htU := hUpZero (vertical σ t) rho (hstrip t).1 (hstrip t).2 hr hz
  rw [hρInv,vertical_im] at htU
  have ht' : (threeSlope (vertical σ t)).re + (σ-rho.re)⁻¹ ≤ A := by
    have lg := Real.log_le_log (show 0 < 4+|t| by positivity) (show 4+|t| ≤ 4+2*|t| by linarith [abs_nonneg t])
    have bound : Cχ + 8*Real.log (4+2*|t|) ≤ A := by
      dsimp [A,D,Q]; nlinarith [le_max_right C₀ Cχ, mul_nonneg (show 0 ≤ C+1 by linarith) (Real.log_nonneg (show 1≤4+2*|t| by linarith [abs_nonneg t]))]
    linarith
  have h2U := hUp (vertical σ (2*t)) (hstrip (2*t)).1 (hstrip (2*t)).2
  rw [vertical_im] at h2U
  have h2t : |2*t| = 2*|t| := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h2' : (zetaSlope (vertical σ (2*t))).re ≤ A := by
    have h := inv_vertical_sub_one_re_le_one (σ := σ) (t := 2*t) (by rw [h2t]; linarith : 1 ≤ |2*t|)
    linarith [le_max_left C₀ Cχ,hb (2*t) h2t.le]
  have heInv : e⁻¹ = 16*A := inv_inv _
  have hDeriv := three_slope_positivity σ t hσ
  have hB : 4/(σ-rho.re) ≤ 56*A := by
    rw [div_eq_mul_inv]
    linarith [hDeriv,h0',ht',h2',heInv]
  have hB' : 4/(56*A) ≤ σ-rho.re := (div_le_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hB)
  have hcalc : 4/(56*A)-e = (112*D)⁻¹/Q := by
    dsimp [e,A]
    have hd0 : D ≠ 0 := by positivity
    have hq0 : Q ≠ 0 := by positivity
    field_simp [hd0,hq0]
    ring
  change rho.re ≤ 1-(112*D)⁻¹/Q
  linarith only [hB',hcalc,show σ = 1+e from rfl]

end AtlasLog
