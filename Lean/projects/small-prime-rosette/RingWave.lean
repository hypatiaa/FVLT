import RosEta
noncomputable section
open RosetteSmallPrime.ClockFourth Finset Complex
open scoped ComplexConjugate
namespace RosZero
variable {Q : ℕ} [NeZero Q]

def wave (s : Finset ℕ) (e : ℕ → ZMod Q) (b : ℕ → ℂ) (t : ZMod Q) : ℂ :=
  ∑ d ∈ s, b d * ZMod.stdAddChar (t * e d)

theorem orthRing (u v : ZMod Q) :
    ∑ t : ZMod Q, ZMod.stdAddChar (t*u) * conj (ZMod.stdAddChar (t*v)) =
      if u = v then (Q : ℂ) else 0 := by
  have hc (x : ZMod Q) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    have hpos : 0 < ringChar (ZMod Q) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos Q
    exact AddChar.starComp_apply hpos x
  simp_rw [hc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q), ZMod.card]
  simp [sub_eq_zero]

theorem complex_parseval (s : Finset ℕ) (e : ℕ → ZMod Q) (b : ℕ → ℂ)
    (hinj : Set.InjOn e (↑s : Set ℕ)) :
    ∑ t : ZMod Q, ‖wave s e b t‖^2 = (Q : ℝ) * ∑ d ∈ s, ‖b d‖^2 := by
  have hs (t : ZMod Q) : wave s e b t * conj (wave s e b t) =
      ∑ d ∈ s, ∑ f ∈ s, (b d * conj (b f)) *
        (ZMod.stdAddChar (t*e d) * conj (ZMod.stdAddChar (t*e f))) := by
    simp only [wave, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro f hf
    ring
  have h : ∑ t : ZMod Q, wave s e b t * conj (wave s e b t) =
      (Q : ℂ) * ∑ d ∈ s, b d * conj (b d) := by
    simp_rw [hs]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, orthRing]
    have he (f : ℕ) (hf : f ∈ s) : e d = e f ↔ d = f :=
      ⟨fun h => hinj hd hf h, congrArg e⟩
    calc
      _ = ∑ f ∈ s, if d = f then (b d * conj (b f)) * Q else 0 := by
        apply Finset.sum_congr rfl
        intro f hf
        by_cases hh : d = f <;> simp [he f hf, hh]
      _ = _ := by simp [hd]; ring
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h


def window (m : ℕ) (v : ZMod Q → ℂ) (r : ZMod Q) :=
  ∑ k ∈ range m, v (r+k)

theorem window_wave (s : Finset ℕ) (e : ℕ → ZMod Q) (b : ℕ → ℂ) (m : ℕ) :
    window m (wave s e b) = wave s e
      (fun d => b d * ∑ j ∈ range m, (ZMod.stdAddChar (e d))^j) := by
  funext r
  unfold window wave
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp_rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [add_mul, AddChar.map_add_eq_mul, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  ring

theorem chord (x : ℝ) : ‖cexp (↑(2*x) * I) - 1‖ ^ 2 = 4 * Real.sin x ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [sub_re,add_re,sub_im,add_im,ofReal_re,ofReal_im,mul_I_re,mul_I_im,
    one_im,one_re,Real.cos_two_mul,Real.sin_two_mul]
  linarith [Real.sin_sq_add_cos_sq x, congrArg (fun t : ℝ => t * Real.cos x ^ 2) (Real.sin_sq_add_cos_sq x)]

theorem gear_phase (u : ℕ) :
    ZMod.stdAddChar (↑u : ZMod Q) = cexp (↑(2*(Real.pi*(u/Q:ℝ))) * I) := by
  have h := ZMod.stdAddChar_coe (N:=Q) (u:ℤ)
  push_cast at h ⊢
  rw [h]
  congr 1
  ring


theorem geometric_power (m : ℕ) (x : ℝ) (hx : 0 < Real.sin x) :
    ‖∑ j ∈ range m, cexp (↑(2*x)*I)^j‖ ^2 =
    Real.sin (m*x)^2 / Real.sin x^2 := by
  have hn : cexp (↑(2*x)*I) ≠ 1 := by
    intro he
    have := chord x
    rw [he, sub_self,norm_zero] at this
    nlinarith
  have he : cexp (↑(2*x)*I)^m = cexp (↑(2*(m*x))*I) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [geom_sum_eq hn,he,norm_div,div_pow,chord,chord]
  field_simp

theorem sine_gap {X a : ℝ} (hX : 0 < X) (hl : 1/X ≤ a) (hu : a ≤ 1-1/X) :
    2/X ≤ Real.sin (Real.pi*a) := by
  have hp := Real.pi_pos
  have part (b : ℝ) (hb : 1/X ≤ b) (hc : b ≤ 1/2) : 2/X ≤ Real.sin (Real.pi*b) := by
    have := (by positivity : 0 < 1/X).trans_le hb
    apply le_trans _ (Real.mul_le_sin (by positivity : 0 ≤ Real.pi*b) (by nlinarith))
    rw [show 2 / Real.pi * (Real.pi*b) = 2*b by field_simp]
    rw [show 2/X = 2*(1/X) by ring]
    linarith
  rcases le_total a (1/2) with h|h
  · exact part a hl h
  · rw [← Real.sin_pi_sub, ← mul_one_sub]
    exact part _ (by linarith) (by linarith)

theorem gain_cap {X a : ℝ} (hX : 0 < X) (hl : 1/X ≤ a) (hu : a ≤ 1-1/X) (m : ℕ) :
    Real.sin (m*(Real.pi*a))^2 / Real.sin (Real.pi*a)^2 ≤ X^2/4 := by
  have h := sine_gap hX hl hu
  have h1 : 2 ≤ Real.sin (Real.pi*a)*X := (div_le_iff₀ hX).mp h
  have h2 := (by positivity : 0 < 2/X).trans_le h
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.sin_sq_add_cos_sq (m*(Real.pi*a)),sq_nonneg (Real.cos (m*(Real.pi*a))),
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h1 2]

theorem centered_shift (r c b : ℂ) : (r+b) - (c+b) = r-c := by ring

end RosZero
