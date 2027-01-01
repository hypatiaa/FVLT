import RosZero
noncomputable section
open RosetteSmallPrime.ClockFourth Finset Complex
namespace RosZero.Half
set_option maxHeartbeats 4000000
abbrev Q := period 12
abbrev T := ZMod Q
abbrev χ : T → ℂ := ZMod.stdAddChar
theorem period_twelve : Q = 72 := by decide +kernel

theorem table : support 12 = {1,2,3,4,6,8,9,12} := by decide +kernel

def row (d : ℕ) := ∑ j ∈ Icc 1 (12/d), ArithmeticFunction.moebius j

theorem coeff (d : ℕ) : mertensCoefficient 12 d = (row d : ℝ) := by
  simp [row,mertensCoefficient]

def moving (r : T) := clock (support 12) (frequency 12) (mertensCoefficient 12) r + 2

theorem six (r : T) :
    moving r = -χ (r*9) - χ (r*8) - χ (r*18) + χ (r*27) + χ (r*16) + χ (r*26) := by
  have rows : row 1 = -2 ∧ row 2 = -1 ∧ row 3 = -1 ∧ row 4 = -1 ∧
      row 6 = 0 ∧ row 8 = 1 ∧ row 9 = 1 ∧ row 12 = 1 := by decide +kernel
  have slots : frequency 12 1 = 0 ∧ frequency 12 2 = 9 ∧ frequency 12 3 = 8 ∧
      frequency 12 4 = 18 ∧ frequency 12 8 = 27 ∧ frequency 12 9 = 16 ∧
      frequency 12 12 = 26 := by decide +kernel
  obtain ⟨r1,r2,r3,r4,r6,r8,r9,r12⟩ := rows
  obtain ⟨f1,f2,f3,f4,f8,f9,f12⟩ := slots
  simp [moving,clock,table,coeff,r1,r2,r3,r4,r6,r8,r9,r12,f1,f2,f3,f4,f8,f9,f12,χ]
  ring

def block (r : T) := ∑ k ∈ range 36, moving (r + (k+1 : ℕ))

private theorem sum_mode (r e : T) (hne : e ≠ 0) (h : 36*e = 0) :
    (∑ k ∈ range 36, χ ((r + (k+1 : ℕ))*e)) = 0 := by
  have ht : χ e ≠ 1 := fun he => hne (ZMod.injective_stdAddChar
    (show χ e = χ 0 by simpa [χ] using he))
  have hh : χ e ^ 36 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, show (↑(36:ℕ):T) = 36 by norm_num, h]
    simp
  have hm : (∑ k ∈ range 36, χ e ^ k) = 0 := by
    exact (mul_eq_zero.mp ((geom_sum_mul (χ e) 36).trans (sub_eq_zero.mpr hh))).resolve_right (sub_ne_zero.mpr ht)
  have step (k : ℕ) : χ ((r + (k+1 : ℕ))*e) = χ (r*e)*χ e*(χ e)^k := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    push_cast
    ring_nf
  simp_rw [step]
  rw [← mul_sum, hm, mul_zero]

private theorem four (r e : T) (hne : e ≠ 0) (h : 36*e = 4*e) :
    (∑ k ∈ range 36, χ ((r + (k+1 : ℕ))*e)) =
      χ (r*e) * (χ e + χ e^2 + χ e^3 + χ e^4) := by
  have ht : χ e ≠ 1 := fun he => hne (ZMod.injective_stdAddChar
    (show χ e = χ 0 by simpa [χ] using he))
  have hh : χ e ^ 36 = χ e^4 := by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, nsmul_eq_mul]
    norm_num
    rw [h]
  have step (k : ℕ) : χ ((r + (k+1 : ℕ))*e) = χ (r*e)*χ e*(χ e)^k := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    push_cast
    ring_nf
  simp_rw [step]
  rw [← mul_sum]
  apply mul_right_cancel₀ (sub_ne_zero.mpr ht)
  rw [mul_assoc (χ (r*e)*χ e), geom_sum_mul,hh]
  ring

theorem quarter : χ 18 = I := by
  unfold χ
  rw [show (18:T) = ((18:ℤ):T) by norm_num, ZMod.stdAddChar_coe]
  rw [period_twelve]
  push_cast
  rw [show (2:ℂ)*Real.pi*I*18/72 = (Real.pi:ℂ)/2*I by ring, exp_pi_div_two_mul_I]

theorem eighth : χ 9 ^ 2 = I := by
  unfold χ
  rw [sq, ← AddChar.map_add_eq_mul, show (9:T)+9 = 18 by decide +kernel]
  exact quarter

theorem third : χ 27 = χ 9 * I := by
  rw [← quarter, ← AddChar.map_add_eq_mul, show (9:T)+18 = 27 by decide +kernel]

def middle := χ 9 + χ 27 - 1

theorem decomposition (r : T) :
    block r = χ (r*27) * (middle - I) - χ (r*9) * (middle + I) := by
  have ninth : χ 9 + χ 9^2 + χ 9^3 + χ 9^4 = middle + I := by
    unfold middle
    rw [third, show χ 9^3 = χ 9 * χ 9^2 by ring, show χ 9^4 = (χ 9^2)^2 by ring, eighth, I_sq]
    ring
  have last : χ 27 + χ 27^2 + χ 27^3 + χ 27^4 = middle - I := by
    unfold middle
    rw [third, show (χ 9 * I)^3 = (χ 9 * I) * (χ 9 * I)^2 by ring,
      show (χ 9 * I)^4 = ((χ 9 * I)^2)^2 by ring,mul_pow,eighth,I_sq]
    linear_combination (1 - χ 9) * I_sq
  simp only [block,six,sum_add_distrib,sum_sub_distrib,sum_neg_distrib]
  rw [sum_mode r 8 (by decide +kernel) (by decide +kernel),
      sum_mode r 18 (by decide +kernel) (by decide +kernel),
      sum_mode r 16 (by decide +kernel) (by decide +kernel),
      sum_mode r 26 (by decide +kernel) (by decide +kernel),
      four r 9 (by decide +kernel) (by decide +kernel),
      four r 27 (by decide +kernel) (by decide +kernel), ninth,last]
  ring

theorem halfway : (-2:ℂ) + block 0 / 36 = -2 - I / 18 := by
  rw [decomposition]
  simp
  ring

theorem middle_norm : ‖middle‖^2 = 3 := by
  let w := χ 9 + χ 27
  have hw : w^2 = -2 := by
    unfold w
    rw [third]
    linear_combination (1+I)^2 * eighth + (I+2)*I_sq
  have he := congrArg Complex.im hw
  have hr := congrArg Complex.re hw
  simp [sq] at he hr
  have hz : w.re = 0 := by
    by_contra hn
    have hi : w.im = 0 := (mul_eq_zero.mp (show w.re*w.im = 0 by linarith)).resolve_left hn
    rw [hi] at hr
    nlinarith
  change ‖w - 1‖^2 = 3
  rw [← normSq_eq_norm_sq,normSq_apply]
  simp [hz]
  nlinarith

private theorem parallelogram (a b : ℂ) :
    ‖a-b‖^2 + ‖a+b‖^2 = 2*(‖a‖^2 + ‖b‖^2) := by
  simp only [← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,add_re,add_im]
  ring

theorem complement (r : T) : ‖block r‖^2 + ‖block (r+2)‖^2 = 16 := by
  have hi : χ 54 = -I := by
    unfold χ
    rw [show (54:T) = 18+18+18 by decide +kernel, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    change χ 18 * χ 18 * χ 18 = -I
    rw [quarter, I_mul_I,neg_one_mul]
  have rot : block (r+2) = -I * (χ (r*27)*(middle-I) + χ (r*9)*(middle+I)) := by
    rw [decomposition,add_mul,add_mul, show (2:T)*27 = 54 by decide +kernel,
      show (2:T)*9 = 18 by decide +kernel]
    simp only [χ,AddChar.map_add_eq_mul]
    change χ (r*27)*χ 54*(middle-I)-χ (r*9)*χ 18*(middle+I)=_
    rw [hi,quarter]
    ring
  rw [rot,decomposition,norm_mul,norm_neg,norm_I,one_mul,parallelogram]
  have hu (x : T) : ‖χ x‖ = 1 := by simp [χ, ZMod.stdAddChar_apply]
  rw [norm_mul,norm_mul,hu,hu,one_mul,one_mul,parallelogram,middle_norm,norm_I]
  norm_num

theorem mean_square : (∑ r : T, ‖block r‖^2) / 72 = 8 := by
  have h := sum_congr (s₁ := (univ : Finset T)) rfl (fun r _ => complement r)
  have e := Equiv.sum_comp (Equiv.addRight (2:T)) (fun r => ‖block r‖^2)
  change ∑ r : T, ‖block (r+2)‖^2 = ∑ r : T, ‖block r‖^2 at e
  rw [sum_add_distrib,e,sum_const,card_univ,ZMod.card] at h
  conv_rhs at h => rw [period_twelve]
  norm_num at h
  linarith

theorem energy :
    ∑ d ∈ (support 12).erase 1, mertensCoefficient 12 d ^ 2 = 6 := by
  have rows : row 2 = -1 ∧ row 3 = -1 ∧ row 4 = -1 ∧
      row 6 = 0 ∧ row 8 = 1 ∧ row 9 = 1 ∧ row 12 = 1 := by decide +kernel
  obtain ⟨r2,r3,r4,r6,r8,r9,r12⟩ := rows
  norm_num [table,coeff,r2,r3,r4,r6,r8,r9,r12]

theorem shuffle_value :
    36 * ((Q:ℝ)-36) / ((Q:ℝ)-1) * (∑ d ∈ (support 12).erase 1, mertensCoefficient 12 d ^ 2)
      = 7776/71 := by
  rw [period_twelve,energy]
  norm_num

theorem actual_white :
    (∑ j ∈ range 36, clock (support 12) (frequency 12) (mertensCoefficient 12)
      (↑(j+1:ℕ) : T)) / 36 = -2 - I / 18 := by
  have h := halfway
  simp only [block,moving,zero_add,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h ⊢
  linear_combination h
end RosZero.Half
#print axioms RosZero.Half.actual_white
#print axioms RosZero.Half.mean_square
#print axioms RosZero.Half.shuffle_value
namespace RosZero.Half

def oddPart (r : T) := χ (r * 27) - χ (r * 9)

theorem remaining_four : oddPart 1 = -(Real.sqrt 2 : ℂ) ∧ oddPart 2 = -2*I ∧
    oddPart 3 = (Real.sqrt 2 : ℂ) ∧ oddPart 4 = 0 := by
  have root : χ 9 = (Real.sqrt 2 : ℂ)/2 + (Real.sqrt 2 : ℂ)/2 * I := by
    unfold χ
    rw [show (9:T) = ((9:ℤ):T) by norm_num, ZMod.stdAddChar_coe, period_twelve]
    push_cast
    rw [show (2:ℂ)*Real.pi*I*9/72 = (Real.pi:ℂ)/4*I by ring,
      show (Real.pi:ℂ)/4 = ((Real.pi/4:ℝ):ℂ) by push_cast; rfl,
      exp_ofReal_mul_I,Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    rfl
  have o : oddPart 1 = -(Real.sqrt 2 : ℂ) := by
    rw [oddPart,one_mul,one_mul,third,root]
    linear_combination ((Real.sqrt 2 : ℂ)/2) * I_sq
  have e : oddPart 2 = -2*I := by
    rw [oddPart,show (2:T)*27 = 18+18+18 by decide +kernel,
      show (2:T)*9 = 18 by decide +kernel]
    simp only [χ,AddChar.map_add_eq_mul]
    change χ 18 * χ 18 * χ 18 - χ 18 = -2 * I
    rw [quarter,I_mul_I]
    ring
  refine ⟨o,e,?_,?_⟩
  · rw [oddPart,show (3:T)*27 = 9 by decide +kernel,show (3:T)*9 = 27 by decide +kernel]
    rw [oddPart,one_mul,one_mul] at o
    linear_combination -o
  · rw [oddPart,show (4:T)*27 = 4*9 by decide +kernel,sub_self]

end RosZero.Half
#print axioms RosZero.Half.remaining_four
