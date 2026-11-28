import Modes12

namespace AtlasLog
open Finset Filter ArithmeticFunction Ratioque.CrystalBridge
open scoped ArithmeticFunction.Moebius
noncomputable section

def weight3 (a : ZMod 3) : ℤ :=
  if a.val = 1 then 1 else if a.val = 2 then -1 else 0

def chi3 : DirichletCharacter ℂ 3 where
  toFun a := (weight3 a : ℂ)
  map_one' := by exact_mod_cast (show weight3 1 = 1 by decide)
  map_mul' a b := by
    exact_mod_cast (show ∀ u v : ZMod 3, weight3 (u*v) = weight3 u * weight3 v by decide) a b
  map_nonunit' a h := by
    have hc : ¬a.val.Coprime 3 := fun c => h (by simpa using (ZMod.isUnit_iff_coprime a.val 3).2 c)
    exact_mod_cast (show ∀ u : ZMod 3, ¬u.val.Coprime 3 → weight3 u = 0 by decide) a hc

theorem odd_mode_value (n : ℕ) :
    mode 1 n = if n.Coprime 2 then chi3 n else 0 := by
  have table : ∀ k : Fin 12, modeWeight 1 (k.val : ZMod 12) =
      if k.val % 2 = 1 then weight3 (k.val : ZMod 3) else 0 := by decide
  have h := table ⟨n%12,Nat.mod_lt n (by decide)⟩
  have e3 : ((n%12 : ℕ) : ZMod 3) = (n : ZMod 3) := by
    rw [ZMod.natCast_eq_natCast_iff]; exact Nat.mod_mod_of_dvd n (by decide)
  change modeWeight 1 ((n%12 : ℕ) : ZMod 12) =
    (if n%12%2=1 then weight3 ((n%12 : ℕ) : ZMod 3) else 0) at h
  rw [e3,Nat.mod_mod_of_dvd n (by decide : 2 ∣ 12)] at h
  simp only [ZMod.natCast_mod] at h
  have cp : n.Coprime 2 ↔ n%2=1 := by
    rw [Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]; omega
  by_cases b : n.Coprime 2
  · simp only [ite_eq_left b]; change (modeWeight 1 (n:ZMod 12):ℂ) = (weight3 (n:ZMod 3):ℂ); exact_mod_cast (by simpa [cp.mp b] using h : modeWeight 1 (n:ZMod 12)=weight3 (n:ZMod 3))
  · simp only [ite_eq_right b]; change (modeWeight 1 (n:ZMod 12):ℂ) = 0; exact_mod_cast (by simpa [mt cp.mpr b] using h : modeWeight 1 (n:ZMod 12)=0)

theorem odd_mode_prefix (y : ℝ) :
    twistPrefix (mode 1) y = twistedCoprimeSum chi3 2 y := by
  unfold twistPrefix twistedCoprimeSum
  rw [Finset.sum_filter, show Ioc 0 ⌊y⌋₊ = Icc 1 ⌊y⌋₊ by ext n; simp [Nat.succ_le_iff]]
  apply sum_congr rfl; intro n _
  rw [odd_mode_value]; by_cases h : n.Coprime 2 <;> simp [h,twistedCoeff,mul_comm]

/-- The even squarefree terms reproduce the odd prefix at half the cutoff with a plus sign. -/
theorem full_eq_odd_add_half (y : ℝ) :
    twistedMertens chi3 y = twistPrefix (mode 1) y + twistPrefix (mode 1) (y/2) := by
  have c : chi3 (2:ZMod 3) = -1 := by
    change (weight3 2 : ℂ) = -1
    exact_mod_cast (show weight3 2 = -1 by decide)
  simp only [odd_mode_prefix]
  simpa [twistedCoprimeSum,twistedMertens,c] using
    twistedCoprimeSum_sieve_prime chi3 Nat.prime_two (Nat.coprime_one_right 2) y

def FullThree21 : Prop := ∃ B : ℝ, 0 < B ∧ ∃ Y : ℝ, ∀ y ≥ Y,
  ‖twistedMertens chi3 y‖ ≤ B*y/(Real.log y)^21

private def w (y : ℝ) := y / (Real.log y)^21

private theorem half_weight {y : ℝ} (hy : Real.exp 100 ≤ y) : w (y/2) ≤ 3/4*w y := by
  have yp := (Real.exp_pos 100).trans_le hy
  have ly : 100 ≤ Real.log y := (Real.le_log_iff_exp_le yp).mpr hy
  have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have p : 0 < Real.log (y/2) := by rw [Real.log_div yp.ne' (by norm_num)]; linarith
  have q : Real.log y ≤ 100/99 * Real.log (y/2) := by rw [Real.log_div yp.ne' (by norm_num)]; linarith
  have z := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log y) q 21
  rw [mul_pow] at z
  have k : (100/99:ℝ)^21 ≤ 3/2 := by norm_num
  have h := z.trans (mul_le_mul_of_nonneg_right k (pow_nonneg p.le 21))
  unfold w
  field_simp [p.ne',show Real.log y ≠ 0 by linarith]
  nlinarith [mul_le_mul_of_nonneg_left h yp.le]

private theorem odd_trivial (y : ℝ) (hy : 0 ≤ y) : ‖twistPrefix (mode 1) y‖ ≤ y := by
  unfold twistPrefix
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _n ∈ Ioc 0 ⌊y⌋₊, (1:ℝ) := by
          apply sum_le_sum; intro n _
          have h := (mode 1).norm_le_one (n:ZMod 12)
          rcases moebius_eq_or n with z|z|z <;> simp_all
       _ ≤ y := by simpa using Nat.floor_le hy

theorem odd_mod_three_iff_full : Twist21 (mode 1) ↔ FullThree21 := by
  constructor
  · rintro ⟨B,b,Y,h⟩
    refine ⟨2*B,by positivity,max (2*max 1 Y) (Real.exp 100),?_⟩
    intro y hy
    have m := (le_max_left (2*max 1 Y) _).trans hy
    have e := (le_max_right (2*max 1 Y) _).trans hy
    have y0 := (Real.exp_pos 100).trans_le e
    have l : 0<Real.log y := by have := (Real.le_log_iff_exp_le y0).mpr e; linarith
    have hyh : Y ≤ y/2 := by linarith [le_max_right (1:ℝ) Y]
    have hyf : Y ≤ y := by linarith
    rw [full_eq_odd_add_half]
    apply (norm_add_le ..).trans
    have half := mul_le_mul_of_nonneg_left (half_weight e) b.le
    have wy : 0≤w y := by unfold w; positivity
    have h1 : ‖twistPrefix (mode 1) y‖ ≤ B*w y := by simpa [w,mul_div_assoc] using h y hyf
    have h2 : ‖twistPrefix (mode 1) (y/2)‖ ≤ B*w (y/2) := by simpa [w,mul_div_assoc] using h (y/2) hyh
    calc _ ≤ 2*B*w y := by nlinarith [mul_nonneg b.le wy]
         _ = _ := by unfold w; ring
  · rintro ⟨B,b,Y,h⟩
    let Z := max Y (Real.exp 100)
    let C := 4*B + (Real.log (2*Z))^21
    have ez : Real.exp 100 ≤ Z := le_max_right .. 
    have z1 : 1 < Z := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<100)).trans_le ez
    have lp : 0<Real.log (2*Z) := Real.log_pos (by linarith)
    have c4 : 4*B ≤ C := by dsimp [C]; linarith [pow_nonneg lp.le 21]
    refine ⟨C,by linarith,Z,?_⟩
    suffices main : ∀ n : ℕ, ∀ y : ℝ, ⌊y⌋₊ = n → Z ≤ y → ‖twistPrefix (mode 1) y‖ ≤ C*w y by
      intro y hy; simpa [w,mul_div_assoc] using main _ y rfl hy
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y fl hy
      have y1 : 1<y := z1.trans_le hy
      have yp : 0<y := by linarith
      have ly := Real.log_pos y1
      by_cases small : y < 2*Z
      · have q := pow_le_pow_left₀ ly.le (Real.log_le_log yp small.le) 21
        have qc : (Real.log y)^21 ≤ C := by dsimp [C]; linarith
        apply (odd_trivial y yp.le).trans
        unfold w; rw [←mul_div_assoc,le_div_iff₀ (pow_pos ly _)]
        nlinarith [mul_le_mul_of_nonneg_left qc yp.le]
      · have yh : Z ≤ y/2 := by linarith
        have step : ⌊y/2⌋₊ < n := by
          rw [←fl,Nat.floor_lt (by positivity)]
          have hf := Nat.lt_floor_add_one y
          linarith
        have ih' := ih _ step (y/2) rfl yh
        have f : ‖twistedMertens chi3 y‖ ≤ B*w y := by
          simpa [w,mul_div_assoc] using h y ((le_max_left ..).trans hy)
        have s : twistPrefix (mode 1) y = twistedMertens chi3 y - twistPrefix (mode 1) (y/2) := by rw [full_eq_odd_add_half]; abel
        rw [s]; apply (norm_sub_le ..).trans
        have hw := mul_le_mul_of_nonneg_left (half_weight (ez.trans hy)) (by linarith : 0≤C)
        have wy : 0≤w y := by unfold w; positivity
        nlinarith [mul_le_mul_of_nonneg_right c4 wy]

end
end AtlasLog
