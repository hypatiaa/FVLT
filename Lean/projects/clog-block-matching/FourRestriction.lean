import Modes12

namespace AtlasLog.ConductorFour
open Finset Filter ArithmeticFunction Ratioque.CrystalBridge
open scoped ArithmeticFunction.Moebius
noncomputable section

def weight4 (a : ZMod 4) : ℤ :=
  if a.val = 1 then 1 else if a.val = 3 then -1 else 0

def chi4 : DirichletCharacter ℂ 4 where
  toFun a := (weight4 a : ℂ)
  map_one' := by exact_mod_cast (show weight4 1 = 1 by decide)
  map_mul' a b := by
    exact_mod_cast (show ∀ u v : ZMod 4, weight4 (u*v) = weight4 u * weight4 v by decide) a b
  map_nonunit' a h := by
    have hc : ¬a.val.Coprime 4 := fun c => h (by simpa using (ZMod.isUnit_iff_coprime a.val 4).2 c)
    exact_mod_cast (show ∀ u : ZMod 4, ¬u.val.Coprime 4 → weight4 u = 0 by decide) a hc


theorem mode_value (n : ℕ) :
    mode 2 n = if n.Coprime 3 then chi4 n else 0 := by
  have table : ∀ k : Fin 12, modeWeight 2 (k.val : ZMod 12) =
      if k.val % 3 ≠ 0 then weight4 (k.val : ZMod 4) else 0 := by decide
  have h := table ⟨n%12,Nat.mod_lt n (by decide)⟩
  have e4 : ((n%12 : ℕ) : ZMod 4) = (n : ZMod 4) := by
    rw [ZMod.natCast_eq_natCast_iff]; exact Nat.mod_mod_of_dvd n (by decide)
  change modeWeight 2 ((n%12 : ℕ) : ZMod 12) =
    (if n%12%3≠0 then weight4 ((n%12 : ℕ) : ZMod 4) else 0) at h
  rw [e4,Nat.mod_mod_of_dvd n (by decide : 3 ∣ 12)] at h
  simp only [ZMod.natCast_mod] at h
  have cp : n.Coprime 3 ↔ n%3≠0 := by
    rw [Nat.coprime_comm,Nat.prime_three.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]
  by_cases b : n.Coprime 3
  · simp only [ite_eq_left b]; change (modeWeight 2 (n:ZMod 12):ℂ) = (weight4 (n:ZMod 4):ℂ); exact_mod_cast (by simpa [cp.mp b] using h : modeWeight 2 (n:ZMod 12)=weight4 (n:ZMod 4))
  · simp only [ite_eq_right b]; change (modeWeight 2 (n:ZMod 12):ℂ) = 0; exact_mod_cast (by simpa [mt cp.mpr b] using h : modeWeight 2 (n:ZMod 12)=0)

theorem mode_prefix (y : ℝ) :
    twistPrefix (mode 2) y = twistedCoprimeSum chi4 3 y := by
  unfold twistPrefix twistedCoprimeSum
  rw [Finset.sum_filter, show Ioc 0 ⌊y⌋₊ = Icc 1 ⌊y⌋₊ by ext n; simp [Nat.succ_le_iff]]
  apply sum_congr rfl; intro n _
  rw [mode_value]; by_cases h : n.Coprime 3 <;> simp [h,twistedCoeff,mul_comm]

/-- The squarefree multiples of three reproduce the restricted prefix at one third of the cutoff with a plus sign. -/
theorem full_eq_restricted_add_third (y : ℝ) :
    twistedMertens chi4 y = twistPrefix (mode 2) y + twistPrefix (mode 2) (y/3) := by
  have c : chi4 (3:ZMod 4) = -1 := by
    change (weight4 3 : ℂ) = -1
    exact_mod_cast (show weight4 3 = -1 by decide)
  simp only [mode_prefix]
  simpa [twistedCoprimeSum,twistedMertens,c] using
    twistedCoprimeSum_sieve_prime chi4 Nat.prime_three (Nat.coprime_one_right 3) y

def FullFour21 : Prop := ∃ B : ℝ, 0 < B ∧ ∃ Y : ℝ, ∀ y ≥ Y,
  ‖twistedMertens chi4 y‖ ≤ B*y/(Real.log y)^21

private def w (y : ℝ) := y / (Real.log y)^21

private theorem third_weight {y : ℝ} (hy : Real.exp 100 ≤ y) : w (y/3) ≤ 3/4*w y := by
  have yp := (Real.exp_pos 100).trans_le hy
  have ly : 100 ≤ Real.log y := (Real.le_log_iff_exp_le yp).mpr hy
  have l3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have p : 0 < Real.log (y/3) := by rw [Real.log_div yp.ne' (by norm_num)]; linarith
  have q : Real.log y ≤ 100/98 * Real.log (y/3) := by rw [Real.log_div yp.ne' (by norm_num)]; linarith
  have z := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log y) q 21
  rw [mul_pow] at z
  have k : (100/98:ℝ)^21 ≤ 2 := by norm_num
  have h := z.trans (mul_le_mul_of_nonneg_right k (pow_nonneg p.le 21))
  unfold w
  field_simp [p.ne',show Real.log y ≠ 0 by linarith]
  nlinarith [pow_nonneg p.le 21]

private theorem restricted_trivial (y : ℝ) (hy : 0 ≤ y) : ‖twistPrefix (mode 2) y‖ ≤ y := by
  unfold twistPrefix
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _n ∈ Ioc 0 ⌊y⌋₊, (1:ℝ) := by
          apply sum_le_sum; intro n _
          have h := (mode 2).norm_le_one (n:ZMod 12)
          rcases moebius_eq_or n with z|z|z <;> simp_all
       _ ≤ y := by simpa using Nat.floor_le hy


theorem restricted_of_full : FullFour21 → Twist21 (mode 2) := by
  rintro ⟨B,b,Y,h⟩
  let Z := max Y (Real.exp 100)
  let C := 4*B + (Real.log (3*Z))^21
  have ez : Real.exp 100 ≤ Z := le_max_right .. 
  have z1 : 1 < Z := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<100)).trans_le ez
  have lp : 0<Real.log (3*Z) := Real.log_pos (by linarith)
  have c4 : 4*B ≤ C := by dsimp [C]; linarith [pow_nonneg lp.le 21]
  refine ⟨C,by linarith,Z,?_⟩
  suffices main : ∀ n : ℕ, ∀ y : ℝ, ⌊y⌋₊ = n → Z ≤ y → ‖twistPrefix (mode 2) y‖ ≤ C*w y by
    intro y hy; simpa [w,mul_div_assoc] using main _ y rfl hy
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y fl hy
    have y1 : 1<y := z1.trans_le hy
    have yp : 0<y := by linarith
    have ly := Real.log_pos y1
    by_cases small : y < 3*Z
    · have q := pow_le_pow_left₀ ly.le (Real.log_le_log yp small.le) 21
      have qc : (Real.log y)^21 ≤ C := by dsimp [C]; linarith
      apply (restricted_trivial y yp.le).trans
      unfold w; rw [←mul_div_assoc,le_div_iff₀ (pow_pos ly _)]
      nlinarith [mul_le_mul_of_nonneg_left qc yp.le]
    · have yh : Z ≤ y/3 := by linarith
      have step : ⌊y/3⌋₊ < n := by
        rw [←fl,Nat.floor_lt (by positivity)]
        have hf := Nat.lt_floor_add_one y
        linarith
      have ih' := ih _ step (y/3) rfl yh
      have f : ‖twistedMertens chi4 y‖ ≤ B*w y := by
        simpa [w,mul_div_assoc] using h y ((le_max_left ..).trans hy)
      have s : twistPrefix (mode 2) y = twistedMertens chi4 y - twistPrefix (mode 2) (y/3) := by rw [full_eq_restricted_add_third]; abel
      rw [s]; apply (norm_sub_le ..).trans
      have hw := mul_le_mul_of_nonneg_left (third_weight (ez.trans hy)) (by linarith : 0≤C)
      have wy : 0≤w y := by unfold w; positivity
      nlinarith [mul_le_mul_of_nonneg_right c4 wy]

end
end AtlasLog.ConductorFour
