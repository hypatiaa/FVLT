import PrefixCharacters
import UnconditionalMertens
import CrystalBridgeConverseC1

namespace AtlasLog
open Finset Filter ArithmeticFunction Ratioque.CrystalBridge
open scoped ArithmeticFunction.Moebius
noncomputable section

private abbrev trivialChar : DirichletCharacter ℂ 1 := 1

private theorem triv_val (n : ℕ) : trivialChar n = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton _)

private theorem untwisted_eq (t : ℝ) : twistedMertens trivialChar t =
    RHConnections.MertensCriterion.mertens t := by
  simp [twistedMertens,twistedCoeff,RHConnections.MertensCriterion.mertens,
    RHConnections.MertensCriterion.moebiusCoeff,triv_val]

private theorem trivial_bound (t : ℝ) (ht : 0≤t) : ‖twistedMertens trivialChar t‖ ≤ t := by
  unfold twistedMertens
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _n ∈ Icc 1 ⌊t⌋₊, (1:ℝ) := by
          apply sum_le_sum; intro n _
          rcases moebius_eq_or n with z|z|z <;> norm_num [twistedCoeff,triv_val,z]
       _ ≤ t := by simpa using Nat.floor_le ht

/-- Two extra log powers absorb the finite 2- and 3-power sieve ranges. -/
private theorem mertens_log23 :
    ∃ D : ℝ, 0≤D ∧ ∀ t ≥ Real.exp 1, ‖twistedMertens trivialChar t‖*(Real.log t)^23 ≤ D*t := by
  obtain ⟨a,C,ha,hC,h⟩ := RHConnections.FinitePerron.quantitative_mertens
  let F : ℝ := Nat.factorial 46
  refine ⟨C*(F/a^46),by dsimp [F]; positivity,?_⟩
  intro t ht
  have tp : 0<t := (Real.exp_pos _).trans_le ht
  have lp : 0≤Real.log t := Real.log_nonneg ((by norm_num : (1:ℝ)≤Real.exp 1).trans ht)
  let s := Real.sqrt (Real.log t)
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have power : (a*s)^46 = a^46*(Real.log t)^23 := by
    rw [mul_pow,show s^46=(s^2)^23 by ring,Real.sq_sqrt lp]
  have expb := Real.pow_div_factorial_le_exp (a*s) (mul_nonneg ha.le sp) 46
  rw [power] at expb
  have E : Real.exp (-(a*s))*(Real.log t)^23 ≤ F/a^46 := by
    rw [Real.exp_neg,←div_eq_inv_mul,div_le_div_iff₀ (Real.exp_pos _) (pow_pos ha _)]
    have fp : 0<F := by dsimp [F]; positivity
    have hle := (div_le_iff₀ fp).mp expb
    linarith
  rw [untwisted_eq]
  calc _ ≤ (C*t*Real.exp (-(a*s)))*(Real.log t)^23 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [neg_mul] using h t ht
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left E (mul_nonneg hC tp.le)]

private theorem prefix_envelope :
    ∃ D : ℝ, 0<D ∧ ∃ Y : ℝ, ∀ y ≥ Y, ∀ t : ℝ, 0≤t → t≤y →
      ‖twistedMertens trivialChar t‖ ≤ D*y/(Real.log y)^23 := by
  obtain ⟨C,hc,large⟩ := mertens_log23
  obtain ⟨W,slow⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop (23:ℝ) (by norm_num : (0:ℝ)<1/2)).bound (by norm_num : (0:ℝ)<1))
  refine ⟨1+2^23*C,by positivity,max W (Real.exp 1 ^ 2),?_⟩
  intro y hy t ht ty
  have y2 := (le_max_right W _).trans hy
  have y1 : 1<y := by nlinarith [Real.add_one_le_exp (1:ℝ)]
  have ly := Real.log_pos y1
  have slow' : (Real.log y)^23 ≤ Real.sqrt y := by
    simpa [Real.sqrt_eq_rpow,Real.norm_eq_abs,abs_of_pos ly,abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤y) _)]
      using slow y ((le_max_left W _).trans hy)
  rw [le_div_iff₀ (pow_pos ly _)]
  by_cases small : t≤Real.sqrt y
  · have z := mul_le_mul ((trivial_bound t ht).trans small) slow' (pow_nonneg ly.le _) (Real.sqrt_nonneg y)
    rw [←sq,Real.sq_sqrt (by linarith)] at z
    nlinarith [mul_nonneg hc (by linarith : 0≤y)]
  · have rt := (Real.le_sqrt (Real.exp_pos 1).le (by linarith)).mpr y2
    have htl : Real.exp 1 ≤ t := rt.trans (le_of_not_ge small)
    have tl : 0≤Real.log t := Real.log_nonneg ((by norm_num : (1:ℝ)≤Real.exp 1).trans htl)
    have lg := Real.log_le_log (Real.sqrt_pos.mpr (by linarith : 0<y)) (le_of_not_ge small)
    rw [Real.log_sqrt (by linarith)] at lg
    have pw := pow_le_pow_left₀ ly.le (show Real.log y≤2*Real.log t by linarith) 23
    rw [mul_pow] at pw
    nlinarith [mul_le_mul_of_nonneg_left pw (norm_nonneg (twistedMertens trivialChar t)),
      large t htl, mul_le_mul_of_nonneg_left ty hc]

private theorem range_bound (b : ℕ) (hb : 2≤b) (y : ℝ) (ly : 1≤Real.log y) (hy : 1≤y) :
    ((Nat.log b ⌊y⌋₊+1 : ℕ):ℝ) ≤ (1+1/Real.log b)*Real.log y := by
  have floorpos : 1≤⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have bp : (1:ℝ)<b := by exact_mod_cast hb
  have lb := Real.log_pos bp
  have le : (b:ℝ)^(Nat.log b ⌊y⌋₊) ≤ y :=
    (show (b:ℝ)^_≤(⌊y⌋₊:ℕ) by exact_mod_cast Nat.pow_log_le_self b (show ⌊y⌋₊≠0 by omega)).trans
      (Nat.floor_le (by linarith))
  have l := Real.log_le_log (by positivity) le
  rw [Real.log_pow] at l
  have z := (le_div_iff₀ lb).mpr l
  push_cast
  rw [add_mul,one_mul,one_div,←div_eq_inv_mul]
  linarith

theorem principal_prefix_identity (y : ℝ) : twistPrefix 1 y = twistedS6 trivialChar y := by
  unfold twistPrefix twistedS6 twistedCoprimeSum
  rw [Finset.sum_filter]
  have intervals : Ioc 0 ⌊y⌋₊ = Icc 1 ⌊y⌋₊ := by ext n; simp [Nat.succ_le_iff]
  rw [intervals]
  apply sum_congr rfl; intro n _
  have eqv : IsUnit (n:ZMod 12) ↔ n.Coprime 6 := by
    rw [ZMod.isUnit_iff_coprime]
    change n.Coprime (2*2*3) ↔ n.Coprime (2*3)
    simp only [Nat.coprime_mul_iff_right]; tauto
  by_cases h : n.Coprime 6
  · simp [h,MulChar.one_apply (eqv.mpr h),twistedCoeff,triv_val]
  · simp [h,(1 : Char12).map_nonunit (mt eqv.mp h)]

theorem principal_twist21 : Twist21 1 := by
  obtain ⟨D,hD,Y,env⟩ := prefix_envelope
  let A := 1 + 1/Real.log 2
  let B := 1 + 1/Real.log 3
  have ap : 0<A := by dsimp [A]; positivity
  have bp : 0<B := by dsimp [B]; positivity
  refine ⟨A*B*D,by positivity,max Y (Real.exp 1),?_⟩
  intro y hy
  have ey := (le_max_right Y _).trans hy
  have yp : 0<y := (Real.exp_pos _).trans_le ey
  have ly : 1≤Real.log y := (Real.le_log_iff_exp_le yp).mpr ey
  have lpos : 0<Real.log y := by linarith
  have y1 : 1≤y := (by norm_num : (1:ℝ)≤Real.exp 1).trans ey
  let h := D*y/(Real.log y)^23
  have hp : 0≤h := by dsimp [h]; positivity
  rw [principal_prefix_identity,twistedS6_eq_sum_twistedMertens trivialChar yp.le]
  have val1 (z : ZMod 1) : trivialChar z = 1 := MulChar.one_apply (isUnit_of_subsingleton _)
  simp only [val1,one_pow,one_mul]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _a ∈ range (Nat.log 2 ⌊y⌋₊+1), ∑ _b ∈ range (Nat.log 3 ⌊y⌋₊+1), h := by
          apply sum_le_sum; intro a _
          apply (norm_sum_le ..).trans; apply sum_le_sum; intro b _
          apply env y ((le_max_left ..).trans hy) _ (by positivity)
          apply div_le_self yp.le
          exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
       _ ≤ _ := by
          simp only [sum_const,card_range,nsmul_eq_mul]
          calc _ ≤ (A*Real.log y)*((B*Real.log y)*h) := by
                 gcongr
                 · exact range_bound 2 (by decide) y ly y1
                 · exact range_bound 3 (by decide) y ly y1
               _ = _ := by dsimp [h]; field_simp

theorem prefix21_of_nonprincipal (h : ∀ χ : Char12, χ ≠ 1 → Twist21 χ) : Prefix21 := by
  apply prefix_of_character_bounds; intro χ; by_cases p : χ=1
  · simpa [p] using principal_twist21
  · exact h χ p

end
end AtlasLog
