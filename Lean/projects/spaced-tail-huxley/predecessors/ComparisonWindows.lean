import ProductEstimate

namespace AtlasLog.ComparisonWindows
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

abbrev θ : ℝ := 7/12+1/200
abbrev β : ℝ := 7/12+1/400

/-- A fixed length at each real start, with no exceptional starts. -/
def SingleLength12 : Prop := ∃ A : ℝ, 0 < A ∧ ∃ Y : ℝ, ∀ t ≥ Y, ∀ r ∈ residues,
    |windowSum 12 r t (t^β)| ≤ A*t^β/Real.log t

private theorem endpoint_bound {B x H : ℝ} {r : ℕ} (hb : 0<B) (xp : 0<x)
    (lp : 0<Real.log x) (h0 : 0≤H) (hx : H≤x)
    (a : |residuePrefix r x| ≤ B*x/(Real.log x)^21)
    (b : |residuePrefix r (x+H)| ≤ B*(x+H)/(Real.log (x+H))^21) :
    |windowSum 12 r x H| ≤ 3*B*x/(Real.log x)^21 := by
  rw [window_prefix_difference _ _ _ h0]
  have inc := Real.log_le_log xp (show x≤x+H by linarith)
  apply (abs_sub _ _).trans
  have b' := b.trans (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<(Real.log x)^21)
    (pow_le_pow_left₀ lp.le inc 21))
  calc _ ≤ B*(x+H)/(Real.log x)^21 + B*x/(Real.log x)^21 := add_le_add b' a
       _ ≤ _ := by rw [←add_div]; gcongr; nlinarith [mul_le_mul_of_nonneg_left hx hb.le]

/-- A uniform unconditional comparison on the upper half of the reference range. -/
theorem upper_half_comparison : ∃ C : ℝ, 0<C ∧ ∃ Y : ℝ, ∀ x ≥ Y, ∀ H : ℝ,
    referenceLength x / 2 ≤ H → H ≤ referenceLength x → ∀ r ∈ residues,
    |windowMean r x H - windowMean r x (referenceLength x)| ≤ C/Real.log x := by
  obtain ⟨B,hB,Y,sw⟩ := ProductTwelve.prefix21
  refine ⟨9*B,by positivity,max Y (Real.exp 1),?_⟩
  intro x hx H hlo hhi r hr
  have xe := (le_max_right Y _).trans hx
  have xp := (Real.exp_pos 1).trans_le xe
  have l := (Real.le_log_iff_exp_le xp).mpr xe
  have lp : 0<Real.log x := by linarith
  have yx := (le_max_left Y _).trans hx
  have kp : 0<referenceLength x := div_pos xp (pow_pos lp _)
  have kx : referenceLength x ≤ x := div_le_self xp.le (one_le_pow₀ l)
  have hp : 0<H := by linarith
  have ref := reference_from_prefix B x hB xp l r (sw x yx r hr) (sw _ (by linarith : Y≤x+referenceLength x) r hr)
  have short := endpoint_bound hB xp lp hp.le (hhi.trans kx) (sw x yx r hr) (sw _ (by linarith : Y≤x+H) r hr)
  have loss : x ≤ 2*H*(Real.log x)^20 := by
    have t : x/(Real.log x)^20 ≤ 2*H := by change referenceLength x ≤ _; linarith
    exact (div_le_iff₀ (pow_pos lp _)).mp t
  have s : |windowMean r x H| ≤ 6*B/Real.log x := by
    unfold windowMean; rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    apply short.trans
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (pow_pos lp _) lp]
    calc 3*B*x*Real.log x ≤ 3*B*(2*H*(Real.log x)^20)*Real.log x := by gcongr
         _ = _ := by ring
  exact (abs_sub _ _).trans ((add_le_add s ref).trans_eq (by ring))

private theorem trivial_tail (r : ℕ) {y h : ℝ} (hy : 0≤y) (hh : 0≤h) :
    |windowSum 12 r y h| ≤ h+1 := by
  unfold windowSum
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _n ∈ Ioc ⌊y⌋₊ ⌊y+h⌋₊, (1:ℝ) := by
          apply sum_le_sum; intro n _
          split_ifs
          · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
          · norm_num
       _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
          rw [Nat.cast_sub (Nat.floor_le_floor (show y≤y+h by linarith))]
          linarith [Nat.floor_le (show 0≤y+h by linarith),Nat.lt_floor_add_one y]

/-- Greedy tiling by the prescribed length at each new start. Only the final
incomplete tile pays the trivial error, once for the whole window. -/
theorem tiled_sum {A x H : ℝ} {r : ℕ} (hx : 1 < x) (hH : 0≤H) (hxH : H≤x)
    (hA : 0<A) (block : ∀ t ∈ Set.Icc x (x+H),
      |windowSum 12 r t (t^β)| ≤ A*t^β/Real.log t) :
    |windowSum 12 r x H| ≤ (A/Real.log x)*H + ((2*x)^β+1) := by
  let z := x+H
  have lp := Real.log_pos hx
  have rate : 0≤A/Real.log x := by positivity
  have cover : ∀ n : ℕ, ∀ t ∈ Set.Icc x z, ⌊z-t⌋₊=n →
      |windowSum 12 r t (z-t)| ≤ (A/Real.log x)*(z-t) + ((2*x)^β+1) := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht hn
      have tp : 0<t := lt_trans zero_lt_one (hx.trans_le ht.1)
      let d := t^β
      have hd : 1≤d := Real.one_le_rpow (hx.le.trans ht.1) (by norm_num [β])
      have t2 : t≤2*x := by dsimp [z] at ht; linarith [ht.2]
      have dt : d ≤ (2*x)^β := Real.rpow_le_rpow tp.le t2 (by norm_num [β])
      by_cases fits : t+d ≤ z
      · have rem : 0≤z-(t+d) := by linarith
        have drop : ⌊z-(t+d)⌋₊ < n := by
          rw [←hn,Nat.floor_lt rem]
          linarith [Nat.lt_floor_add_one (z-t)]
        have ht' : t+d ∈ Set.Icc x z := ⟨by linarith [ht.1],fits⟩
        have tail := ih _ drop _ ht' rfl
        have head := block t ht
        have hcost : |windowSum 12 r t d| ≤ A/Real.log x*d := by
          apply head.trans
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_left (by positivity) lp (Real.log_le_log (by linarith) ht.1)
        have split : windowSum 12 r t (z-t) =
            windowSum 12 r t d + windowSum 12 r (t+d) (z-(t+d)) := by
          rw [window_prefix_difference _ _ _ (by linarith [ht.2]),window_prefix_difference _ _ _ (by linarith : 0≤d),
            window_prefix_difference _ _ _ rem,add_sub_cancel,add_sub_cancel]; ring
        rw [split]; exact (abs_add_le ..).trans ((add_le_add hcost tail).trans_eq (by ring))
      · have t0 : 0≤z-t := by linarith [ht.2]
        have last : z-t ≤ (2*x)^β := (show z-t < d by linarith only [lt_of_not_ge fits]).le.trans dt
        exact (trivial_tail r tp.le t0).trans ((add_le_add last (le_refl (1:ℝ))).trans
          (le_add_of_nonneg_left (mul_nonneg rate t0)))
  simpa [z] using cover _ x ⟨le_rfl,by dsimp [z]; linarith⟩ rfl

theorem comparison_of_single_length (s : SingleLength12) : PartIComparison12 := by
  obtain ⟨A,hA,Y,block⟩ := s
  obtain ⟨B,hB,Z,sw⟩ := ProductTwelve.prefix21
  have asym := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1/400)).bound
    (by norm_num : (0:ℝ)<1)
  obtain ⟨W,hw⟩ := eventually_atTop.1 asym
  refine ⟨A+3+3*B,by positivity,max (max Y Z) (max W (Real.exp 1)),?_⟩
  intro x hx H hlo hhi r hr
  have yz := (le_max_left ..).trans hx
  have we := (le_max_right ..).trans hx
  have yx := (le_max_left Y Z).trans yz
  have zx := (le_max_right Y Z).trans yz
  have xe := (le_max_right W (Real.exp 1)).trans we
  have x1 := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le xe
  have xp := zero_lt_one.trans x1
  have l := (Real.le_log_iff_exp_le xp).mpr xe
  have lp := Real.log_pos x1
  have kp : 0<referenceLength x := div_pos xp (pow_pos lp _)
  have kx : referenceLength x ≤ x := div_le_self xp.le (one_le_pow₀ l)
  have hp : 0<H := (Real.rpow_pos_of_pos xp _).trans_le hlo
  have ts := tiled_sum x1 hp.le (hhi.trans kx) hA (fun t ht => block t (yx.trans ht.1) r hr)
  have ref := reference_from_prefix B x hB xp l r (sw x zx r hr) (sw _ (by linarith : Z≤x+referenceLength x) r hr)
  have logb : Real.log x ≤ x^(1/400:ℝ) := by
    have w := hw x ((le_max_left W _).trans we)
    simp only [Real.rpow_one,Real.norm_eq_abs,one_mul,abs_of_pos lp,abs_of_nonneg (Real.rpow_nonneg xp.le _)] at w
    exact w
  have u := Real.one_le_rpow x1.le (by norm_num [β] : 0≤β)
  have two : (2:ℝ)^β ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num [β] : β≤1)
  have scale : x^β*Real.log x ≤ H := by
    calc _ ≤ x^β * x^(1/400:ℝ) := by gcongr
         _ = x^θ := by rw [←Real.rpow_add xp]; norm_num [θ,β]
         _ ≤ H := hlo
  have tail : ((2*x)^β+1)*Real.log x ≤ 3*H := by
    rw [Real.mul_rpow (by norm_num) xp.le]
    have small : (2:ℝ)^β*x^β+1 ≤ 3*x^β := by linarith only [mul_le_mul_of_nonneg_right two (Real.rpow_nonneg xp.le β),u]
    exact (mul_le_mul_of_nonneg_right small lp.le).trans (by rw [mul_assoc]; gcongr)
  have lin : |windowMean r x H| ≤ (A+3)/Real.log x := by
    unfold windowMean; rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    apply ts.trans
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    rw [←le_sub_iff_add_le', ←sub_div]
    apply (le_div_iff₀ lp).mpr; linarith
  exact (abs_sub _ _).trans ((add_le_add lin ref).trans_eq (by ring))

theorem long_of_single_length (s : SingleLength12) : LongWindow12 :=
  longWindow12_of_partI ProductTwelve.prefix21 (comparison_of_single_length s)

/-- Absolute cancellation just at the lower edge of the requested range. -/
def LowerEdge12 : Prop := ∃ A : ℝ, 0<A ∧ ∃ Y : ℝ, ∀ x ≥ Y, ∀ H : ℝ,
    x^θ ≤ H → H ≤ 4*x^θ → ∀ r ∈ residues, |windowSum 12 r x H| ≤ A*H/Real.log x

private theorem reference_control : ∃ B : ℝ, 0<B ∧ ∃ Y : ℝ, ∀ x ≥ Y,
    ∀ r ∈ residues, |windowMean r x (referenceLength x)| ≤ B/Real.log x := by
  obtain ⟨B,hB,Y,sw⟩ := ProductTwelve.prefix21
  refine ⟨3*B,by positivity,max Y (Real.exp 1),?_⟩
  intro x hx r hr
  have xe := (le_max_right Y _).trans hx
  have xp := (Real.exp_pos 1).trans_le xe
  have l := (Real.le_log_iff_exp_le xp).mpr xe
  have yx := (le_max_left Y _).trans hx
  have k : 0≤referenceLength x := div_nonneg xp.le (pow_nonneg (by linarith) _)
  exact reference_from_prefix B x hB xp l r (sw x yx r hr) (sw _ (by linarith) r hr)

private theorem edge_fits : ∃ Y : ℝ, ∀ x ≥ Y, 4*x^θ ≤ referenceLength x := by
  have o := (isLittleO_log_rpow_rpow_atTop (20:ℝ) (by norm_num [θ] : 0<1-θ)).bound
    (by norm_num : (0:ℝ)<1/4)
  obtain ⟨Y,hy⟩ := eventually_atTop.1 o
  refine ⟨max Y (Real.exp 1),?_⟩
  intro x hx
  have xe := (le_max_right Y _).trans hx
  have xp := (Real.exp_pos 1).trans_le xe
  have lp : 0<Real.log x := Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le xe)
  have h := hy x ((le_max_left Y _).trans hx)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg xp.le _),
    abs_of_nonneg (Real.rpow_nonneg lp.le _)] at h
  have bound : (Real.log x)^20 ≤ 1/4 * x^(1-θ) := by simpa using h
  unfold referenceLength; rw [le_div_iff₀ (pow_pos lp _)]
  calc _ ≤ 4*x^θ*(1/4*x^(1-θ)) := mul_le_mul_of_nonneg_left bound (by positivity)
       _ = x^θ*x^(1-θ) := by ring
       _ = x := by rw [←Real.rpow_add xp]; ring_nf; simp

/-- Halve larger intervals exactly. Both children stay above the lower edge
even after shifting the starting point of the right child. -/
theorem comparison_iff_lower_edge : PartIComparison12 ↔ LowerEdge12 := by
  obtain ⟨B,hB,Z,ref⟩ := reference_control
  constructor
  · rintro ⟨C,hC,Y,comp⟩
    obtain ⟨W,fit⟩ := edge_fits
    refine ⟨C+B,by positivity,max (max Y Z) (max W 2),?_⟩
    intro x hx H hlo hhi r hr
    have yz := (le_max_left ..).trans hx
    have w2 := (le_max_right ..).trans hx
    have xp : 0<x := by linarith [le_max_right W (2:ℝ)]
    have hp := (Real.rpow_pos_of_pos xp θ).trans_le hlo
    have a := comp x ((le_max_left Y Z).trans yz) H hlo (hhi.trans (fit x ((le_max_left W _).trans w2))) r hr
    have b := ref x ((le_max_right Y Z).trans yz) r hr
    have tri := abs_add_le (windowMean r x H-windowMean r x (referenceLength x)) (windowMean r x (referenceLength x))
    rw [sub_add_cancel] at tri
    have m := tri.trans (add_le_add a b)
    rw [windowMean,abs_div,abs_of_pos hp,div_le_iff₀ hp] at m
    exact m.trans_eq (by ring)
  · rintro ⟨A,hA,Y,edge⟩
    refine ⟨A+B,by positivity,max (max Y Z) (Real.exp 1),?_⟩
    intro x hx H hlo hhi r hr
    have yz := (le_max_left ..).trans hx
    have xe := (le_max_right ..).trans hx
    have x1 := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le xe
    have xp := zero_lt_one.trans x1
    have l := (Real.le_log_iff_exp_le xp).mpr xe
    have lp := Real.log_pos x1
    have hp := (Real.rpow_pos_of_pos xp θ).trans_le hlo
    have main : ∀ n : ℕ, ∀ y ≥ x, ∀ h : ℝ, ⌊h⌋₊=n → y^θ≤h → h≤y →
        |windowSum 12 r y h| ≤ (A/Real.log x)*h := by
      intro n; induction n using Nat.strong_induction_on with
      | h n ih =>
        intro y hy h fl low up
        have yp := xp.trans_le hy
        have y1 := x1.le.trans hy
        have yl := Real.one_le_rpow y1 (by norm_num [θ] : 0≤θ)
        have hpos := (Real.rpow_pos_of_pos yp θ).trans_le low
        by_cases small : h≤4*y^θ
        · apply (edge y (((le_max_left Y Z).trans yz).trans hy) h low small r hr).trans
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_left (by positivity) lp (Real.log_le_log xp hy)
        · have big := lt_of_not_ge small
          let d := h/2
          have hd : 0≤d := by dsimp [d]; positivity
          have drop : ⌊d⌋₊ < n := by
            rw [←fl,Nat.floor_lt hd]; dsimp [d]; linarith [Nat.lt_floor_add_one h]
          have halve {w v : ℝ} (h : 4*w < v) : 2*w ≤ v/2 := by linarith
          have halfLarge : 2*y^θ ≤ d := halve big
          have twice {w : ℝ} (hw : 0≤w) : w≤2*w := by linarith
          have dlow : y^θ ≤ d := (twice (Real.rpow_nonneg yp.le θ)).trans halfLarge
          have d2low : (y+d)^θ ≤ d := by
            calc _ ≤ (2*y)^θ := Real.rpow_le_rpow (by positivity) (by dsimp [d]; linarith) (by norm_num [θ])
                 _ ≤ 2*y^θ := by
                   rw [Real.mul_rpow (by norm_num) yp.le]
                   gcongr; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num [θ] : θ≤1)
                 _ ≤ d := halfLarge
          have left := ih _ drop y hy d rfl dlow (by dsimp [d]; linarith)
          have right := ih _ drop (y+d) (by linarith) d rfl d2low (by linarith)
          have split : windowSum 12 r y h = windowSum 12 r y d + windowSum 12 r (y+d) d := by
            rw [window_prefix_difference _ _ _ hpos.le,window_prefix_difference _ _ _ hd,window_prefix_difference _ _ _ hd]
            rw [show y+d+d=y+h by dsimp [d]; ring]; ring
          rw [split]; exact (abs_add_le ..).trans ((add_le_add left right).trans_eq (by dsimp [d]; ring))
    have hsum := main _ x le_rfl H rfl hlo (hhi.trans (div_le_self xp.le (one_le_pow₀ l)))
    have m : |windowMean r x H| ≤ A/Real.log x := by
      unfold windowMean; rwa [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (abs_sub _ _).trans ((add_le_add m (ref x ((le_max_right Y Z).trans yz) r hr)).trans_eq (by ring))

end
end AtlasLog.ComparisonWindows
