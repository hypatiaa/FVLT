import RingTotals
import RosIntegral
noncomputable section
open RosetteSmallPrime.ClockFourth Finset
namespace RosZero
set_option maxHeartbeats 1600000

def halfway (X : ℕ) := power X (period X / 2)

def allMean (X : ℕ) := (∑ m ∈ range (period X), power X m) / (period X : ℝ)

def RingGrowth (F : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ X : ℕ, 9 ≤ X → F X ≤ C * (X : ℝ) ^ (3 + ε)

theorem coefficient_norm (X d : ℕ) :
    mertensCoefficient X d ^ 2 = ‖center (X/d)‖ ^ 2 := by
  have hc : center (X/d) = (mertensCoefficient X d : ℂ) := by
    rw [center_eq]
    simp [mertensCoefficient]
  rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem binary_mode {n : ℕ} (hn : 5 ≤ n) :
    2 ∈ (support (2*n)).erase 1 ∧
    0 < angle (2*n) 2 ∧ angle (2*n) 2 ≤ Real.pi / n ∧
    Real.sin ((↑(period (2*n) / 2 : ℕ) : ℝ) * angle (2*n) 2) ^ 2 = 1 := by
  let X := 2*n
  have hp : 2 ∈ primes X := mem_filter.mpr ⟨mem_range.mpr (by unfold X; omega),
    Nat.prime_two, by unfold X; omega⟩
  have hi : index X 2 = stride X 2 := by
    simp [index,Nat.prime_two.factorization,Finsupp.single_apply,hp]
  have ho : Odd (stride X 2) := by
    apply prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    intro p h
    exact ((mem_filter.mp (mem_erase.mp h).2).2.1.odd_of_ne_two (mem_erase.mp h).1).pow
  have he : period X = wheel X 2 * stride X 2 := (mul_prod_erase _ _ hp).symm
  have hw : n < wheel X 2 := by
    have h : 2*n < wheel X 2 * 2 := by
      simpa only [wheel,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
    omega
  have hw0 : 0 < wheel X 2 := by omega
  have hs : 0 < stride X 2 := by obtain ⟨k,hk⟩ := ho; omega
  have ha : angle X 2 = Real.pi / wheel X 2 := by
    rw [angle,hi,he,Nat.cast_mul]
    field_simp
  refine ⟨mem_erase.mpr ⟨by decide,mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,
    by rw [Nat.prime_two.primeFactors]; exact singleton_subset_iff.mpr hp⟩⟩,?_,?_,?_⟩
  · rw [ha]; positivity
  · rw [ha]; gcongr
  have hd : 2 ∣ period X := by
    rw [he]
    apply dvd_mul_of_dvd_left
    unfold wheel
    apply dvd_pow_self
    intro hz
    simp [wheel,hz] at hw
    omega
  have ht : (↑(period X / 2 : ℕ) : ℝ) * angle X 2 = (stride X 2 : ℝ)*Real.pi/2 := by
    have eq : (↑(period X / 2 : ℕ) : ℝ) * 2 = (wheel X 2 : ℝ) * stride X 2 := by
      exact_mod_cast (Nat.div_mul_cancel hd).trans he
    rw [ha]
    field_simp
    nlinarith [eq]
  rw [ht,Real.sin_sq_eq_half_sub,show (2:ℝ)*(↑(stride X 2)*Real.pi/2) =
    ↑(stride X 2)*Real.pi by ring,Real.cos_nat_mul_pi,ho.neg_one_pow]
  norm_num

theorem both_lower {n : ℕ} (hn : 5 ≤ n) :
    (n:ℝ)^2 * ‖center n‖^2 ≤ Real.pi^2 * halfway (2*n) ∧
    (n:ℝ)^2 * ‖center n‖^2 ≤ 2 * Real.pi^2 * allMean (2*n) := by
  obtain ⟨hd,ha,hb,hc⟩ := binary_mode hn
  have hn0 : 0 < (n:ℝ) := by positivity
  have ht : angle (2*n) 2 < Real.pi := hb.trans_lt
    (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n)))
  have hs := Real.sin_pos_of_pos_of_lt_pi ha ht
  have hk := (Real.sin_le ha.le).trans hb
  have hl := pow_le_pow_left₀ (mul_nonneg hn0.le hs.le)
    (by simpa [mul_comm] using (le_div_iff₀ hn0).mp hk :
      (n:ℝ) * Real.sin (angle (2*n) 2) ≤ Real.pi) 2
  have he : mertensCoefficient (2*n) 2 ^ 2 = ‖center n‖^2 := by
    rw [coefficient_norm, Nat.mul_div_cancel_left n (by decide : 0 < 2)]
  constructor
  · rw [halfway,spectral_sine _ _ (by omega)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun d => mertensCoefficient (2*n) d ^ 2 *
        (Real.sin (↑(period (2*n) / 2 : ℕ)*angle (2*n) d)^2 / Real.sin (angle (2*n) d)^2))
      (fun i _ => by positivity) hd) (sq_nonneg _))
    rw [hc,he]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖center n‖)]
  · rw [allMean,all_lengths _ (by omega)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun d => mertensCoefficient (2*n) d ^ 2 / (2*Real.sin (angle (2*n) d)^2))
      (fun i _ => by positivity) hd) (by positivity))
    rw [he]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖center n‖)]

theorem growth_of_center (h : CenterGrowth) (F : ℕ → ℝ)
    (hf : ∀ X : ℕ, 9 ≤ X → F X ≤ (X:ℝ)^2/4 * ShuffleRing.energy (cloud X)) :
    RingGrowth F := by
  intro ε he
  obtain ⟨C,hC,hb⟩ := h (ε/2) (by positivity)
  let a := 1 + ε
  have ha : 1 < a := by unfold a; linarith
  have ht : Summable (fun d : ℕ => 1 / (d:ℝ)^a) :=
    Real.summable_one_div_nat_rpow.mpr ha
  let T := ∑' d : ℕ, 1 / (d:ℝ)^a
  have ht0 : 0 ≤ T := tsum_nonneg (fun d => by positivity)
  refine ⟨C^2*T/4,by positivity,?_⟩
  intro X hx
  have hx0 : 0 < (X:ℝ) := by positivity
  have H : ShuffleRing.energy (cloud X) ≤ C^2 * (X:ℝ)^a * T := by
    rw [moving_energy X hx]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (ht.sum_le_tsum ((support X).erase 1) (fun i _ => by positivity)) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨hd1,hdX⟩ := mem_Icc.mp (mem_filter.mp (mem_erase.mp hd).2).1
    have hd0 : 1 ≤ X/d := Nat.div_pos hdX hd1
    rw [coefficient_norm]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hb _ hd0) 2).trans ?_
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity), show
      (1/2 + ε/2) * (↑(2:ℕ) : ℝ) = a by unfold a; push_cast; ring]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (Nat.cast_div_le (m:=X) (n:=d) (α:=ℝ)) (by linarith : 0 ≤ a)) (sq_nonneg C)).trans ?_
    rw [Real.div_rpow (by positivity) (by positivity)]
    exact le_of_eq (by ring)
  refine (hf X hx).trans ((mul_le_mul_of_nonneg_left H (by positivity)).trans ?_)
  rw [show 3 + ε = (↑(2:ℕ) : ℝ) + a by unfold a; push_cast; ring,
    Real.rpow_add hx0 (↑(2:ℕ):ℝ) a, Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem center_of_growth {F : ℕ → ℝ} (h : RingGrowth F) {K : ℝ} (hk : 0 ≤ K)
    (hl : ∀ n : ℕ, 5 ≤ n → (n:ℝ)^2 * ‖center n‖^2 ≤ K * F (2*n)) :
    CenterGrowth := by
  intro δ hd
  obtain ⟨C,hC,hb⟩ := h (2*δ) (by positivity)
  let D := K*C*(2:ℝ)^(3+2*δ)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨max 5 (Real.sqrt D),by positivity,?_⟩
  intro n hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  by_cases h5 : 5 ≤ n
  · have hh := (hl n h5).trans (mul_le_mul_of_nonneg_left (hb (2*n) (by omega)) hk)
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hn0.le] at hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 5 (Real.sqrt D)) (by positivity))
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (pow_pos hn0 2)
    rw [mul_pow,Real.sq_sqrt hD,← Real.rpow_mul_natCast hn0.le]
    have hr : (n:ℝ)^(3+2*δ) = (n:ℝ)^2 * (n:ℝ)^((1/2+δ)*(↑(2:ℕ):ℝ)) := by
      rw [show 3+2*δ = (↑(2:ℕ):ℝ) + (1/2+δ)*(↑(2:ℕ):ℝ) by push_cast; ring,
        Real.rpow_add hn0, Real.rpow_natCast]
    rw [hr] at hh
    unfold D
    convert hh using 1; ring
  · refine (trivial_bound n).trans ?_
    have hn5 : (n:ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
    exact hn5.trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn1 (by positivity))))

theorem halfway_iff : RingGrowth halfway ↔ CenterGrowth := by
  constructor
  · exact fun h => center_of_growth h (sq_nonneg Real.pi) (fun _ hn => (both_lower hn).1)
  · exact fun h => growth_of_center h halfway (fun X hx => cap X _ hx)

theorem allMean_iff : RingGrowth allMean ↔ CenterGrowth := by
  constructor
  · exact fun h => center_of_growth h (K:=2*Real.pi^2) (by positivity)
      (fun _ hn => (both_lower hn).2)
  · intro h
    apply growth_of_center h
    intro X hx
    have hp : 0 < (period X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    rw [allMean, div_le_iff₀ hp]
    refine (sum_le_sum (s:=range (period X)) (fun m _ => cap X m hx)).trans ?_
    simp only [sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (mul_comm _ _)

theorem two_readings : RingGrowth halfway ↔ RingGrowth allMean :=
  halfway_iff.trans allMean_iff.symm

end RosZero

#print axioms RosZero.halfway_iff
#print axioms RosZero.allMean_iff
#print axioms RosZero.two_readings

