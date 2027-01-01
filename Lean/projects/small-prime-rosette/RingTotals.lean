import RingBound
import HalfRing
noncomputable section
open RosetteSmallPrime.ClockFourth Finset Complex
open scoped ComplexConjugate
namespace RosZero

theorem actual_shuffle (s : Finset Half.T) (hs : s.card = 36) :
    shuffle 12 s = 7776/71 := by
  have h := ShuffleRing.mean_square _ (cloud_zero 12)
    (by rw [ZMod.card];decide +kernel) s
  rw [ZMod.card,hs,moving_energy _ (by decide)] at h
  exact h.trans Half.shuffle_value

theorem root_average {Q : ℕ} (z : ℂ) (hz : z^Q = 1)
    (hne : z ≠ 1) (hu : ‖z‖ = 1) :
    ∑ j ∈ range Q, ‖z^j - 1‖^2 = 2 * (Q:ℝ) := by
  have he (j : ℕ) : ‖z^j-1‖^2 = 2-2*(z^j).re := by
    have h : normSq (z^j) = 1 := by rw [normSq_eq_norm_sq,norm_pow,hu,one_pow,one_pow]
    rw [normSq_apply] at h
    rw [← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,one_re,one_im]
    linarith
  have hg : ∑ j ∈ range Q, z^j = 0 := by rw [geom_sum_eq hne,hz,sub_self,zero_div]
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← Complex.re_sum,hg]
  simp
  ring

theorem all_lengths (X : ℕ) (hX : 9 ≤ X) :
    (∑ m ∈ range (period X), power X m) / (period X:ℝ) =
    ∑ d ∈ (support X).erase 1, (mertensCoefficient X d)^2 /
      (2*Real.sin (angle X d)^2) := by
  simp_rw [fun m => spectrum X m hX]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hne,hm⟩ := mem_erase.mp hd
  obtain ⟨hl,hu⟩ := frequency_gap hX hm hne
  have hx : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hp := (by positivity : (0:ℝ) < 2/X).trans_le (sine_gap hx hl hu)
  let z := ZMod.stdAddChar (frequency X d)
  have hphase : z = cexp (↑(2*angle X d)*I) := gear_phase _
  have hun : ‖z‖ = 1 := by rw [hphase, norm_exp_ofReal_mul_I]
  have hdif : ‖z-1‖^2 = 4*Real.sin (angle X d)^2 := by rw [hphase,chord]
  have hne' : z ≠ 1 := by
    intro he
    rw [he,sub_self,norm_zero] at hdif
    unfold angle at hdif
    nlinarith
  have hz : z^period X = 1 := by
    unfold z
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    simp
  have hq : (period X:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  change (∑ m ∈ range (period X), (mertensCoefficient X d)^2 * ‖∑ j ∈ range m, z^j‖^2) / _ = _
  simp_rw [geom_sum_eq hne',norm_div,div_pow,hdif]
  rw [← mul_sum, ← sum_div,root_average z hz hne' hun]
  change 0 < Real.sin (angle X d) at hp
  field_simp
  ring


theorem shuffle_lengths {Q : ℕ} (hq : 1 < Q) (E : ℝ) :
    (∑ j ∈ range Q, (j:ℝ)*(Q-j:ℝ)/((Q:ℝ)-1)*E) / Q = (Q+1:ℝ)*E/6 := by
  have h (m : ℕ) :
      (∑ j ∈ range m, (j:ℝ)*(Q-j:ℝ)) =
      (m:ℝ)*(m-1)*(3*Q-2*m+1)/6 := by
    induction m with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih];push_cast;ring
  have h1 : (Q:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.ne')
  have hp : (Q:ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  rw [← sum_mul,← sum_div,h]
  field_simp
  ring

theorem white_scale (r : ℕ → ℂ) (c : ℂ) {m : ℕ} (hm : 0 < m) :
    ‖white r m - c‖^2 = ‖∑ j ∈ range m, (r (j+1)-c)‖^2 / (m:ℝ)^2 := by
  have he : white r m - c = (∑ j ∈ range m, (r (j+1)-c)) / (m:ℂ) := by
    rw [white,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne')]
  rw [he,norm_div,div_pow,Complex.norm_natCast]
end RosZero
