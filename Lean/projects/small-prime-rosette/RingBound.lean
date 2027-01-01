import RingWave
import WheelGap
import ShuffleRing
noncomputable section
open RosetteSmallPrime.ClockFourth Finset Complex
namespace RosZero

def cloud (X : ℕ) (r : ZMod (period X)) :=
  clock (support X) (frequency X) (mertensCoefficient X) r - center X

theorem cloud_zero (X : ℕ) : ∑ r, cloud X r = 0 := by
  simp only [cloud,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,center]
  rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne (period X)), sub_self]

def power (X m : ℕ) := ShuffleRing.energy (window m (cloud X))

theorem spectrum (X m : ℕ) (hX : 9 ≤ X) :
    power X m = ∑ d ∈ (support X).erase 1, (mertensCoefficient X d)^2 *
      ‖∑ j ∈ range m, ZMod.stdAddChar (frequency X d)^j‖^2 := by
  have h1 : 1 ∈ support X := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩
  have hinj : Set.InjOn (frequency X) (↑((support X).erase 1) : Set ℕ) := by
    apply (injective_on_products (X:=X) (by omega)).mono
    intro d hd
    exact mem_image.mpr ⟨(d,1),mem_product.mpr ⟨mem_of_mem_erase hd,h1⟩, by simp⟩
  have he : cloud X = wave ((support X).erase 1) (frequency X)
      (fun d => (mertensCoefficient X d : ℂ)) := by
    funext r
    unfold cloud wave
    rw [sum_erase_eq_sub h1]
    have hz : frequency X 1 = 0 := by simp [frequency,index]
    simp [hz,center_eq,mertensCoefficient,clock]
  unfold power ShuffleRing.energy
  rw [he,window_wave,complex_parseval _ _ _ hinj,ZMod.card,mul_div_cancel_left₀ _
    (by exact_mod_cast NeZero.ne (period X))]
  simp [mul_pow]

def angle (X d : ℕ) : ℝ := Real.pi*((index X d:ℝ)/period X)

theorem spectral_sine (X m : ℕ) (hX : 9 ≤ X) :
    power X m = ∑ d ∈ (support X).erase 1, (mertensCoefficient X d)^2 *
      (Real.sin (m*angle X d)^2 / Real.sin (angle X d)^2) := by
  rw [spectrum X m hX]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hne,hm⟩ := mem_erase.mp hd
  obtain ⟨hl,hu⟩ := frequency_gap hX hm hne
  have hx : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hp := (by positivity : (0:ℝ) < 2/X).trans_le (sine_gap hx hl hu)
  simp only [frequency, gear_phase, angle, geometric_power m _ hp]

theorem moving_energy (X : ℕ) (hX : 9 ≤ X) :
    ShuffleRing.energy (cloud X) = ∑ d ∈ (support X).erase 1, (mertensCoefficient X d)^2 := by
  have h : window 1 (cloud X) = cloud X := by ext; simp [window]
  simpa [power,h] using spectrum X 1 hX

theorem cap (X m : ℕ) (hX : 9 ≤ X) :
    power X m ≤ (X:ℝ)^2/4 * ShuffleRing.energy (cloud X) := by
  rw [spectral_sine X m hX, moving_energy X hX, mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨hne,hm⟩ := mem_erase.mp hd
  obtain ⟨hl,hu⟩ := frequency_gap hX hm hne
  rw [mul_comm ((X:ℝ)^2/4)]
  exact mul_le_mul_of_nonneg_left (gain_cap (by exact_mod_cast (by omega : 0 < X)) hl hu m)
    (sq_nonneg _)


def shuffle (X : ℕ) (s : Finset (ZMod (period X))) :=
  (∑ σ : Equiv.Perm (ZMod (period X)), ‖∑ i ∈ s, cloud X (σ i)‖ ^ 2) /
    Fintype.card (Equiv.Perm (ZMod (period X)))

theorem ratio (X : ℕ) (hX : 9 ≤ X) (s : Finset (ZMod (period X)))
    (hs : 2*s.card = period X) (he : 0 < ShuffleRing.energy (cloud X)) :
    power X s.card / shuffle X s ≤ (X:ℝ)^2 * (period X - 1:ℝ) / (period X:ℝ)^2 ∧
    power X s.card / shuffle X s < (X:ℝ)^2 / period X := by
  have hp : 1 < period X := by have := NeZero.pos (period X); omega
  have hpr : (1:ℝ) < period X := by exact_mod_cast hp
  have hc : (s.card:ℝ) = (period X:ℝ)/2 := by
    have h : (2:ℝ)*s.card = period X := by exact_mod_cast hs
    linarith
  have sh := ShuffleRing.mean_square _ (cloud_zero X) (by rw [ZMod.card];exact hp) s
  rw [ZMod.card] at sh
  unfold shuffle
  rw [sh,hc]
  generalize (period X:ℝ) = q at *
  have hq : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  have hx : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h := cap X s.card hX
  have hlt : (X:ℝ)^2 * (q - 1) / q^2 < (X:ℝ)^2 / q := by
    field_simp
    nlinarith
  refine ⟨?_,lt_of_le_of_lt ?_ hlt⟩ <;>
    rw [show q-q/2 = q/2 by ring,div_le_iff₀ (by positivity)] <;>
    convert h using 1 <;> field_simp <;> ring

theorem ratio_family (X : ℕ) (hX : 9 ≤ X) (s : Finset (ZMod (period X)))
    (hs : 2*s.card = period X) (he : 0 < ShuffleRing.energy (cloud X))
    {P : Finset ℕ} (hP : P ⊆ primes X) (hn : P.Nonempty) :
    power X s.card / shuffle X s < (X:ℝ)^2 * (∏ p ∈ P, (p:ℝ)) / (X:ℝ)^P.card := by
  apply lt_trans (ratio X hX s hs he).2
  have hp : 0 < (period X:ℝ) := by exact_mod_cast NeZero.pos _
  have hx : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  rw [div_lt_div_iff₀ hp (by positivity),mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [mul_comm]
  have hd := Nat.cast_lt (α:=ℝ) |>.mpr (period_growth hP hn)
  push_cast at hd
  exact hd

theorem ratio_thirty (X : ℕ) (hX : 25 ≤ X) (s : Finset (ZMod (period X)))
    (hs : 2*s.card = period X) (he : 0 < ShuffleRing.energy (cloud X)) :
    power X s.card / shuffle X s < 30 / (X:ℝ) := by
  apply lt_trans (ratio X (by omega) s hs he).2
  have hp : 0 < (period X:ℝ) := by exact_mod_cast NeZero.pos _
  have hx : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  rw [div_lt_div_iff₀ hp hx,← pow_succ,mul_comm]
  exact_mod_cast period_235 hX
end RosZero
