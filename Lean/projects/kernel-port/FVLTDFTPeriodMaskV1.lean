import FVLTDFTPeriodAverageV1
import Mathlib.Algebra.Field.GeomSum

/-! H1 period averages are precisely the Fourier masks supported on orders dividing m. -/
namespace Ruliology.CellularAutomata.FVLTDFTPeriodMaskV1
open FVLTDFTPeriodAverageV1 FVLTPeriodProjectorsV1 FVLTConductorProjectorsV1 AddChar
noncomputable section
variable {N : ℕ} [NeZero N]

theorem character_nat_mul (z : ZMod N) (r : ℕ) :
    ZMod.stdAddChar ((r : ZMod N)*z) = ZMod.stdAddChar z ^ r := by
  induction r with
  | zero => simp [map_zero_eq_one]
  | succ r ih =>
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,map_add_eq_mul,ih,pow_succ]

theorem character_eq_one_iff (z : ZMod N) :
    ZMod.stdAddChar z = 1 ↔ z = 0 := by
  rw [← (ZMod.stdAddChar (N := N)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.eq_iff

theorem character_step_eq_one_iff (m : ℕ) (k : ZMod N) :
    ZMod.stdAddChar ((m : ZMod N)*k) = 1 ↔ addOrderOf k ∣ m := by
  rw [character_eq_one_iff,← nsmul_eq_mul,← addOrderOf_dvd_iff_nsmul_eq_zero]

theorem character_step_pow (m : ℕ) (hm : m ∣ N) (k : ZMod N) :
    ZMod.stdAddChar ((m : ZMod N)*k) ^ (N/m) = 1 := by
  rw [← character_nat_mul,← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel hm]
  simp [map_zero_eq_one]

theorem character_average (m : ℕ) (hm : m ∣ N) (k : ZMod N) :
    (((N/m:ℕ):ℂ)⁻¹) *
      (∑ j ∈ Finset.range (N/m), ZMod.stdAddChar (((j*m:ℕ):ZMod N)*k)) =
      if addOrderOf k ∣ m then 1 else 0 := by
  have hL : 0 < N/m := div_pos_of_dvd_of_pos (NeZero.pos N) hm
  have hLC : ((N/m:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hL
  have hsum : (∑ j ∈ Finset.range (N/m), ZMod.stdAddChar (((j*m:ℕ):ZMod N)*k)) =
      ∑ j ∈ Finset.range (N/m), ZMod.stdAddChar ((m:ZMod N)*k)^j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.cast_mul,mul_assoc,character_nat_mul]
  rw [hsum]
  split_ifs with h
  · rw [(character_step_eq_one_iff m k).mpr h]
    simp [hLC]
  · rw [geom_sum_eq (mt (character_step_eq_one_iff m k).mp h),character_step_pow m hm k]
    simp

theorem dft_average_mask (m : ℕ) (hm : m ∣ N) (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (average m f) k =
      if addOrderOf k ∣ m then ZMod.dft f k else 0 := by
  rw [dft_average,character_average m hm k]
  split_ifs <;> simp

def h1Projector (q : ℕ) (f : ZMod N → ℂ) (t : ZMod N) : ℂ :=
  P N q (natLift f) t.val

theorem sum_h1Projector (m : ℕ) (hm : m ∣ N) (f : ZMod N → ℂ) :
    (∑ q ∈ m.divisors, h1Projector q f) = average m f := by
  funext t
  simp only [Finset.sum_apply,h1Projector]
  rw [Q_eq_sum_P_of_dvd (NeZero.pos N) hm,H1_average_eq]

theorem sum_order_masks (m : ℕ) (hm : m ∣ N) (k : ZMod N) (c : ℂ) :
    (∑ q ∈ m.divisors, if addOrderOf k = q then c else 0) =
      if addOrderOf k ∣ m then c else 0 := by
  classical
  have hm0 : m ≠ 0 := Nat.ne_of_gt (pos_of_dvd_of_pos (NeZero.pos N) hm)
  simp [Nat.mem_divisors,hm0]

theorem dft_h1Projector_mask (q : ℕ) (hq : q ∣ N) (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (h1Projector q f) k =
      if addOrderOf k = q then ZMod.dft f k else 0 := by
  classical
  apply moebius_unique_of_sum_divisors_eq_on_dvd (NeZero.pos N)
    (F1 := fun q => ZMod.dft (h1Projector q f) k)
    (F2 := fun q => if addOrderOf k = q then ZMod.dft f k else 0) ?_ hq
  intro m hm
  rw [sum_order_masks m hm,← Finset.sum_apply,← map_sum,sum_h1Projector m hm,
    dft_average_mask m hm]

end
end Ruliology.CellularAutomata.FVLTDFTPeriodMaskV1
