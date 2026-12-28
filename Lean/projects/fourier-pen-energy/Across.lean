import Centers
import Mathlib
open FourierHelix Finset ArithmeticFunction
namespace Centers

-- Each odd tick is used once. The chosen tooth and shell may vary with it.
theorem across {S : Finset ℕ} (a : ℤ) (b q : ℕ → ℤ) (w : ℕ → ℂ)
    (hs : ∀ s ∈ S, Odd s)
    (hq : ∀ s ∈ S, q s ≠ 0) (hc : ∀ s ∈ S, crossing (b s) (q s) s) :
    (∑ s ∈ S, w s * comb a (b s) (q s) s) = (∑ s ∈ S, w s) * phase a := by
  rw [sum_mul]
  refine sum_congr rfl fun s ht => ?_
  have h := (outer_iff (hq s ht)).mpr (hc s ht)
  have he : comb a (b s) (q s) s = center a s := by
    unfold comb center
    rw [sub_eq_add_neg, phase_add, phase_add]
    linear_combination phase ((a:ℝ)*(s:ℤ)) * h
  rw [he, center]
  obtain ⟨k,hk⟩ := hs s ht
  have hr : (a:ℝ)*((s:ℤ):ℝ) = (a:ℝ)+2*((a*k:ℤ):ℝ) := by rw [hk]; push_cast; ring
  rw [hr, phase_add, (phase_eq_one_iff _).mpr ⟨a*(k:ℤ),rfl⟩, mul_one]

-- The Q=26 crossings on odd, squarefree ticks coprime to six have s=13*m.
theorem q26 (T : Finset ℕ) (ht : ∀ m ∈ T, m.Coprime 78) :
    (∑ m ∈ T, (moebius (13*m) : ℂ) * comb 5 11 26 (13*m)) =
    ∑ m ∈ T, (moebius m : ℂ) := by
  refine sum_congr rfl fun m h => ?_
  have h13 : Nat.Coprime 13 m := ((ht m h).of_dvd_right (show 13 ∣ 78 by decide)).symm
  have ho := Nat.coprime_two_right.mp ((ht m h).of_dvd_right (show 2 ∣ 78 by decide))
  have hx : crossing 11 26 (13*m) := by
    obtain ⟨j,hj⟩ := ho
    refine ⟨11*(j:ℤ)+5, ?_⟩
    rw [hj]; push_cast; ring
  have hco : IsCoprime (11:ℤ) 26 := ⟨-7,3,by norm_num⟩
  have h65 : phase 65 = -1 := by
    rw [show (65:ℝ) = 64+1 by norm_num, phase_add, (phase_eq_one_iff _).mpr ⟨32,by norm_num⟩]
    simp [phase]
  rw [coherent (by norm_num) hco hx, isMultiplicative_moebius.map_mul_of_coprime h13,
    moebius_apply_prime (by decide : Nat.Prime 13), center]
  norm_num [h65]
end Centers
#print axioms Centers.across
#print axioms Centers.q26
