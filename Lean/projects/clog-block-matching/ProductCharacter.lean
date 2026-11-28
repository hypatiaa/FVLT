import FourRestriction
import OddModThree
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace AtlasLog.ProductTwelve
open Finset ArithmeticFunction Ratioque.CrystalBridge
open scoped ArithmeticFunction.Moebius
noncomputable section

abbrev chi12 := mode 3
abbrev weight12 := modeWeight 3

/-- The last Fourier row is the product of the primitive characters, including the zeros. -/
theorem product_value (n : ℕ) : chi12 n = chi3 n * ConductorFour.chi4 n := by
  have tab : ∀ k : Fin 12, weight12 (k.val : ZMod 12) =
      weight3 (k.val : ZMod 3) * ConductorFour.weight4 (k.val : ZMod 4) := by decide
  have h := tab ⟨n % 12, Nat.mod_lt n (by decide)⟩
  change weight12 ((n%12 : ℕ) : ZMod 12) = weight3 ((n%12 : ℕ) : ZMod 3) *
    ConductorFour.weight4 ((n%12 : ℕ) : ZMod 4) at h
  have red (m : ℕ) (hm : m ∣ 12) : ((n%12 : ℕ) : ZMod m) = (n : ZMod m) := by
    rw [ZMod.natCast_eq_natCast_iff]; exact Nat.mod_mod_of_dvd n hm
  rw [red 3 (by decide), red 4 (by decide), ZMod.natCast_mod] at h
  change (weight12 (n : ZMod 12) : ℂ) = (weight3 (n : ZMod 3) : ℂ) *
    (ConductorFour.weight4 (n : ZMod 4) : ℂ)
  exact_mod_cast h

theorem chi12_ne_principal : chi12 ≠ 1 := by
  intro eqv
  have h := congrArg (fun χ : Char12 => χ 5) eqv
  rw [MulChar.one_apply (by decide : IsUnit (5:ZMod 12))] at h
  change (weight12 5 : ℂ) = 1 at h
  rw [show weight12 5 = -1 by decide] at h
  norm_num at h

theorem product_nonzero_on_one {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunction chi12 s ≠ 0 :=
  chi12.LFunction_ne_zero_of_one_le_re (Or.inl chi12_ne_principal) hs

/-- The units 5 and 7 rule out descent to levels 4 and 6 respectively. Every proper divisor of 12 divides one of those levels. -/
theorem product_primitive : chi12.IsPrimitive := by
  change chi12.conductor = 12
  by_contra h
  have cd := chi12.conductor_dvd_level
  have le := Nat.le_of_dvd (by decide : 0 < 12) cd
  have small : chi12.conductor ∣ 4 ∨ chi12.conductor ∣ 6 := by
    generalize chi12.conductor = d at *
    interval_cases d <;> norm_num at *
  rcases small with h4 | h6
  · obtain ⟨hd, ψ, he⟩ :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd chi12 (by decide : 4 ∣ 12)).mpr h4
    have hc : IsCoprime (5 : ℤ) 12 := by exact_mod_cast (show Nat.Coprime 5 12 by decide).isCoprime
    have eqv := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hc
    rw [← he] at eqv
    change (weight12 5 : ℂ) = ψ (5 : ZMod 4) at eqv
    rw [show (5:ZMod 4)=1 by decide, map_one, show weight12 5 = -1 by decide] at eqv
    norm_num at eqv
  · obtain ⟨hd, ψ, he⟩ :=
      (DirichletCharacter.mem_conductorSet_iff_conductor_dvd chi12 (by decide : 6 ∣ 12)).mpr h6
    have hc : IsCoprime (7 : ℤ) 12 := by exact_mod_cast (show Nat.Coprime 7 12 by decide).isCoprime
    have eqv := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hc
    rw [← he] at eqv
    change (weight12 7 : ℂ) = ψ (7 : ZMod 6) at eqv
    rw [show (7:ZMod 6)=1 by decide, map_one, show weight12 7 = -1 by decide] at eqv
    norm_num at eqv

theorem product_even : chi12.Even := by
  change (weight12 (-1) : ℂ) = 1
  exact_mod_cast (show weight12 (-1) = 1 by decide)

theorem prefix_eq_mertens (y : ℝ) : twistPrefix chi12 y = twistedMertens chi12 y := by
  unfold twistPrefix twistedMertens
  rw [show Ioc 0 ⌊y⌋₊ = Icc 1 ⌊y⌋₊ by ext n; simp [Nat.succ_le_iff]]
  rfl

end
end AtlasLog.ProductTwelve
