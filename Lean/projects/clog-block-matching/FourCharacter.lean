import FourRestriction
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace AtlasLog.ConductorFour
open Finset ArithmeticFunction Ratioque.CrystalBridge
open scoped ArithmeticFunction.Moebius
noncomputable section

theorem chi4_ne_principal : chi4 ≠ 1 := by
  intro eqv
  have h := congrArg (fun χ : DirichletCharacter ℂ 4 => χ 3) eqv
  have unit : IsUnit (3:ZMod 4) := by decide
  simp only [MulChar.one_apply unit] at h
  change (weight4 3:ℂ) = 1 at h
  rw [show weight4 3 = -1 by decide] at h
  norm_num at h

theorem four_nonzero_on_one {s : ℂ} (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunction chi4 s ≠ 0 :=
  chi4.LFunction_ne_zero_of_one_le_re (Or.inl chi4_ne_principal) hs


theorem four_primitive : chi4.IsPrimitive := by
  change chi4.conductor = 4
  by_contra h
  have cd := chi4.conductor_dvd_level
  have le := Nat.le_of_dvd (by decide : 0 < 4) cd
  have d2 : chi4.conductor ∣ 2 := by
    generalize chi4.conductor = d at *
    interval_cases d <;> norm_num at *
  have h2 : 2 ∈ chi4.conductorSet :=
    (DirichletCharacter.mem_conductorSet_iff_conductor_dvd chi4 (by decide : 2 ∣ 4)).mpr d2
  obtain ⟨hd, ψ, he⟩ := h2
  have hc : IsCoprime (3 : ℤ) 4 := by exact_mod_cast (show Nat.Coprime 3 4 by decide).isCoprime
  have eqv := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hc
  rw [← he] at eqv
  change (weight4 3 : ℂ) = ψ (3 : ZMod 2) at eqv
  rw [show (3:ZMod 2)=1 by decide, map_one, show weight4 3 = -1 by decide] at eqv
  norm_num at eqv

end
end AtlasLog.ConductorFour
