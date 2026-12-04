import DualCRT
import DualCounts
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace FVLT.DualCRT

open FVLT.DualFock

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- After the two factor signals are lifted by CRT, the top-conductor projection
of their product is the product of their top-conductor projections. -/
theorem topProjection_product (h : m.Coprime n) (f : ZMod m → ℂ)
    (g : ZMod n → ℂ) :
    topProjection (productSignal h f g) =
      productSignal h (topProjection f) (topProjection g) := by
  apply ZMod.dft.injective
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := (dualEquiv h).surjective k
  rw [dualEquiv_apply]
  have amplitude_eq :
      amplitude (topProjection (productSignal h f g)) (dualBin i j) =
        amplitude (productSignal h (topProjection f) (topProjection g))
          (dualBin i j) := by
    rw [amplitude_product h (topProjection f) (topProjection g)]
    simp only [topProjection, projection_amplitude, primitive, Finset.mem_filter,
      Finset.mem_univ, true_and, primitive_dualBin h, amplitude_product h]
    by_cases hi : i.val.Coprime m
    · by_cases hj : j.val.Coprime n
      · rw [ite_eq_left ⟨hi, hj⟩, ite_eq_left hj, ite_eq_left hi]
      · simp only [ite_eq_right (fun hab : i.val.Coprime m ∧ j.val.Coprime n => hj hab.2),
          ite_eq_left hi, ite_eq_right hj, mul_zero]
    · by_cases hj : j.val.Coprime n
      · simp only [ite_eq_right (fun hab : i.val.Coprime m ∧ j.val.Coprime n => hi hab.1),
          ite_eq_right hi, ite_eq_left hj, zero_mul]
      · simp only [ite_eq_right (fun hab : i.val.Coprime m ∧ j.val.Coprime n => hi hab.1),
          ite_eq_right hi, ite_eq_right hj, mul_zero]
  have modulus_ne : ((m * n : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne m) (NeZero.ne n))
  simpa only [amplitude, div_mul_cancel₀ _ modulus_ne] using
    congrArg (fun a : ℂ => a * ((m * n : ℕ) : ℂ)) amplitude_eq

#print axioms FVLT.DualCRT.topProjection_product

end FVLT.DualCRT

namespace FVLT.DualFock

/-- The first particle sectors have different dimensions at periods 720 and 1001.
The sum of the unit-index types describes the two degree-one summands of the
total particle-number grading on the tensor product of the factor spaces. -/
theorem no_dual_degree_one_linearEquiv :
    ¬ Nonempty (((ZMod 720720)ˣ → ℂ) ≃ₗ[ℂ] (((ZMod 720)ˣ ⊕ (ZMod 1001)ˣ) → ℂ)) := by
  rintro ⟨e⟩
  have h := e.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    FVLT.DualCounts.dual_bin_count, Fintype.card_sum,
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    FVLT.DualCounts.totient720, FVLT.DualCounts.totient1001] at h
  exact (by decide : (138240 : ℕ) ≠ 192 + 720) h

#print axioms FVLT.DualFock.no_dual_degree_one_linearEquiv

end FVLT.DualFock
