import Mathlib

/-!
# The quadratic trace and local frequency Haar in Liu's equation (26)

In §13.3, p. 133, the norm difference and frequency lie in the base field.
The factor `1/2` cancels the trace of a base-field scalar, even at a place
above two. The quadratic algebra need not be a field, so the trace statements
also apply to the split algebra.

The Haar statement takes the inverse-different index and the mass of the
integer ring as local inputs. It identifies the frequency measure itself by
Haar uniqueness. Global product Haar and the Siegel formula lie outside this file.
-/

namespace RHAssembly.LiuPartII

/-- A base-field scalar `u * a / 2` has relative trace `u * a` in degree two. -/
theorem eq26_trace_half_frequency {F E : Type*} [Field F] [CharZero F] [CommRing E]
    [Algebra F E] (hdegree : Module.finrank F E = 2) (u a : F) :
    Algebra.trace F E (algebraMap F E (u * a / 2)) = u * a := by
  rw [Algebra.trace_algebraMap, hdegree, two_nsmul]
  ring

/-- For characters defined through the trace to a common base, the two phases
agree by trace transitivity. The identity holds for any function on that base. -/
theorem eq26_trace_phase {K F E S : Type*} [Field K] [Field F] [CharZero F] [CommRing E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [Module.Finite K F] [Module.Finite F E]
    (hdegree : Module.finrank F E = 2) (χ : K → S) (u a : F) :
    χ (Algebra.trace K E (algebraMap F E (u * a / 2))) =
      χ (Algebra.trace K F (u * a)) := by
  rw [← Algebra.trace_trace (R := K) (S := F) (T := E),
    eq26_trace_half_frequency hdegree]

/-- Liu's right inverse for the derivative of the norm at a nonzero norm
value. The trace-one scalar is explicit. Integral trace-one is a stronger
condition, needed for the corresponding integral charts. -/
theorem eq26_norm_derivative_rightInverse {F E V : Type*} [Field F] [CommRing E]
    [Algebra F E] [AddCommGroup V] [Module E V]
    (pair : V →ₗ[E] E) (y : V) {β : F} (hy : pair y = algebraMap F E β) (hβ : β ≠ 0)
    (τ : E) (hτ : Algebra.trace F E τ = 1) :
    Function.RightInverse (fun a : F => (algebraMap F E (a / β) * τ) • y)
      (fun z => Algebra.trace F E (pair z)) := by
  intro a
  change Algebra.trace F E (pair ((algebraMap F E (a / β) * τ) • y)) = a
  have hmul : (algebraMap F E (a / β) * τ) * algebraMap F E β = a • τ := by
    rw [Algebra.smul_def]
    calc
      _ = (algebraMap F E (a / β) * algebraMap F E β) * τ := by ring
      _ = _ := by rw [← map_mul, div_mul_cancel₀ a hβ]
  rw [map_smul, smul_eq_mul, hy, hmul, map_smul, hτ, smul_eq_mul, mul_one]

open MeasureTheory

/-- If the inverse different contains `n` integer-ring cosets and that ring has
mass `1 / √n`, the given additive Haar is `√n` times the Haar giving the inverse
different mass one. The two mass inputs are the local arithmetic and Fourier
normalization needed to instantiate this statement. -/
theorem eq26_frequencyHaar_eq_smul {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [SigmaFinite μ] [μ.IsAddLeftInvariant]
    (inverseDifferent : TopologicalSpace.PositiveCompacts G) (integers : Set G)
    (n : ℕ) (hn : 0 < n)
    (hindex : μ (inverseDifferent : Set G) = (n : ENNReal) * μ integers)
    (hmass : μ integers = ENNReal.ofReal ((Real.sqrt (n : ℝ))⁻¹)) :
    μ = ENNReal.ofReal (Real.sqrt (n : ℝ)) • Measure.addHaarMeasure inverseDifferent := by
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hvalue : (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) := by
    rw [← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.2 hnReal).ne']
    exact (Real.mul_self_sqrt hnReal.le).symm
  have hcast : (n : ENNReal) = ENNReal.ofReal (n : ℝ) := by simp
  calc
    μ = μ (inverseDifferent : Set G) • Measure.addHaarMeasure inverseDifferent :=
      Measure.addHaarMeasure_unique μ inverseDifferent
    _ = ENNReal.ofReal (Real.sqrt (n : ℝ)) • Measure.addHaarMeasure inverseDifferent := by
      rw [hindex, hmass, hcast, ← ENNReal.ofReal_mul hnReal.le, hvalue]

end RHAssembly.LiuPartII

#print axioms RHAssembly.LiuPartII.eq26_trace_half_frequency
#print axioms RHAssembly.LiuPartII.eq26_trace_phase
#print axioms RHAssembly.LiuPartII.eq26_norm_derivative_rightInverse
#print axioms RHAssembly.LiuPartII.eq26_frequencyHaar_eq_smul
