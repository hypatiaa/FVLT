import HeightTransport
import Mathlib.Analysis.Real.Sqrt
open Finset
namespace SignedBalance
noncomputable def mag (v : V) : ℝ := Real.sqrt (E v)
noncomputable def K (m a d : V) := mag m + mag a + mag d
theorem nonnegE (v : V) : 0 ≤ E v := sum_nonneg fun _ _ => sq_nonneg _
theorem magSq (v : V) : mag v ^ 2 = (E v : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast nonnegE v)
theorem triangle (v w : V) : mag (v+w) ≤ mag v + mag w := by
  have c : (dot v w)^2 ≤ E v * E w := sum_mul_sq_le_sq_mul_sq univ v w
  have cr : (dot v w : ℝ)^2 ≤ (E v : ℝ) * E w := by exact_mod_cast c
  have x : (dot v w : ℝ) ≤ mag v * mag w := by
    have nn : 0 ≤ mag v * mag w := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have z : (dot v w : ℝ)^2 ≤ (mag v * mag w)^2 := by
      rw [mul_pow,magSq,magSq]
      exact cr
    nlinarith
  apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
  rw [expansion]
  push_cast
  change (E v : ℝ) + 2*(dot v w : ℝ) + E w ≤ (mag v + mag w)^2
  nlinarith [magSq v,magSq w]
theorem negMag (d : V) : mag (-d) = mag d := by simp [mag,E]
theorem majorant (v m a d : V) : mag (v+(m+a-d)) ≤ mag v + K m a d := by
  apply (triangle _ _).trans
  apply add_le_add_right
  rw [sub_eq_add_neg]
  apply (triangle _ _).trans
  rw [negMag]
  exact add_le_add_left (triangle m a) _
theorem fluxBound (v z m a d : V) (u : ℕ)
    (transported : z = v + (m+a-d))
    (budget : mag v + K m a d ≤ Real.sqrt u) : E z ≤ (u:ℤ) := by
  have hh : mag z ≤ Real.sqrt u := transported.symm ▸ (majorant v m a d).trans budget
  have h := (Real.sqrt_le_sqrt_iff (show (0:ℝ) ≤ u by positivity)).mp hh
  exact_mod_cast h

theorem residualFlux (A B : Finset ℕ) (w z : ℕ → V) (u : ℕ)
    (budget : mag (readout A w) + K
      (fun i => ∑ b ∈ A ∩ B, (z b i - w b i))
      (readout (B \ A) z) (readout (A \ B) w) ≤ Real.sqrt u) :
    E (readout B z) ≤ (u:ℤ) :=
  fluxBound _ _ _ _ _ u (transport A B w z) budget
#print axioms triangle
#print axioms majorant
#print axioms fluxBound
#print axioms residualFlux
end SignedBalance
