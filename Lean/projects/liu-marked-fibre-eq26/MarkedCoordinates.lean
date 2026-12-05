import Mathlib

/-! The marked affine slice in Liu §§8.1, 10.4, and 13.3. -/

namespace LiuMarkedFibre

variable {K : Type*} [Field K] [StarRing K]

/-- The rank-one complement is orthogonal to the source, has norm -N,
and enters the marked vector with coefficient -t/N. -/
theorem shifted_self_norm_iff (N t sourceNorm : K) (hN : N ≠ 0) (hs : star N = N) :
    sourceNorm - N * star (-(t / N)) * (-(t / N)) = -N ↔
      sourceNorm = (t * star t - N ^ 2) / N := by
  have hstar : star (-(t / N)) = -(star t / N) := by
    simp only [star_neg, star_div₀, hs]
  have hterm : N * (-(star t / N)) * (-(t / N)) = t * star t / N := by
    field_simp
  have hr : -N + t * star t / N = (t * star t - N ^ 2) / N := by
    field_simp
    ring
  rw [hstar, hterm, sub_eq_iff_eq_add, hr]

/-- The original middle basis replaces x_j by x_j/bar(π)+z/N and retains
z. Evaluating the two displayed coefficients returns the marked slice. -/
theorem glued_coordinates (π N t xj : K) (hπ : π ≠ 0)
    (hscale : π * star π = N) :
    ((star π * xj) / star π, (star π * xj) / N + (-(xj / π) - t / N)) =
      (xj, -(t / N)) := by
  have hs : star π ≠ 0 := star_ne_zero.mpr hπ
  apply Prod.ext
  · field_simp
  · have h : star π * xj / N = xj / π := by
      rw [← hscale]
      field_simp
    rw [h]
    ring

/-- In the alternative signature-normalized basis, the last vector is
z/π and the last coordinate of the same marked slice is -t/bar(π). -/
theorem normalized_last_coordinate (π N t : K) (hπ : π ≠ 0)
    (hscale : π * star π = N) : (-(t / star π)) / π = -(t / N) := by
  have hs : star π ≠ 0 := star_ne_zero.mpr hπ
  rw [← hscale]
  field_simp

end LiuMarkedFibre

#print axioms LiuMarkedFibre.shifted_self_norm_iff
#print axioms LiuMarkedFibre.glued_coordinates
#print axioms LiuMarkedFibre.normalized_last_coordinate
