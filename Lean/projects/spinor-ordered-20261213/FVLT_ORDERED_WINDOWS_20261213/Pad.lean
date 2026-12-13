import Band

/-! A rigidity test inspired by §20.7.3–4. This concerns the FIXED FVLT
crystal and commutation with all its prime shifts. The paper has extra spaces. -/
namespace FVLT.Windows
open ClippedFaces720720 Matrix

/-- Pull back amplitudes along a prime-raising edge, with zero at a missing edge. -/
def shift (c : Color) : Mat Vertex :=
  Matrix.of fun v w => if crystalF c v = some w then 1 else 0

theorem predecessor : ∀ v : Vertex, v ≠ 0 → ∃ (c : Color) (u : Vertex),
    crystalF c u = some v ∧ degree u < degree v := by decide +kernel

theorem edge_row (A : Mat Vertex) (c : Color) (u v : Vertex)
    (h : crystalF c u = some v) (j : Vertex) : (shift c * A) u j = A v j := by
  rw [Matrix.mul_apply]
  simp [shift,h]

theorem row_zero (A : Mat Vertex) (comm : ∀ c, shift c * A = A * shift c)
    (root : ∀ j, A 0 j = 0) : ∀ v j, A v j = 0 := by
  intro v
  induction v using WellFounded.induction (measure degree).wf with
  | h v ih =>
    by_cases hv : v = 0
    · subst v
      exact root
    obtain ⟨c,u,hu,hd⟩ := predecessor v hv
    intro j
    rw [← edge_row A c u v hu j, comm c, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [ih u hd k, zero_mul]

/-- Even a single confined row suffices. All other rows are forced by
commutation. No positivity, unitarity, or translation invariance is assumed. -/
theorem confined_scalar (A : Mat Vertex) (comm : ∀ c, shift c * A = A * shift c)
    (root : ∀ j, j ≠ 0 → A 0 j = 0) : A = A 0 0 • (1 : Mat Vertex) := by
  let D := A - A 0 0 • (1 : Mat Vertex)
  have hd : ∀ c, shift c * D = D * shift c := by
    intro c
    simp only [D, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      Matrix.one_mul, comm c]
  have h0 : ∀ j, D 0 j = 0 := by
    intro j
    simp only [D, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : j = 0
    · subst j
      simp
    · simp [root j h, Ne.symm h]
  exact sub_eq_zero.mp (show D = 0 from Matrix.ext (row_zero D hd h0))

/-- All displacements have magnitude strictly below log 5. In fact just
the positive-side exclusion is enough in our pullback convention. -/
theorem narrow_pad_scalar (A : Mat Vertex) (comm : ∀ c, shift c * A = A * shift c)
    (narrow : ∀ i j, 5 * divisor i ≤ divisor j → A i j = 0) :
    A = A 0 0 • (1 : Mat Vertex) := by
  have h : ∀ j : Vertex, j ≠ 0 → 5 * divisor 0 ≤ divisor j := by decide
  exact confined_scalar A comm fun j hj => narrow _ _ (h j hj)

#print axioms narrow_pad_scalar
end FVLT.Windows
