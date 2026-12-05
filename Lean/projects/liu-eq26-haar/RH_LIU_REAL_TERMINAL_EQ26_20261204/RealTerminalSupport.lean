import OrbitalJointSupport
import UnitTriangularRecovery
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Compact-cut support of the original vector-valued function in Liu §11.3. -/

open Set Topology Function MeasureTheory LiuOrbitalStep LiuOrbitalSupport
open scoped Matrix

namespace LiuRealTerminal

variable {n m : ℕ}

open scoped Matrix.Norms.L2Operator in
/-- The closed operator-norm box in the orthonormal ambient coordinates is compact. -/
theorem isCompact_real_operator_box (Rbox : ℝ) :
    IsCompact {M : WittMatrix ℂ n m | ‖M‖ ≤ Rbox} := by
  simpa only [Metric.closedBall, dist_zero_right] using
    (isCompact_closedBall (0 : WittMatrix ℂ n m) Rbox)

open scoped Matrix.Norms.L2Operator in
/-- Transport the compact operator-norm box from the original orthonormal basis
to the Witt basis by the continuous change-of-basis map. -/
theorem isCompact_witt_box (Rbox : ℝ)
    (toWitt : WittMatrix ℂ n m → WittMatrix ℂ n m) (hWitt : Continuous toWitt) :
    IsCompact (toWitt '' {M | ‖M‖ ≤ Rbox}) :=
  (isCompact_real_operator_box Rbox).image hWitt

private theorem diagonal_mul_inverse (p : Fin n → ℂˣ) :
    headDiagonal p * headDiagonalInv p = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  simp

private def recoverCutPoint (J Jinv : Matrix (Fin m) (Fin m) ℂ)
    (rE rA : ((Fin n → ℂˣ) × Square ℂ n) → Square ℂ n)
    (p : Fin n → ℂˣ) (M k : WittMatrix ℂ n m) : WittMatrix ℂ n m :=
  let E := rE (p, B31 M)
  let A := rA (p, B31 M)
  let D := B21 M * A.adjugate * headDiagonalInv p
  let C := B11 M * A.adjugate * headDiagonalInv p
  let U := Eᴴ.adjugate
  let B := -(U * Dᴴ * J)
  wittAdjoint J Jinv (upperWitt U C E B D) * k

set_option maxHeartbeats 1000000 in
private theorem recoverCutPoint_eq (J Jinv : Matrix (Fin m) (Fin m) ℂ)
    (rE rA : ((Fin n → ℂˣ) × Square ℂ n) → Square ℂ n)
    (p : Fin n → ℂˣ) (Q : Square ℂ n) (L : Matrix (Fin m) (Fin m) ℂ)
    (M k : WittMatrix ℂ n m) (u₁ u₂ : WittUpper ℂ n m)
    (hE : LowerUnitriangular u₁.E) (hA : UpperUnitriangular u₂.A)
    (hGram : u₁.matrixᴴ * wittGram J * u₁.matrix = wittGram J)
    (hM : M = u₁.matrix * headMiddle (headDiagonal p) Q L * u₂.matrix)
    (hrec : ∀ E A, LowerUnitriangular E → UpperUnitriangular A →
      rE (p, lowerLeftEntry E A (fun j => (p j : ℂ))) = E ∧
      rA (p, lowerLeftEntry E A (fun j => (p j : ℂ))) = A) :
    recoverCutPoint J Jinv rE rA p M k = wittAdjoint J Jinv u₁.matrix * k := by
  obtain ⟨h31, -, h21, -, h11, -⟩ := orbital_block_entries u₁.A u₁.C u₁.E u₂.A u₂.C u₂.E
    (headDiagonal p) Q u₁.B u₂.B u₁.D u₂.D L M hM
  have hentry : B31 M = lowerLeftEntry u₁.E u₂.A (fun j => (p j : ℂ)) := by
    rw [h31]
    ext i j
    rw [Matrix.mul_apply]
    simp only [lowerLeftEntry, headDiagonal, Matrix.mul_diagonal]
  obtain ⟨he, ha⟩ := hrec _ _ hE hA
  rw [← hentry] at he ha
  have hdetA : u₂.A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (M := u₂.A) (fun _ _ hij => hA.2 _ _ hij)]
    simp [hA.1]
  have hdetE : u₁.E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular u₁.E (fun _ _ hij => hE.2 _ _ hij)]
    simp [hE.1]
  have hright : u₂.A * u₂.A.adjugate = 1 := by
    rw [Matrix.mul_adjugate, hdetA, one_smul]
  have hleft : u₁.Eᴴ.adjugate * u₁.Eᴴ = 1 := by
    rw [Matrix.adjugate_mul, Matrix.det_conjTranspose, hdetE, star_one, one_smul]
  obtain ⟨hGA, hGB⟩ := upperWitt_gram_entries u₁.A u₁.C u₁.E u₁.B u₁.D J hGram
  have hU : u₁.Eᴴ.adjugate = u₁.A := by
    calc
      u₁.Eᴴ.adjugate = u₁.Eᴴ.adjugate * (u₁.Eᴴ * u₁.A) := by rw [hGA, mul_one]
      _ = u₁.A := by rw [← mul_assoc, hleft, one_mul]
  have hB : -(u₁.A * u₁.Dᴴ * J) = u₁.B := by
    have hGB' : u₁.Eᴴ * u₁.B = -(u₁.Dᴴ * J) := eq_neg_of_add_eq_zero_left hGB
    calc
      -(u₁.A * u₁.Dᴴ * J) = u₁.A * (u₁.Eᴴ * u₁.B) := by
        rw [hGB', Matrix.mul_neg, Matrix.mul_assoc]
      _ = u₁.B := by rw [← hU, ← Matrix.mul_assoc, hleft, Matrix.one_mul]
  have hD : B21 M * u₂.A.adjugate * headDiagonalInv p = u₁.D := by
    rw [h21]
    simp only [Matrix.mul_assoc, hright, diagonal_mul_inverse, Matrix.mul_one]
  have hC : B11 M * u₂.A.adjugate * headDiagonalInv p = u₁.C := by
    rw [h11]
    simp only [Matrix.mul_assoc, hright, diagonal_mul_inverse, Matrix.mul_one]
  simp only [recoverCutPoint, he, ha, hD, hC, hU, hB, WittUpper.matrix]

private theorem continuous_adjoint (J Jinv : Matrix (Fin m) (Fin m) ℂ) :
    Continuous (wittAdjoint J Jinv : WittMatrix ℂ n m → WittMatrix ℂ n m) :=
  ((continuous_const (y := (wittGram Jinv : WittMatrix ℂ n m))).matrix_mul
    continuous_id.matrix_conjTranspose).matrix_mul continuous_const

set_option maxHeartbeats 1000000 in
private theorem continuous_recoverCutPoint (J Jinv : Matrix (Fin m) (Fin m) ℂ)
    (rE rA : ((Fin n → ℂˣ) × Square ℂ n) → Square ℂ n)
    (he : Continuous rE) (ha : Continuous rA) :
    Continuous (fun q : (Fin n → ℂˣ) × (WittMatrix ℂ n m × WittMatrix ℂ n m) =>
      recoverCutPoint J Jinv rE rA q.1 q.2.1 q.2.2) := by
  let X := (Fin n → ℂˣ) × (WittMatrix ℂ n m × WittMatrix ℂ n m)
  have hM : Continuous (fun q : X => q.2.1) := continuous_fst.comp continuous_snd
  have htri : Continuous (fun q : X => (q.1, B31 q.2.1)) :=
    continuous_fst.prodMk (hM.matrix_submatrix _ _)
  have hE := he.comp htri
  have hA := ha.comp htri
  have hinv : Continuous (fun q : X => headDiagonalInv q.1) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases hij : i = j
    · subst j
      simp only [headDiagonalInv, Matrix.diagonal_apply_eq]
      exact Units.continuous_coe_inv.comp ((continuous_apply i).comp continuous_fst)
    · simpa only [headDiagonalInv, Matrix.diagonal_apply_ne _ hij] using
        (continuous_const : Continuous (fun _ : X => (0 : ℂ)))
  have hD := ((hM.matrix_submatrix (Sum.inr ∘ Sum.inl) Sum.inl).matrix_mul
    hA.matrix_adjugate).matrix_mul hinv
  have hC := ((hM.matrix_submatrix Sum.inl Sum.inl).matrix_mul hA.matrix_adjugate).matrix_mul hinv
  have hU := hE.matrix_conjTranspose.matrix_adjugate
  have hB := ((hU.matrix_mul hD.matrix_conjTranspose).matrix_mul (continuous_const (y := J))).neg
  have hu := continuous_block3 hU hB hC
    (continuous_const (y := (0 : Matrix (Fin m) (Fin n) ℂ)))
    (continuous_const (y := (1 : Matrix (Fin m) (Fin m) ℂ))) hD
    (continuous_const (y := (0 : Square ℂ n)))
    (continuous_const (y := (0 : Matrix (Fin n) (Fin m) ℂ))) hE
  exact ((continuous_adjoint J Jinv).comp hu).matrix_mul (continuous_snd.comp continuous_snd)

variable {G I : Type*} [Group G] [TopologicalSpace G] [Zero I]

set_option maxHeartbeats 1000000 in
/-- Both nonzero values of the original cut function force `y` into one compact set,
uniformly on a compact set of nonzero heads. The real norm box is the compact set `K`. -/
theorem exists_compact_real_terminal_support
    (ρ : G →* WittMatrix ℂ n m) (hρ : IsClosedEmbedding ρ)
    (J Jinv : Matrix (Fin m) (Fin m) ℂ) (hJ : Jinv * J = 1)
    (hgram : ∀ g, (ρ g)ᴴ * wittGram J * ρ g = wittGram J)
    (U L : Subgroup G) (K : Set (WittMatrix ℂ n m)) (hK : IsCompact K)
    (F : G → I) (hcut : ∀ y, F y ≠ 0 → ∃ u ∈ U, ρ (u * y) ∈ K)
    (hU : ∀ u ∈ U, ∃ b : WittUpper ℂ n m,
      ρ u = b.matrix ∧ LowerUnitriangular b.E ∧ UpperUnitriangular b.A)
    (hL : ∀ l ∈ L, ∃ d : Matrix (Fin m) (Fin m) ℂ, ρ l = middleOnly d)
    (P : Set (Fin n → ℂˣ)) (hP : IsCompact P)
    (w : (Fin n → ℂˣ) → G) (Q : (Fin n → ℂˣ) → Square ℂ n)
    (hw : ∀ p ∈ P, ρ (w p) = headMiddle (headDiagonal p) (Q p) 1) :
    ∃ C : Set G, IsCompact C ∧ ∀ p ∈ P, ∀ σ ∈ L, ∀ y,
      F y ≠ 0 → F ((w p * σ)⁻¹ * y) ≠ 0 → y ∈ C := by
  obtain ⟨rE, rA, he, ha, hrec⟩ := exists_joint_continuous_unit_triangular_recovery (R := ℂ) n
  let X := (Fin n → ℂˣ) × (WittMatrix ℂ n m × WittMatrix ℂ n m)
  let input (q : X) : X := (q.1, q.2.1 * wittAdjoint J Jinv q.2.2, q.2.1)
  let recovery (q : X) := recoverCutPoint J Jinv rE rA q.1 q.2.1 q.2.2
  have hinput : Continuous input := by
    exact continuous_fst.prodMk (((continuous_fst.comp continuous_snd).matrix_mul
      ((continuous_adjoint J Jinv).comp (continuous_snd.comp continuous_snd))).prodMk
      (continuous_fst.comp continuous_snd))
  let B := (recovery ∘ input) '' (P ×ˢ (K ×ˢ K))
  have hB : IsCompact B := (hP.prod (hK.prod hK)).image
    ((continuous_recoverCutPoint J Jinv rE rA he ha).comp hinput)
  refine ⟨ρ ⁻¹' B, hρ.isCompact_preimage hB, ?_⟩
  intro p hp σ hσ y hy hy'
  obtain ⟨u₁, hu₁, hk₁⟩ := hcut y hy
  obtain ⟨u', hu', hk₂⟩ := hcut _ hy'
  obtain ⟨b₁, hb₁, hE, -⟩ := hU u₁ hu₁
  obtain ⟨b₂, hb₂, -, hA⟩ := hU u'⁻¹ (U.inv_mem hu')
  obtain ⟨d, hd⟩ := hL σ hσ
  let k₁ := u₁ * y
  let k₂ := u' * ((w p * σ)⁻¹ * y)
  have hAdj (g : G) : wittAdjoint J Jinv (ρ g) = ρ g⁻¹ := by
    apply wittAdjoint_eq_inverse J Jinv hJ _ _ _ (hgram g)
    rw [← map_mul, mul_inv_cancel, map_one]
  have hratio : k₁ * k₂⁻¹ = u₁ * (w p * σ) * u'⁻¹ := by dsimp [k₁, k₂]; group
  have hM : ρ k₁ * wittAdjoint J Jinv (ρ k₂) =
      b₁.matrix * headMiddle (headDiagonal p) (Q p) d * b₂.matrix := by
    rw [hAdj, ← map_mul, hratio, map_mul, map_mul, map_mul, hb₁, hb₂, hw p hp, hd,
      headMiddle_middleOnly]
  have hG : b₁.matrixᴴ * wittGram J * b₁.matrix = wittGram J := by
    rw [← hb₁]
    exact hgram u₁
  refine ⟨(p, ρ k₁, ρ k₂), ⟨hp, hk₁, hk₂⟩, ?_⟩
  change recoverCutPoint J Jinv rE rA p (ρ k₁ * wittAdjoint J Jinv (ρ k₂)) (ρ k₁) = ρ y
  rw [recoverCutPoint_eq J Jinv rE rA p (Q p) d _ _ b₁ b₂ hE hA hG hM (hrec p),
    ← hb₁, hAdj, ← map_mul, show u₁⁻¹ * k₁ = y by simp [k₁]]

variable [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace I] {E : Type*} [NormedAddCommGroup E]

/-- The continuous rank-one integrand is Bochner integrable on the original Haar measure
once the two active arguments are trapped in the compact set from the cut. -/
theorem real_terminal_integrable_of_cut (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (F : G → I) (hF : Continuous F) (pair : I → I → E)
    (hpair : Continuous (uncurry pair)) (hleft : ∀ b, pair 0 b = 0)
    (hright : ∀ a, pair a 0 = 0) (w σ : G) {C : Set G} (hC : IsCompact C)
    (hcut : ∀ y, F y ≠ 0 → F ((w * σ)⁻¹ * y) ≠ 0 → y ∈ C) :
    Integrable (fun y => pair (F y) (F ((w * σ)⁻¹ * y))) μ := by
  have hcont : Continuous (fun y => pair (F y) (F ((w * σ)⁻¹ * y))) :=
    hpair.comp (hF.prodMk (hF.comp (continuous_const.mul continuous_id)))
  apply hcont.integrable_of_hasCompactSupport
  apply hC.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hC.isClosed
  intro y hy
  change pair (F y) (F ((w * σ)⁻¹ * y)) ≠ 0 at hy
  apply hcut y
  · intro hz
    exact hy (by rw [hz, hleft])
  · intro hz
    exact hy (by rw [hz, hright])

/-- Fixed-head integrability directly from the Gram realization and the original cut. -/
theorem real_terminal_integrable
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ρ : G →* WittMatrix ℂ n m) (hρ : IsClosedEmbedding ρ)
    (J Jinv : Matrix (Fin m) (Fin m) ℂ) (hJ : Jinv * J = 1)
    (hgram : ∀ g, (ρ g)ᴴ * wittGram J * ρ g = wittGram J)
    (U L : Subgroup G) (K : Set (WittMatrix ℂ n m)) (hK : IsCompact K)
    (F : G → I) (hF : Continuous F) (hcut : ∀ y, F y ≠ 0 → ∃ u ∈ U, ρ (u * y) ∈ K)
    (hU : ∀ u ∈ U, ∃ b : WittUpper ℂ n m,
      ρ u = b.matrix ∧ LowerUnitriangular b.E ∧ UpperUnitriangular b.A)
    (hL : ∀ l ∈ L, ∃ d : Matrix (Fin m) (Fin m) ℂ, ρ l = middleOnly d)
    (p : Fin n → ℂˣ) (Q : Square ℂ n) (w σ : G) (hσ : σ ∈ L)
    (hw : ρ w = headMiddle (headDiagonal p) Q 1)
    (pair : I → I → E) (hpair : Continuous (uncurry pair))
    (hleft : ∀ b, pair 0 b = 0) (hright : ∀ a, pair a 0 = 0) :
    Integrable (fun y => pair (F y) (F ((w * σ)⁻¹ * y))) μ := by
  obtain ⟨C, hC, hcover⟩ := exists_compact_real_terminal_support ρ hρ J Jinv hJ hgram U L K hK
    F hcut hU hL {p} isCompact_singleton (fun _ => w) (fun _ => Q) (by
      intro q hq
      rwa [mem_singleton_iff.mp hq])
  exact real_terminal_integrable_of_cut μ F hF pair hpair hleft hright w σ hC
    (hcover p (mem_singleton p) σ hσ)

omit [T2Space G] in
/-- Continuity of the orbital tensor as the unit head and last-floor representative vary
continuously, using the same compact support for the entire parameter set. -/
theorem real_terminal_continuousOn_of_cut {X : Type*} [TopologicalSpace X] [NormedSpace ℝ E]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (s : Set X)
    (F : G → I) (hF : Continuous F) (pair : I → I → E)
    (hpair : Continuous (uncurry pair)) (hleft : ∀ b, pair 0 b = 0)
    (hright : ∀ a, pair a 0 = 0) (w σ : X → G) (hw : ContinuousOn w s)
    (hσ : ContinuousOn σ s) {C : Set G} (hC : IsCompact C)
    (hcut : ∀ x ∈ s, ∀ y, F y ≠ 0 → F ((w x * σ x)⁻¹ * y) ≠ 0 → y ∈ C) :
    ContinuousOn (fun x => ∫ y, pair (F y) (F ((w x * σ x)⁻¹ * y)) ∂μ) s := by
  let f (x : X) (y : G) := pair (F y) (F ((w x * σ x)⁻¹ * y))
  have hwσ : ContinuousOn (fun q : X × G => (w q.1 * σ q.1)⁻¹) (s ×ˢ univ) :=
    ((hw.mul hσ).inv).comp continuous_fst.continuousOn fun _ hq => hq.1
  have hfirst : ContinuousOn (fun q : X × G => F q.2) (s ×ˢ univ) :=
    (hF.comp continuous_snd).continuousOn
  have hsecond : ContinuousOn (fun q : X × G => F ((w q.1 * σ q.1)⁻¹ * q.2)) (s ×ˢ univ) :=
    hF.comp_continuousOn (hwσ.mul continuous_snd.continuousOn)
  apply continuousOn_integral_of_compact_support (f := f) hC
    (hpair.comp_continuousOn (hfirst.prodMk hsecond))
  intro x y hx hy
  by_cases hFy : F y = 0
  · simp only [f, hFy, hleft]
  · have htranslated : F ((w x * σ x)⁻¹ * y) = 0 := by
      by_contra hne
      exact hy (hcut x hx y hFy hne)
    simp only [f, htranslated, hright]

omit [T2Space G] in
/-- Compact sets of unit heads give a continuous orbital tensor for continuous
last-floor representatives, including representatives at a unit-modulus last entry. -/
theorem real_terminal_continuousOn
    [NormedSpace ℝ E] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ρ : G →* WittMatrix ℂ n m) (hρ : IsClosedEmbedding ρ)
    (J Jinv : Matrix (Fin m) (Fin m) ℂ) (hJ : Jinv * J = 1)
    (hgram : ∀ g, (ρ g)ᴴ * wittGram J * ρ g = wittGram J)
    (U L : Subgroup G) (K : Set (WittMatrix ℂ n m)) (hK : IsCompact K)
    (F : G → I) (hF : Continuous F) (hcut : ∀ y, F y ≠ 0 → ∃ u ∈ U, ρ (u * y) ∈ K)
    (hU : ∀ u ∈ U, ∃ b : WittUpper ℂ n m,
      ρ u = b.matrix ∧ LowerUnitriangular b.E ∧ UpperUnitriangular b.A)
    (hL : ∀ l ∈ L, ∃ d : Matrix (Fin m) (Fin m) ℂ, ρ l = middleOnly d)
    (P : Set (Fin n → ℂˣ)) (hP : IsCompact P)
    (w σ : (Fin n → ℂˣ) → G) (Q : (Fin n → ℂˣ) → Square ℂ n)
    (hw : ∀ p ∈ P, ρ (w p) = headMiddle (headDiagonal p) (Q p) 1)
    (hσ : ∀ p ∈ P, σ p ∈ L) (hwc : ContinuousOn w P) (hσc : ContinuousOn σ P)
    (pair : I → I → E) (hpair : Continuous (uncurry pair))
    (hleft : ∀ b, pair 0 b = 0) (hright : ∀ a, pair a 0 = 0) :
    ContinuousOn (fun p => ∫ y, pair (F y) (F ((w p * σ p)⁻¹ * y)) ∂μ) P := by
  obtain ⟨C, hC, hcover⟩ := exists_compact_real_terminal_support ρ hρ J Jinv hJ hgram U L K hK
    F hcut hU hL P hP w Q hw
  exact real_terminal_continuousOn_of_cut μ P F hF pair hpair hleft hright w σ hwc hσc hC
    (fun p hp => hcover p hp (σ p) (hσ p hp))

#print axioms isCompact_real_operator_box
#print axioms isCompact_witt_box
#print axioms exists_compact_real_terminal_support
#print axioms real_terminal_integrable_of_cut
#print axioms real_terminal_integrable
#print axioms real_terminal_continuousOn_of_cut
#print axioms real_terminal_continuousOn

end LiuRealTerminal
