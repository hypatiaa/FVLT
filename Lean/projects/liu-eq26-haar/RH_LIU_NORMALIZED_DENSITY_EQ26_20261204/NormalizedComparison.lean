import MarkedClassAverage
import LiuRealNormFibre
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! The normalization and the comparison over common last entries in Liu (26)–(28).
The rank-one Weil identity and the finite chart disintegration are explicit inputs to these
comparison theorems. -/

open MeasureTheory
open scoped BigOperators

namespace Liu.NormalizedDensity

/-- The finite density in (26), before the discriminant factor. The two measures are the
covolume-one finite vector measure and the frequency measure giving the inverse different
mass one, respectively. The base-field phase already incorporates the relative trace. -/
noncomputable def finiteNormFourierDensity {Y U A : Type*} [MeasurableSpace Y]
    [MeasurableSpace U] [AddGroup A] [Mul A]
    (vectorMeasure : Measure Y) (frequencyMeasure : Measure U) (F : Y → ℝ)
    (Q : Y → A) (β : A) (frequency : U → A) (ψ : A → ℂ) : ℝ :=
  (∫ u, (∫ y, (F y : ℂ) * ψ (frequency u * (Q y - β)) ∂vectorMeasure) ∂frequencyMeasure).re

theorem sqrt_discriminant_eq_quarter_power {D₀ D : ℝ} (h₀ : 0 < D₀) (hD : D = D₀ ^ 2) :
    Real.sqrt D₀ = D ^ ((1 : ℝ)/4) := by
  rw [hD, Real.sqrt_eq_rpow, ← Real.rpow_natCast D₀ 2, ← Real.rpow_mul h₀.le]
  congr 1
  norm_num

/-- The rank-one Weil theorem can use a smooth compact test that equals one on the
positive norm fibre, just as Liu's Gaussian does. This is a test on the ambient real
space, not a cutoff inserted into the fibre measure. -/
theorem exists_compact_real_fibre_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (β : ℝ) :
    ∃ f : E → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧ HasCompactSupport f ∧
      ∀ x, ‖x‖ ^ 2 = β → f x = 1 := by
  let bump : ContDiffBump (0 : E) :=
    { rIn := Real.sqrt β + 1
      rOut := Real.sqrt β + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  refine ⟨bump, bump.contDiff, bump.hasCompactSupport, ?_⟩
  intro x hx
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖x‖ ≤ Real.sqrt β + 1
  calc
    ‖x‖ = Real.sqrt β := by rw [← hx, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ _ := by linarith

/-- A rank-one quotient-average identity in the base-field Haar normalization becomes
exactly the marked class sum in (26). This combines the probability class weights, the
discriminant conversion, and the real-place densities already computed from Euclidean volume. -/
theorem eq26_class_sum_of_rank_one_average {Q C V : Type*} [MeasurableSpace Q] [Fintype C]
    [Nonempty C] [Fintype V] (μ : Measure Q) [IsProbabilityMeasure μ]
    (classOf : Q → C) (measurableCell : ∀ c, MeasurableSet (MarkedClassAverage.cell classOf c))
    (count : C → Q → ℝ) (levelVolume : ℝ)
    (hcount : ∀ c, count c = (MarkedClassAverage.cell classOf c).indicator (fun _ => (1 : ℝ)))
    (hquotient : ∀ c, (∫ q, count c q ∂μ) = levelVolume)
    (classSum : C → ℝ) (orbitalSum : Q → ℝ) (hvalue : ∀ q, orbitalSum q = classSum (classOf q))
    (D₀ D : ℝ) (h₀ : 0 < D₀) (hD : D = D₀ ^ 2)
    (j : ℕ) (βv : V → ℝ) (Df : ℝ)
    (hWeil : (∫ q, orbitalSum q ∂μ) = Real.sqrt D₀ *
      (∏ v, LiuRealNormFibre.fibreDensity j (βv v)) * Df) :
    (∑ c, classSum c) = (Fintype.card C : ℝ) * D ^ ((1 : ℝ)/4) *
      (∏ v, LiuRealNormFibre.fibreDensity j (βv v)) * Df := by
  rw [MarkedClassAverage.sum_eq_card_mul_integral μ classOf measurableCell count levelVolume
    hcount hquotient classSum orbitalSum hvalue, hWeil,
    sqrt_discriminant_eq_quarter_power h₀ hD]
  ring

/-- Total real last-entry weight in (23), where `gap v = |Φ_v(t)|² - N²`. -/
noncomputable def entryWeight {V : Type*} [Fintype V] (j : ℕ) (gap : V → ℝ) : ℝ :=
  ∏ v, gap v ^ j

/-- The scalar `C_S` in (28) with `j+1` the complex rank and `f` the number of real places. -/
noncomputable def siegelConstant (D vE N : ℝ) (j f : ℕ) : ℝ :=
  D ^ ((1 : ℝ)/4) * vE ^ (j + 1) *
    (Real.pi ^ (j + 1) / (j.factorial * N ^ (j + 1))) ^ f

/-- The normalized archimedean fibre at `gap/N` and the finite determinant modulus `N⁻ᶠ`
combine to give `C_S * G(t)`. In particular every occurrence of `N` is accounted for before
passing to a sum over entries. -/
theorem eq28_density_factorization {V : Type*} [Fintype V] (D vE N : ℝ) (hN : 0 < N)
    (j : ℕ) (gap : V → ℝ) :
    D ^ ((1 : ℝ)/4) * (∏ v, LiuRealNormFibre.fibreDensity j (gap v / N)) *
        (vE ^ (j + 1) * (N ^ Fintype.card V)⁻¹) =
      siegelConstant D vE N j (Fintype.card V) * entryWeight j gap := by
  have hunif (v : V) : LiuRealNormFibre.fibreDensity j (gap v / N) =
      (Real.pi ^ (j + 1) / (j.factorial * N ^ j)) * gap v ^ j := by
    unfold LiuRealNormFibre.fibreDensity
    rw [div_pow]
    have hN' : N ^ j ≠ 0 := pow_ne_zero _ hN.ne'
    have hj : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    field_simp
  simp only [hunif, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, siegelConstant,
    entryWeight, ← inv_pow, pow_succ N]
  have hbase : (Real.pi ^ (j+1) / (j.factorial * N ^ j)) * N⁻¹ =
      Real.pi ^ (j+1) / (j.factorial * (N ^ j * N)) := by
    simp only [div_eq_mul_inv, mul_inv, mul_assoc]
  have hpow := congrArg (fun a : ℝ => a ^ Fintype.card V) hbase
  rw [mul_pow] at hpow
  rw [← hpow]
  ring

/-- Turn the fixed-entry normalization into the comparison on any finite collection of
positive last entries. The finite disintegration (27), exact class normalization (26),
and nonnegative subset comparison (25) are supplied as their respective inequalities. -/
theorem eq28_sum_over_entries {T : Type*} (entries : Finset T)
    (G Q blocks classTotal : T → ℝ) (R₀ RZ Cstar dC CS exterior : ℝ)
    (hRZ : 0 < RZ) (hCstar : 0 < Cstar) (hG : ∀ t ∈ entries, 0 < G t)
    (h25 : ∀ t ∈ entries, R₀^2 * G t * RZ / Cstar * blocks t ≤ classTotal t)
    (h26_27 : ∀ t ∈ entries, classTotal t ≤ dC * exterior * CS * G t * Q t) :
    R₀^2 * (∑ t ∈ entries, blocks t) ≤
      exterior * Cstar * dC * CS * (∑ t ∈ entries, Q t / RZ) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  have h := (h25 t ht).trans (h26_27 t ht)
  have hc : 0 < G t * RZ / Cstar := div_pos (mul_pos (hG t ht) hRZ) hCstar
  apply le_of_mul_le_mul_right _ hc
  calc
    R₀ ^ 2 * blocks t * (G t * RZ / Cstar) = R₀ ^ 2 * G t * RZ / Cstar * blocks t := by ring
    _ ≤ dC * exterior * CS * G t * Q t := h
    _ = exterior * Cstar * dC * CS * (Q t / RZ) * (G t * RZ / Cstar) := by
      field_simp

/-- The exact class formula and the finite bound are all the quantitative inputs needed
above the selected-block comparison. This uses one normalization for every last entry. -/
theorem eq28_sum_of_finite_density {T V : Type*} [Fintype V] (entries : Finset T)
    (gap : T → V → ℝ) (Q blocks classTotal Df : T → ℝ)
    (D vE N R₀ RZ Cstar dC exterior : ℝ) (j : ℕ)
    (hN : 0 < N) (hRZ : 0 < RZ) (hCstar : 0 < Cstar) (hD : 0 ≤ D) (hdC : 0 ≤ dC)
    (hgap : ∀ t ∈ entries, ∀ v, 0 < gap t v)
    (h25 : ∀ t ∈ entries, R₀^2 * entryWeight j (gap t) * RZ / Cstar * blocks t ≤ classTotal t)
    (h26 : ∀ t ∈ entries, classTotal t = dC * D ^ ((1 : ℝ)/4) *
      (∏ v, LiuRealNormFibre.fibreDensity j (gap t v / N)) * Df t)
    (h27 : ∀ t ∈ entries, Df t ≤ exterior * (vE ^ (j + 1) * (N ^ Fintype.card V)⁻¹) * Q t) :
    R₀^2 * (∑ t ∈ entries, blocks t) ≤ exterior * Cstar * dC *
      siegelConstant D vE N j (Fintype.card V) * (∑ t ∈ entries, Q t / RZ) := by
  refine eq28_sum_over_entries entries (fun t => entryWeight j (gap t)) Q blocks classTotal
    R₀ RZ Cstar dC _ exterior hRZ hCstar ?_ h25 ?_
  · intro t ht
    exact Finset.prod_pos (fun v _ => pow_pos (hgap t ht v) _)
  · intro t ht
    have hprod : 0 ≤ ∏ v, LiuRealNormFibre.fibreDensity j (gap t v / N) := by
      apply Finset.prod_nonneg
      intro v _
      unfold LiuRealNormFibre.fibreDensity
      exact mul_nonneg (by positivity) (pow_nonneg (div_pos (hgap t ht v) hN).le _)
    rw [h26 t ht]
    refine (mul_le_mul_of_nonneg_left (h27 t ht) (by positivity)).trans_eq ?_
    calc
      _ = dC * exterior * (D ^ ((1 : ℝ)/4) *
        (∏ v, LiuRealNormFibre.fibreDensity j (gap t v / N)) *
        (vE ^ (j+1) * (N ^ Fintype.card V)⁻¹)) * Q t := by ring
      _ = _ := by rw [eq28_density_factorization D vE N hN j (gap t), mul_assoc _ (siegelConstant ..)]

#print axioms eq26_class_sum_of_rank_one_average
#print axioms exists_compact_real_fibre_test
#print axioms eq28_density_factorization
#print axioms eq28_sum_over_entries
#print axioms eq28_sum_of_finite_density

end Liu.NormalizedDensity
