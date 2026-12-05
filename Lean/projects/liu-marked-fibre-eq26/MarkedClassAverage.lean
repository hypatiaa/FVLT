import Mathlib

/-!
# Averaging over marked source classes

Liu §13.3 uses the probability-Haar integral of an invariant orbit sum.
A class map describes the partition of the quotient by right-level orbits.
The value on a class is supplied by the orbit sum at its chosen representative.
The quotient integration formula for a level coset gives a common level volume
when integrated against its transporter count. The weight is the level volume
divided by the order of the rational stabilizer.
-/

open MeasureTheory
open scoped BigOperators

namespace Liu.MarkedClassAverage

section Transporter

variable {G : Type*} [Group G]

/-- The rational elements carrying a point into the chosen right-level coset. -/
def transporter (Γ K : Subgroup G) (c g : G) :=
  {δ : Γ // c⁻¹ * ((δ : G)⁻¹ * g) ∈ K}

/-- On the coset of c, the transporter is a translate of the rational
stabilizer. The right-level coordinate cancels in the subgroup condition. -/
def transporterEquiv (Γ K : Subgroup G) (c : G) (δ₀ : Γ) (k : K) :
    transporter Γ K c ((δ₀ : G) * c * (k : G)) ≃ transporter Γ K c c := by
  have h (δ : Γ) :
      c⁻¹ * ((δ : G)⁻¹ * ((δ₀ : G) * c * (k : G))) ∈ K ↔
        c⁻¹ * ((((δ₀⁻¹ * δ : Γ) : G))⁻¹ * c) ∈ K := by
    have he : c⁻¹ * ((δ : G)⁻¹ * ((δ₀ : G) * c * (k : G))) =
        (c⁻¹ * ((((δ₀⁻¹ * δ : Γ) : G))⁻¹ * c)) * (k : G) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [he]
    constructor
    · intro hh
      simpa [mul_assoc] using K.mul_mem hh (K.inv_mem k.property)
    · intro hh
      exact K.mul_mem hh k.property
  refine {
    toFun := fun δ => ⟨δ₀⁻¹ * δ.val, (h δ.val).mp δ.property⟩
    invFun := fun δ => ⟨δ₀ * δ.val, (h (δ₀ * δ.val)).mpr ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · simpa [← mul_assoc] using δ.property
  · intro δ
    apply Subtype.ext
    simp [← mul_assoc]
  · intro δ
    apply Subtype.ext
    simp [← mul_assoc]

theorem nonempty_transporter_iff (Γ K : Subgroup G) (c g : G) :
    Nonempty (transporter Γ K c g) ↔ ∃ δ₀ : Γ, ∃ k : K, g = (δ₀ : G) * c * (k : G) := by
  constructor
  · rintro ⟨δ⟩
    refine ⟨δ.val, ⟨_, δ.property⟩, ?_⟩
    group
  · rintro ⟨δ₀, k, rfl⟩
    refine ⟨(transporterEquiv Γ K c δ₀ k).symm ⟨1, ?_⟩⟩
    simp

end Transporter

variable {Q C : Type*} [MeasurableSpace Q] [Fintype C]

/-- The cell corresponding to one marked class in the quotient. -/
def cell (classOf : Q → C) (c : C) : Set Q :=
  {q | classOf q = c}

/-- Integrate a class-invariant function by splitting it into its measurable
class indicators. The measure weights are the masses of the cells. -/
theorem integral_eq_weighted_sum (μ : Measure Q) [IsFiniteMeasure μ]
    (classOf : Q → C) (measurableCell : ∀ c, MeasurableSet (cell classOf c))
    (value : C → ℝ) (f : Q → ℝ) (hvalue : ∀ q, f q = value (classOf q)) :
    (∫ q, f q ∂μ) = ∑ c, μ.real (cell classOf c) * value c := by
  classical
  let term : C → Q → ℝ := fun c => (cell classOf c).indicator (fun _ => value c)
  have hterm (c : C) : Integrable (term c) μ :=
    (integrable_const (value c)).indicator (measurableCell c)
  have hsplit (q : Q) : f q = ∑ c, term c q := by
    rw [hvalue]
    symm
    calc
      (∑ c, term c q) = term (classOf q) q := by
        apply Finset.sum_eq_single (classOf q)
        · intro c _ hne
          exact Set.indicator_of_notMem (show q ∉ cell classOf c from Ne.symm hne) _
        · intro hn
          exact (hn (Finset.mem_univ _)).elim
      _ = value (classOf q) :=
        Set.indicator_of_mem (show q ∈ cell classOf (classOf q) from rfl) _
  calc
    (∫ q, f q ∂μ) = ∫ q, ∑ c, term c q ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hsplit)
    _ = ∑ c, ∫ q, term c q ∂μ :=
      integral_finsetSum Finset.univ (fun c _ => hterm c)
    _ = ∑ c, μ.real (cell classOf c) * value c := by
      apply Finset.sum_congr rfl
      intro c _
      simpa only [term, smul_eq_mul] using
        (integral_indicator_const (μ := μ) (value c) (measurableCell c))

omit [Fintype C] in
/-- The quotient integration identity on a level coset converts a transporter
count into the mass of the associated class. The count has one stabilizer's
worth of elements on that class and vanishes off it. -/
theorem cell_mass_eq_levelVolume_div_stabilizer (μ : Measure Q)
    (classOf : Q → C) (c : C) (measurableCell : MeasurableSet (cell classOf c))
    (count : Q → ℝ) (stabilizerOrder : ℕ) (horder : stabilizerOrder ≠ 0)
    (levelVolume : ℝ)
    (hcount : count = (cell classOf c).indicator (fun _ => (stabilizerOrder : ℝ)))
    (hquotient : (∫ q, count q ∂μ) = levelVolume) :
    μ.real (cell classOf c) = levelVolume / (stabilizerOrder : ℝ) := by
  have horderReal : (stabilizerOrder : ℝ) ≠ 0 := by exact_mod_cast horder
  apply (eq_div_iff horderReal).2
  rw [hcount, integral_indicator_const _ measurableCell, smul_eq_mul] at hquotient
  exact hquotient

/-- If the rational stabilizers are trivial, the common mass of each class is
the reciprocal of the number of marked classes. This uses the total mass one
of the quotient, with no global norm-fibre evaluation as an input. -/
theorem common_mass_eq_inv_card (μ : Measure Q) [IsProbabilityMeasure μ]
    [Nonempty C] (classOf : Q → C)
    (measurableCell : ∀ c, MeasurableSet (cell classOf c))
    (mass : ℝ) (hmass : ∀ c, μ.real (cell classOf c) = mass) :
    mass = (Fintype.card C : ℝ)⁻¹ := by
  have hcardNat : Fintype.card C ≠ 0 := Nat.ne_of_gt Fintype.card_pos
  have hcard : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast hcardNat
  have htotal : (∫ _ : Q, (1 : ℝ) ∂μ) = 1 := by
    simp [integral_const, Measure.real, measure_univ]
  have hweighted := integral_eq_weighted_sum μ classOf measurableCell
    (fun _ => 1) (fun _ => 1) (fun _ => rfl)
  rw [htotal] at hweighted
  have hnormal : 1 = (Fintype.card C : ℝ) * mass := by
    simpa only [hmass, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      using hweighted
  rw [← one_div]
  apply (eq_div_iff hcard).2
  simpa only [mul_comm] using hnormal.symm

/-- Multiplying the probability-Haar average by the number of marked classes
recovers the unweighted sum over the chosen class representatives. -/
theorem sum_eq_card_mul_integral (μ : Measure Q) [IsProbabilityMeasure μ]
    [Nonempty C] (classOf : Q → C)
    (measurableCell : ∀ c, MeasurableSet (cell classOf c))
    (count : C → Q → ℝ) (levelVolume : ℝ)
    (hcount : ∀ c, count c = (cell classOf c).indicator (fun _ => (1 : ℝ)))
    (hquotient : ∀ c, (∫ q, count c q ∂μ) = levelVolume)
    (value : C → ℝ) (f : Q → ℝ) (hvalue : ∀ q, f q = value (classOf q)) :
    (∑ c, value c) = (Fintype.card C : ℝ) * (∫ q, f q ∂μ) := by
  have hmass (c : C) : μ.real (cell classOf c) = levelVolume := by
    simpa using cell_mass_eq_levelVolume_div_stabilizer μ classOf c
      (measurableCell c) (count c) 1 (by decide) levelVolume
      (by simpa using hcount c) (hquotient c)
  have hnorm := common_mass_eq_inv_card μ classOf measurableCell levelVolume hmass
  have hcardNat : Fintype.card C ≠ 0 := Nat.ne_of_gt Fintype.card_pos
  have hcard : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast hcardNat
  rw [integral_eq_weighted_sum μ classOf measurableCell value f hvalue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [hmass c, hnorm, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

end Liu.MarkedClassAverage

#print axioms Liu.MarkedClassAverage.transporterEquiv
#print axioms Liu.MarkedClassAverage.nonempty_transporter_iff
#print axioms Liu.MarkedClassAverage.cell_mass_eq_levelVolume_div_stabilizer
#print axioms Liu.MarkedClassAverage.sum_eq_card_mul_integral
