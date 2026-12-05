import SplitNormGauge

/-! Null coordinate hyperplanes for the weighted norm measures in a split local model. -/

open MeasureTheory MeasureTheory.Measure Function Set
open scoped BigOperators ENNReal

namespace Liu.SplitPivotNull

variable {K : Type*} [NontriviallyNormedField K]

abbrev Point (K : Type*) (m : ℕ) := (Fin m → K) × (Fin m → K)

abbrev Parameter (K : Type*) (n : ℕ) := (Fin (n + 1) → K) × (Fin n → K)

/-- Split coordinates for the Hermitian norm after putting the second field component
in the basis dual to the first component. -/
def pairing {m : ℕ} (z : Point K m) : K := ∑ j, z.1 j * z.2 j

/-- The contribution of the one marked hyperbolic pair is `t₁s₂ + s₁t₂`.
The two bad components of `t` are respectively a vector and a covector coordinate. -/
theorem marked_pairing (t s : K × K) :
    pairing ((![t.1, s.1] : Fin 2 → K), (![s.2, t.2] : Fin 2 → K)) =
      t.1 * s.2 + s.1 * t.2 := by
  simp [pairing, Fin.sum_univ_two]

/-- Norm contribution from the covector coordinates that are left free. -/
def remainder {n : ℕ} (i : Fin (n + 1)) (p : Parameter K n) : K :=
  ∑ j, p.1 (i.succAbove j) * p.2 j

/-- Insert the solution for the omitted covector entry. Its measure is carried by
parameters for which `p.1 i ≠ 0`. -/
def solveY {n : ℕ} (i : Fin (n + 1)) (β : K) (p : Parameter K n) : Point K (n + 1) :=
  (p.1, i.insertNth ((β - remainder i p) / p.1 i) p.2)

theorem pairing_solveY {n : ℕ} (i : Fin (n + 1)) (β : K) (p : Parameter K n)
    (hp : p.1 i ≠ 0) : pairing (solveY i β p) = β := by
  unfold pairing
  rw [← Fin.add_sum_removeNth i]
  simp only [solveY, Fin.insertNth_apply_same, Fin.removeNth, Fin.insertNth_apply_succAbove]
  change p.1 i * ((β - remainder i p) / p.1 i) + remainder i p = β
  rw [mul_comm (p.1 i), div_mul_cancel₀ _ hp, sub_add_cancel]

theorem solveY_recover {n : ℕ} (i : Fin (n + 1)) (β : K) (z : Point K (n + 1))
    (hi : z.1 i ≠ 0) (hβ : pairing z = β) :
    solveY i β (z.1, i.removeNth z.2) = z := by
  have hvalue : (β - remainder i (z.1, i.removeNth z.2)) / z.1 i = z.2 i := by
    unfold pairing at hβ
    rw [← Fin.add_sum_removeNth i] at hβ
    change z.1 i * z.2 i + remainder i (z.1, i.removeNth z.2) = β at hβ
    rw [← hβ, add_sub_cancel_right, mul_comm, mul_div_cancel_right₀ _ hi]
  simp [solveY, hvalue]

/-- The `x_i ≠ 0` charts cover every nonzero norm fibre. -/
theorem exists_y_pivot_of_pairing_ne_zero {m : ℕ} (z : Point K m) (hz : pairing z ≠ 0) :
    ∃ i, z.1 i ≠ 0 := by
  contrapose! hz
  simp [pairing, hz]

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

private theorem measurable_remainder {n : ℕ} (i : Fin (n + 1)) :
    Measurable (remainder i : Parameter K n → K) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_pi_apply _).comp measurable_fst).mul
    ((measurable_pi_apply _).comp measurable_snd)

theorem measurable_solveY {n : ℕ} (i : Fin (n + 1)) (β : K) :
    Measurable (solveY i β : Parameter K n → Point K (n + 1)) := by
  refine measurable_fst.prodMk <| measurable_pi_iff.2 <| i.forall_iff_succAbove.2 ⟨?_, ?_⟩
  · simp only [Fin.insertNth_apply_same]
    exact (measurable_const.sub (measurable_remainder i)).div
      ((measurable_pi_apply i).comp measurable_fst)
  · intro j
    simp only [Fin.insertNth_apply_succAbove]
    exact (measurable_pi_apply j).comp measurable_snd

variable [LocallyCompactSpace K] (μ : Measure K)

/-- The independent additive Haar measures on the vector and the free covector. -/
noncomputable def parameterHaar (n : ℕ) : Measure (Parameter K n) :=
  (Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)

/-- The inverse multiplication modulus is the quotient Haar weight for the solved
coordinate, as in `Liu.FloorHaar.splitFibreGauge`. -/
noncomputable def gaugeY {n : ℕ} (i : Fin (n + 1)) (β : K) : Measure (Point K (n + 1)) := by
  classical
  exact Measure.map (solveY i β) <|
    ((parameterHaar μ n).restrict {p | p.1 i ≠ 0}).withDensity fun p =>
      if hp : p.1 i ≠ 0 then (distribHaarChar K (Units.mk0 (p.1 i) hp)⁻¹ : ℝ≥0∞) else 0

theorem gaugeY_off_chart {n : ℕ} (i : Fin (n + 1)) (β : K) :
    gaugeY μ i β {z | z.1 i = 0 ∨ pairing z ≠ β} = 0 := by
  have hx : Measurable (fun z : Point K (n + 1) => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hQ : Measurable (pairing : Point K (n + 1) → K) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    exact ((measurable_pi_apply _).comp measurable_fst).mul
      ((measurable_pi_apply _).comp measurable_snd)
  have hE : MeasurableSet {z : Point K (n + 1) | z.1 i = 0 ∨ pairing z ≠ β} :=
    (hx (measurableSet_singleton 0)).union (hQ (measurableSet_singleton β)).compl
  rw [gaugeY, Measure.map_apply (measurable_solveY i β) hE]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply ((measurable_solveY i β) hE)]
  have hpre : solveY i β ⁻¹' {z | z.1 i = 0 ∨ pairing z ≠ β} ∩
      {p | p.1 i ≠ 0} = ∅ := by
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨h, hp⟩
    rcases h with h | h
    · exact hp h
    · exact h (pairing_solveY i β p hp)
  rw [hpre, measure_empty]

private theorem gaugeY_null_of_parameter_null {n : ℕ} (i : Fin (n + 1)) (β : K)
    {E : Set (Point K (n + 1))} (hE : MeasurableSet E)
    (h : parameterHaar μ n (solveY i β ⁻¹' E) = 0) : gaugeY μ i β E = 0 := by
  rw [gaugeY, Measure.map_apply (measurable_solveY i β) hE]
  apply withDensity_absolutelyContinuous
  exact restrict_le_self.absolutelyContinuous h

variable [μ.IsAddHaarMeasure] [SigmaFinite μ]

theorem gaugeY_x_eq_zero {n : ℕ} (i j : Fin (n + 1)) (β : K) :
    gaugeY μ i β {z | z.1 j = 0} = 0 := by
  refine gaugeY_null_of_parameter_null μ i β ((measurable_pi_apply j).comp measurable_fst
    (measurableSet_singleton 0)) ?_
  have hpre : solveY i β ⁻¹' {z | z.1 j = 0} =
      ((fun x : Fin (n + 1) → K => x j) ⁻¹' {(0 : K)}) ×ˢ (univ : Set (Fin n → K)) := by
    ext p
    simp [solveY]
  rw [hpre, parameterHaar, Measure.prod_prod,
    Measure.pi_eval_preimage_null _ (measure_singleton (0 : K)), zero_mul]

theorem gaugeY_free_y_eq_zero {n : ℕ} (i : Fin (n + 1)) (j : Fin n) (β : K) :
    gaugeY μ i β {z | z.2 (i.succAbove j) = 0} = 0 := by
  refine gaugeY_null_of_parameter_null μ i β ((measurable_pi_apply (i.succAbove j)).comp
    measurable_snd (measurableSet_singleton 0)) ?_
  have hpre : solveY i β ⁻¹' {z | z.2 (i.succAbove j) = 0} =
      (univ : Set (Fin (n + 1) → K)) ×ˢ ((fun y : Fin n → K => y j) ⁻¹' {(0 : K)}) := by
    ext p
    simp [solveY]
  rw [hpre, parameterHaar, Measure.prod_prod,
    Measure.pi_eval_preimage_null _ (measure_singleton (0 : K)), mul_zero]

/-- One nonzero coefficient makes a linear level set null for finite-product Haar. -/
private theorem linear_section_null {n : ℕ} (a : Fin (n + 1) → K) (j : Fin (n + 1))
    (ha : a j ≠ 0) (β : K) :
    (Measure.pi fun _ : Fin (n + 1) => μ) {y | (∑ k, a k * y k) = β} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => K) j
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) j
  let D : Set (K × (Fin n → K)) :=
    {p | a j * p.1 + ∑ k, a (j.succAbove k) * p.2 k = β}
  have hD : MeasurableSet D := by
    have hsum : Measurable (fun p : K × (Fin n → K) => ∑ k, a (j.succAbove k) * p.2 k) :=
      Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).comp measurable_snd).const_mul _
    exact ((measurable_fst.const_mul (a j)).add hsum) (measurableSet_singleton β)
  have hpre : {y : Fin (n + 1) → K | (∑ k, a k * y k) = β} = e ⁻¹' D := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, D, e]
    rw [← Fin.add_sum_removeNth j]
    rfl
  rw [hpre, he.measure_preimage_equiv D, Measure.prod_apply_symm hD]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards with y
  have hslice : (fun x => (x, y)) ⁻¹' D =
      {(β - ∑ k, a (j.succAbove k) * y k) / a j} := by
    ext x
    simp only [D, mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    rw [eq_div_iff ha, mul_comm x, eq_sub_iff_add_eq]
  rw [hslice, measure_singleton]
  rfl

/-- There is a second vector coordinate when `m ≥ 2`. Outside the null set where
it vanishes, the equation imposing a vanishing solved covector entry is another
affine equation in the free covector coordinates. This also holds at norm zero. -/
theorem gaugeY_solved_y_eq_zero {n : ℕ} (i : Fin (n + 2)) (β : K) :
    gaugeY μ i β {z | z.2 i = 0} = 0 := by
  refine gaugeY_null_of_parameter_null μ i β ((measurable_pi_apply i).comp measurable_snd
    (measurableSet_singleton 0)) ?_
  let E : Set (Parameter K (n + 1)) := {p | remainder i p = β}
  let A : Set (Fin (n + 2) → K) := {x | x i = 0 ∨ x (i.succAbove 0) = 0}
  have hA : (Measure.pi fun _ : Fin (n + 2) => μ) A = 0 := by
    change (Measure.pi fun _ : Fin (n + 2) => μ)
      (Function.eval i ⁻¹' {(0 : K)} ∪ Function.eval (i.succAbove 0) ⁻¹' {(0 : K)}) = 0
    exact measure_union_null (Measure.pi_eval_preimage_null _ (measure_singleton (0 : K)))
      (Measure.pi_eval_preimage_null _ (measure_singleton (0 : K)))
  have hE : MeasurableSet E := (measurable_remainder i) (measurableSet_singleton β)
  have hAae : ∀ᵐ x ∂(Measure.pi fun _ : Fin (n + 2) => μ), x ∉ A := by
    rw [ae_iff]
    simpa using hA
  have hEnull : parameterHaar μ (n + 1) E = 0 := by
    rw [parameterHaar, Measure.prod_apply hE]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hAae] with x hx
    exact linear_section_null μ (fun j => x (i.succAbove j)) 0
      (fun h => hx (Or.inr h)) β
  have hrectangle : parameterHaar μ (n + 1) (A ×ˢ (univ : Set (Fin (n + 1) → K))) = 0 := by
    rw [parameterHaar, Measure.prod_prod, hA, zero_mul]
  apply measure_mono_null _ (measure_union_null hrectangle hEnull)
  intro p hp
  by_cases h : p.1 i = 0
  · exact Or.inl ⟨Or.inl h, mem_univ _⟩
  · right
    change remainder i p = β
    have hsol : (β - remainder i p) / p.1 i = 0 := by
      simpa [solveY] using hp
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hsol).resolve_right h)).symm

theorem gaugeY_y_eq_zero {n : ℕ} (i j : Fin (n + 2)) (β : K) :
    gaugeY μ i β {z | z.2 j = 0} = 0 := by
  refine (Fin.forall_iff_succAbove (P := fun k => gaugeY μ i β {z | z.2 k = 0} = 0) i).2
    ⟨gaugeY_solved_y_eq_zero μ i β, ?_⟩ j
  exact fun k => gaugeY_free_y_eq_zero μ i k β

/-- The marked top pivot is invertible in the split algebra exactly off the union
of these two scalar coordinate zero sets. -/
theorem gaugeY_marked_pivot_null {n : ℕ} (i j k : Fin (n + 2)) (β : K) :
    gaugeY μ i β {z | z.1 j = 0 ∨ z.2 k = 0} = 0 :=
  measure_union_null (gaugeY_x_eq_zero μ i j β) (gaugeY_y_eq_zero μ i k β)

#print axioms gaugeY_marked_pivot_null
#print axioms exists_y_pivot_of_pairing_ne_zero

end Liu.SplitPivotNull
