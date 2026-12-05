import MarkedResidueLift
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Group.Measure

/-! The digit count determines the entire normalized chart pushforward.
The inputs to the measure calculation are measurability of the digit boxes
and equality of their masses at each depth, as for additive Haar measure. -/

open Function Set MeasureTheory
open scoped BigOperators ENNReal

namespace LiuMarkedFibre

section Cylinders

variable {R ι : Type*} [CommRing R]

/-- The congruence cylinder modulo the `j`th power of `π`. -/
def digitCylinder (π : R) (j : ℕ) (β : R) : Set R := {z | π ^ j ∣ z - β}

/-- The simultaneous congruence cylinder in every source coordinate. -/
def digitBox (π : R) (j : ℕ) (u : ι → R) : Set (ι → R) :=
  {z | ∀ i, z i ∈ digitCylinder π j (u i)}

theorem digitBox_zero (π : R) (u : ι → R) : digitBox π 0 u = univ := by
  ext z
  simp [digitBox, digitCylinder]

private theorem dvd_sub_congr {m x y β : R} (h : m ∣ x - y) :
    m ∣ x - β ↔ m ∣ y - β := by
  constructor
  · intro hx
    convert dvd_sub hx h using 1
    ring
  · intro hy
    convert dvd_add h hy using 1
    ring

variable {K : Type*} [Field K] [IsDomain R]

/-- A digit vector selects the centre of one child of its parent box. -/
def digitCentre (π : R) (j : ℕ) (lift : K → R) (u : ι → R) (d : ι → K) : ι → R :=
  fun i => u i + π ^ j * lift (d i)

private theorem mem_digitBox_iff (ρ : R →+* K) (π : R) (hπ : π ≠ 0)
    (hker : ∀ z, ρ z = 0 ↔ π ∣ z) (lift : K → R) (hlift : ∀ d, ρ (lift d) = d)
    (j : ℕ) (u w : ι → R) (d : ι → K) :
    (fun i => u i + π ^ j * w i) ∈ digitBox π (j + 1) (digitCentre π j lift u d) ↔
      ∀ i, ρ (w i) = d i := by
  change (∀ i, π ^ (j + 1) ∣ (u i + π ^ j * w i) - (u i + π ^ j * lift (d i))) ↔ _
  apply forall_congr'
  intro i
  rw [show (u i + π ^ j * w i) - (u i + π ^ j * lift (d i)) =
    π ^ j * (w i - lift (d i)) by ring, pow_succ]
  constructor
  · rintro ⟨r, hr⟩
    rw [mul_assoc] at hr
    have hz := (hker _).mpr ⟨r, mul_left_cancel₀ (pow_ne_zero j hπ) hr⟩
    rwa [map_sub, hlift, sub_eq_zero] at hz
  · intro h
    obtain ⟨r, hr⟩ := (hker (w i - lift (d i))).mp (by rw [map_sub, hlift, h, sub_self])
    exact ⟨r, by rw [hr, mul_assoc]⟩

omit [Field K] [IsDomain R] in
private theorem mem_digitBox_parent (π : R) (lift : K → R) (j : ℕ)
    {u z : ι → R} {d : ι → K}
    (hz : z ∈ digitBox π (j + 1) (digitCentre π j lift u d)) : z ∈ digitBox π j u := by
  intro i
  have hi : π ^ j ∣ z i - digitCentre π j lift u d i :=
    (show π ^ j ∣ π ^ (j + 1) from ⟨π, pow_succ _ _⟩).trans (hz i)
  exact (dvd_sub_congr hi).mpr ⟨lift (d i), by simp [digitCentre]⟩

/-- The digit vectors index the disjoint partition of a parent into its children. -/
theorem digitBox_partition (ρ : R →+* K) (π : R) (hπ : π ≠ 0)
    (hker : ∀ z, ρ z = 0 ↔ π ∣ z) (lift : K → R) (hlift : ∀ d, ρ (lift d) = d)
    (j : ℕ) (u : ι → R) :
    (⋃ d : ι → K, digitBox π (j + 1) (digitCentre π j lift u d)) = digitBox π j u ∧
      Pairwise (Disjoint on fun d : ι → K => digitBox π (j + 1) (digitCentre π j lift u d)) := by
  classical
  have hwrite (z : ι → R) (hz : z ∈ digitBox π j u) :
      ∃ w : ι → R, z = fun i => u i + π ^ j * w i := by
    have h (i : ι) : ∃ w : R, z i - u i = π ^ j * w := hz i
    choose w hw using h
    exact ⟨w, funext (fun i => sub_eq_iff_eq_add'.mp (hw i))⟩
  constructor
  · ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨d, hz⟩
      exact mem_digitBox_parent π lift j hz
    · intro hz
      obtain ⟨w, rfl⟩ := hwrite z hz
      exact ⟨fun i => ρ (w i), (mem_digitBox_iff ρ π hπ hker lift hlift j u w _).mpr (fun _ => rfl)⟩
  · intro d e hde
    refine Set.disjoint_left.mpr fun z hd he => hde ?_
    obtain ⟨w, rfl⟩ := hwrite z (mem_digitBox_parent π lift j hd)
    have h₁ := (mem_digitBox_iff ρ π hπ hker lift hlift j u w d).mp hd
    have h₂ := (mem_digitBox_iff ρ π hπ hker lift hlift j u w e).mp he
    exact funext (fun i => (h₁ i).symm.trans (h₂ i))

end Cylinders

section Iteration

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R]
  [Field K] [Fintype K] [DecidableEq K] [MeasurableSpace (ι → R)]

omit [DecidableEq ι] [IsDomain R] [MeasurableSpace (ι → R)] in
private theorem chart_mem_cylinder (Q : (ι → R) → R) (A : (ι → R) → ι → R)
    (hexp : ∀ (x u : ι → R) (m : R),
      Q (fun i => x i + m * u i) = Q x + m * linearPart (A x) u + m ^ 2 * Q u)
    (π : R) (s j : ℕ) (a u z : ι → R) (β : R) (hz : z ∈ digitBox π j u) :
    chart Q a π s z ∈ digitCylinder π j β ↔ chart Q a π s u ∈ digitCylinder π j β := by
  classical
  have h (i : ι) : ∃ w : R, z i - u i = π ^ j * w := hz i
  choose w hw using h
  have he : z = fun i => u i + π ^ j * w i :=
    funext (fun i => sub_eq_iff_eq_add'.mp (hw i))
  have hd : π ^ j ∣ chart Q a π s z - chart Q a π s u := by
    obtain ⟨t, ht⟩ := chart_digit_linear Q A hexp π s j a u w
    refine ⟨linearPart a w + π * t, ?_⟩
    rw [he, ht, pow_succ]
    ring
  exact dvd_sub_congr hd

omit [IsDomain R] in
private theorem digitCylinder_refines (π : R) (j n : ℕ) (β : R) :
    digitCylinder π (j + n) β ⊆ digitCylinder π j β := by
  intro z hz
  exact (show π ^ j ∣ π ^ (j + n) from ⟨π ^ n, pow_add _ _ _⟩).trans hz

private theorem measure_iUnion_const {X D : Type*} [MeasurableSpace X] [Fintype D]
    (μ : Measure X) (U : D → Set X) (hdis : Pairwise (Disjoint on U))
    (hmeas : ∀ d, MeasurableSet (U d)) (m : ℝ≥0∞) (hm : ∀ d, μ (U d) = m) :
    μ (⋃ d, U d) = (Fintype.card D : ℝ≥0∞) * m := by
  rw [measure_iUnion hdis hmeas, tsum_fintype]
  simp [hm, nsmul_eq_mul]

/-- At every depth, a prescribed value cylinder occupies exactly `q⁻ⁿ` of
any compatible parent box. The formula uses the local Haar input of equal
mass of coordinate boxes with equal depth. -/
theorem measure_chart_cylinder_in_box (Q : (ι → R) → R) (A : (ι → R) → ι → R)
    (hexp : ∀ (x u : ι → R) (m : R),
      Q (fun i => x i + m * u i) = Q x + m * linearPart (A x) u + m ^ 2 * Q u)
    (ρ : R →+* K) (π : R) (hπ : π ≠ 0) (hker : ∀ z, ρ z = 0 ↔ π ∣ z)
    (lift : K → R) (hlift : ∀ d, ρ (lift d) = d)
    (s : ℕ) (a : ι → R) (i : ι) (hi : ρ (a i) ≠ 0)
    (μ : Measure (ι → R)) (hbox : ∀ j (u : ι → R), MeasurableSet (digitBox π j u))
    (hpre : ∀ j β, MeasurableSet (chart Q a π s ⁻¹' digitCylinder π j β))
    (hmass : ∀ j u v, μ (digitBox π j u) = μ (digitBox π j v))
    (n j : ℕ) (u : ι → R) (β : R) (hβ : chart Q a π s u ∈ digitCylinder π j β) :
    μ (digitBox π j u ∩ chart Q a π s ⁻¹' digitCylinder π (j + n) β) =
      ((Fintype.card K : ℝ≥0∞)⁻¹) ^ n * μ (digitBox π j u) := by
  classical
  let q : ℝ≥0∞ := Fintype.card K
  let f := chart Q a π s
  change μ (digitBox π j u ∩ f ⁻¹' digitCylinder π (j + n) β) = q⁻¹ ^ n * μ (digitBox π j u)
  induction n generalizing j u with
  | zero =>
    have he : digitBox π j u ∩ f ⁻¹' digitCylinder π (j + 0) β = digitBox π j u :=
      Set.inter_eq_left.mpr (fun z hz => (chart_mem_cylinder Q A hexp π s j a u z β hz).mpr hβ)
    rw [he, pow_zero, one_mul]
  | succ n ih =>
    let centre := digitCentre π j lift u
    let D := {d : ι → K // f (centre d) ∈ digitCylinder π (j + 1) β}
    let U (d : ι → K) := digitBox π (j + 1) (centre d)
    let V (d : D) := U d.1 ∩ f ⁻¹' digitCylinder π ((j + 1) + n) β
    have part := digitBox_partition ρ π hπ hker lift hlift j u
    have he : digitBox π j u ∩ f ⁻¹' digitCylinder π (j + (n + 1)) β = ⋃ d : D, V d := by
      ext z
      rw [show j + (n + 1) = (j + 1) + n by omega, mem_inter_iff, mem_iUnion, ← part.1]
      rw [mem_iUnion]
      constructor
      · rintro ⟨⟨d, hd⟩, hz⟩
        have hc := (chart_mem_cylinder Q A hexp π s (j + 1) a (centre d) z β hd).mp
          (digitCylinder_refines π (j + 1) n β hz)
        exact ⟨⟨d, hc⟩, hd, hz⟩
      · rintro ⟨d, hd, hz⟩
        exact ⟨⟨d.1, hd⟩, hz⟩
    have hmeas (d : D) : MeasurableSet (V d) := (hbox _ _).inter (hpre _ _)
    have hdis : Pairwise (Disjoint on V) := by
      intro d e hde
      exact (part.2 (fun h => hde (Subtype.ext h))).mono inter_subset_left inter_subset_left
    have hV (d : D) : μ (V d) = q⁻¹ ^ n * μ (digitBox π (j + 1) (0 : ι → R)) := by
      calc
        μ (V d) = q⁻¹ ^ n * μ (U d.1) := ih (j + 1) (centre d.1) d.2
        _ = _ := by rw [hmass (j + 1) (centre d.1) 0]
    have hparent : μ (digitBox π j u) =
        (Fintype.card (ι → K) : ℝ≥0∞) * μ (digitBox π (j + 1) (0 : ι → R)) := by
      rw [← part.1]
      exact measure_iUnion_const μ U part.2 (fun d => hbox _ _) _ (fun d => hmass _ _ _)
    have hb' : π ^ j ∣ β - f u := by
      rw [← neg_sub]
      exact dvd_neg.mpr hβ
    obtain ⟨b, hb⟩ := hb'
    have hβ' : β = f u + π ^ j * b := sub_eq_iff_eq_add'.mp hb
    have hc : Fintype.card K * Fintype.card D = Fintype.card (ι → K) := by
      rw [Fintype.card_fun, ← Nat.card_eq_fintype_card (α := D)]
      exact card_chart_lift_digits Q A hexp ρ π hπ hker lift hlift s j a u i hi β b hβ'
    have hc' : q * (Fintype.card D : ℝ≥0∞) = (Fintype.card (ι → K) : ℝ≥0∞) := by
      dsimp [q]
      exact_mod_cast hc
    have hq0 : q ≠ 0 := by simp [q, Fintype.card_ne_zero]
    have hqtop : q ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [he, measure_iUnion_const μ V hdis hmeas _ hV, hparent, ← hc', pow_succ]
    rw [show q⁻¹ ^ n * q⁻¹ * (q * (Fintype.card D : ℝ≥0∞) *
      μ (digitBox π (j + 1) (0 : ι → R))) = q⁻¹ ^ n * (q⁻¹ * q) *
      ((Fintype.card D : ℝ≥0∞) * μ (digitBox π (j + 1) (0 : ι → R))) by ac_rfl]
    rw [ENNReal.inv_mul_cancel hq0 hqtop, mul_one]
    ac_rfl

end Iteration

section Pushforward

variable {R ι : Type*} [CommRing R]

theorem digitCylinder_zero (π β : R) : digitCylinder π 0 β = univ := by
  ext z
  simp [digitCylinder]

private theorem digitCylinder_eq_of_mem (π : R) (j : ℕ) {x β : R}
    (hx : x ∈ digitCylinder π j β) : digitCylinder π j x = digitCylinder π j β := by
  ext z
  change π ^ j ∣ z - x ↔ π ^ j ∣ z - β
  have he : z - β - (z - x) = x - β := by ring
  have hd : π ^ j ∣ z - β - (z - x) := by rw [he]; exact hx
  simpa only [sub_zero] using (dvd_sub_congr (β := 0) hd).symm

/-- The residue cylinders are a π-system, since intersecting cylinders are nested. -/
theorem isPiSystem_digitCylinder (π : R) :
    IsPiSystem (Set.range (fun p : ℕ × R => digitCylinder π p.1 p.2)) := by
  rintro _ ⟨⟨j, x⟩, rfl⟩ _ ⟨⟨n, y⟩, rfl⟩ ⟨z, hz₁, hz₂⟩
  change z ∈ digitCylinder π j x at hz₁
  change z ∈ digitCylinder π n y at hz₂
  change digitCylinder π j x ∩ digitCylinder π n y ∈ _
  rw [← digitCylinder_eq_of_mem π j hz₁, ← digitCylinder_eq_of_mem π n hz₂]
  rcases le_total j n with h | h
  · have hsub : digitCylinder π n z ⊆ digitCylinder π j z := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact digitCylinder_refines π j k z
    exact ⟨(n, z), (Set.inter_eq_right.mpr hsub).symm⟩
  · have hsub : digitCylinder π j z ⊆ digitCylinder π n z := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact digitCylinder_refines π n k z
    exact ⟨(j, z), (Set.inter_eq_left.mpr hsub).symm⟩

section Mass

variable [MeasurableSpace R] [MeasurableSpace (ι → R)]

omit [MeasurableSpace R] in
/-- A measurable additive-invariant measure gives the same mass to all boxes
at the same depth. -/
theorem measure_digitBox_eq (π : R) (μ : Measure (ι → R)) [MeasurableAdd (ι → R)]
    [μ.IsAddLeftInvariant] (j : ℕ) (u v : ι → R) (hv : MeasurableSet (digitBox π j v)) :
    μ (digitBox π j u) = μ (digitBox π j v) := by
  have he : (fun z : ι → R => (v - u) + z) ⁻¹' digitBox π j v = digitBox π j u := by
    ext z
    change (∀ i, π ^ j ∣ (v i - u i + z i) - v i) ↔ (∀ i, π ^ j ∣ z i - u i)
    exact forall_congr' (fun i => by rw [show (v i - u i + z i) - v i = z i - u i by ring])
  rw [← he]
  exact (forall_measure_preimage_add_iff μ).mpr inferInstance _ _ hv

omit [MeasurableSpace (ι → R)] in
private theorem measure_digitCylinder_eq (π : R) (ν : Measure R) [MeasurableAdd R]
    [ν.IsAddLeftInvariant] (j : ℕ) (x y : R) (hy : MeasurableSet (digitCylinder π j y)) :
    ν (digitCylinder π j x) = ν (digitCylinder π j y) := by
  have he : (fun z : R => (y - x) + z) ⁻¹' digitCylinder π j y = digitCylinder π j x := by
    ext z
    change π ^ j ∣ (y - x + z) - y ↔ π ^ j ∣ z - x
    rw [show (y - x + z) - y = z - x by ring]
  rw [← he]
  exact (forall_measure_preimage_add_iff ν).mpr inferInstance _ _ hy

variable {K : Type*} [Field K] [Fintype K] [IsDomain R]

omit [MeasurableSpace (ι → R)] in
/-- The one-dimensional additive-invariant measure has mass `q⁻ⁿ` times
its total mass on every cylinder of depth `n`. -/
theorem measure_digitCylinder_eq_pow (ρ : R →+* K) (π : R) (hπ : π ≠ 0)
    (hker : ∀ z, ρ z = 0 ↔ π ∣ z) (lift : K → R) (hlift : ∀ d, ρ (lift d) = d)
    (ν : Measure R) [MeasurableAdd R] [ν.IsAddLeftInvariant]
    (hcyl : ∀ j β, MeasurableSet (digitCylinder π j β)) (n : ℕ) (β : R) :
    ν (digitCylinder π n β) = ((Fintype.card K : ℝ≥0∞)⁻¹) ^ n * ν univ := by
  classical
  let q : ℝ≥0∞ := Fintype.card K
  change _ = q⁻¹ ^ n * _
  induction n generalizing β with
  | zero => rw [digitCylinder_zero, pow_zero, one_mul]
  | succ n ih =>
    let C (d : Unit → K) := digitCylinder π (n + 1) (β + π ^ n * lift (d ()))
    let diag (z : R) : Unit → R := fun _ => z
    have hpre (d : Unit → K) :
        diag ⁻¹' digitBox π (n + 1) (digitCentre π n lift (diag β) d) = C d := by
      ext z
      change (∀ i : Unit, π ^ (n + 1) ∣ z - (β + π ^ n * lift (d i))) ↔
        π ^ (n + 1) ∣ z - (β + π ^ n * lift (d ()))
      exact ⟨fun h => h (), fun h i => by cases i; exact h⟩
    have hbase : diag ⁻¹' digitBox π n (diag β) = digitCylinder π n β := by
      ext z
      change (∀ _ : Unit, π ^ n ∣ z - β) ↔ π ^ n ∣ z - β
      exact ⟨fun h => h (), fun h _ => h⟩
    have part := digitBox_partition ρ π hπ hker lift hlift n (diag β)
    have hu : (⋃ d, C d) = digitCylinder π n β := by
      simp_rw [← hpre, ← preimage_iUnion, part.1, hbase]
    have hd : Pairwise (Disjoint on C) := by
      intro d e hde
      rw [Function.onFun, ← hpre d, ← hpre e]
      exact (part.2 hde).preimage diag
    have hcm : ∀ d, ν (C d) = ν (digitCylinder π (n + 1) β) :=
      fun _ => measure_digitCylinder_eq π ν _ _ _ (hcyl _ _)
    have he : ν (digitCylinder π n β) = q * ν (digitCylinder π (n + 1) β) := by
      rw [← hu, measure_iUnion_const ν C hd (fun _ => hcyl _ _) _ hcm]
      simp [q]
    have hq0 : q ≠ 0 := by simp [q, Fintype.card_ne_zero]
    have hqtop : q ≠ ⊤ := ENNReal.natCast_ne_top _
    have hcancel : q⁻¹ * ν (digitCylinder π n β) = ν (digitCylinder π (n + 1) β) := by
      rw [he, ← mul_assoc, ENNReal.inv_mul_cancel hq0 hqtop, one_mul]
    rw [← hcancel, ih, pow_succ]
    ac_rfl

variable [Fintype ι] [DecidableEq ι] [DecidableEq K]

/-- A normalized chart with a nonzero residue pivot pushes additive-invariant
measure to additive-invariant measure with the same total mass. The target
σ-algebra must be generated by its residue cylinders. -/
theorem map_chart_eq_of_digitCylinders (Q : (ι → R) → R) (A : (ι → R) → ι → R)
    (hexp : ∀ (x u : ι → R) (m : R),
      Q (fun i => x i + m * u i) = Q x + m * linearPart (A x) u + m ^ 2 * Q u)
    (ρ : R →+* K) (π : R) (hπ : π ≠ 0) (hker : ∀ z, ρ z = 0 ↔ π ∣ z)
    (lift : K → R) (hlift : ∀ d, ρ (lift d) = d)
    (s : ℕ) (a : ι → R) (i : ι) (hi : ρ (a i) ≠ 0)
    [MeasurableAdd (ι → R)] [MeasurableAdd R]
    (μ : Measure (ι → R)) [μ.IsAddLeftInvariant] (ν : Measure R) [ν.IsAddLeftInvariant]
    (hbox : ∀ j (u : ι → R), MeasurableSet (digitBox π j u))
    (hf : Measurable (chart Q a π s))
    (hgen : ‹MeasurableSpace R› = MeasurableSpace.generateFrom
      (Set.range (fun p : ℕ × R => digitCylinder π p.1 p.2)))
    (hfin : μ univ ≠ ⊤) (htotal : μ univ = ν univ) :
    Measure.map (chart Q a π s) μ = ν := by
  have hcyl (j : ℕ) (β : R) : MeasurableSet (digitCylinder π j β) := by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom ⟨(j, β), rfl⟩
  have hcover : (⋃ _ : ℕ, (univ : Set R)) = univ := by
    ext z
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨0, mem_univ _⟩⟩
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ : ℕ => univ) hgen
    (isPiSystem_digitCylinder π) hcover (fun _ => ⟨(0, 0), digitCylinder_zero _ _⟩)
    (fun _ => by rwa [Measure.map_apply hf MeasurableSet.univ, preimage_univ]) ?_
  rintro _ ⟨⟨n, β⟩, rfl⟩
  rw [Measure.map_apply hf (hcyl _ _), measure_digitCylinder_eq_pow ρ π hπ hker lift hlift ν hcyl,
    ← htotal]
  have h := measure_chart_cylinder_in_box Q A hexp ρ π hπ hker lift hlift s a i hi μ hbox
    (fun j β => hf (hcyl j β)) (fun j u v => measure_digitBox_eq π μ j u v (hbox j v))
    n 0 0 β (by simp [digitCylinder_zero])
  simpa only [zero_add, digitBox_zero, univ_inter] using h

end Mass

end Pushforward

end LiuMarkedFibre
