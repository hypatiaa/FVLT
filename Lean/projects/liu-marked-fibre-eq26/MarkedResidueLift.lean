import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Local refinement after translating a quadratic test and dividing out
the common valuation of its derivative. -/

open scoped BigOperators

namespace LiuMarkedFibre

section Chart

variable {ι R : Type*} [Fintype ι] [CommRing R]

def linearPart (a x : ι → R) : R := ∑ i, a i * x i

/-- The integral quadratic norm after selecting base-field coordinates.
The matrix is allowed to be nondiagonal, including at residue characteristic
two. Its symmetrization is used in the derivative with no division by two. -/
def coordinateNorm (B : ι → ι → R) (x : ι → R) : R :=
  ∑ i, ∑ j, B i j * x i * x j

def coordinateDerivative (B : ι → ι → R) (x : ι → R) (i : ι) : R :=
  ∑ j, (B i j + B j i) * x j

theorem coordinateNorm_expansion (B : ι → ι → R) (x d : ι → R) (m : R) :
    coordinateNorm B (fun i => x i + m * d i) =
      coordinateNorm B x + m * linearPart (coordinateDerivative B x) d +
        m ^ 2 * coordinateNorm B d := by
  have hswap : (∑ i, ∑ j, B i j * x i * d j) = ∑ i, ∑ j, B j i * x j * d i :=
    Finset.sum_comm
  have hlinear : linearPart (coordinateDerivative B x) d =
      (∑ i, ∑ j, B i j * x i * d j) + ∑ i, ∑ j, B i j * d i * x j := by
    rw [hswap]
    simp only [linearPart, coordinateDerivative, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hlinear]
  simp only [coordinateNorm, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def chart (Q : (ι → R) → R) (a : ι → R) (π : R) (s : ℕ) (u : ι → R) : R :=
  linearPart a u + π ^ (s + 1) * Q u

/-- Divide out the common derivative valuation on a small translated box. -/
theorem translated_quadratic_chart (Q : (ι → R) → R) (A : (ι → R) → ι → R)
    (hexp : ∀ (x u : ι → R) (m : R),
      Q (fun i => x i + m * u i) = Q x + m * linearPart (A x) u + m ^ 2 * Q u)
    (π : R) (v s : ℕ) (x a u : ι → R) (ha : ∀ i, A x i = π ^ v * a i) :
    Q (fun i => x i + π ^ (v + (s + 1)) * u i) - Q x =
      π ^ ((v + (s + 1)) + v) * chart Q a π s u := by
  have hlinear : linearPart (A x) u = π ^ v * linearPart a u := by
    simp only [linearPart, ha, Finset.mul_sum, mul_assoc]
  have hpow : (π ^ (v + (s + 1))) ^ 2 =
      π ^ ((v + (s + 1)) + v) * π ^ (s + 1) := by
    rw [pow_two, ← pow_add, ← pow_add, show
      (v + (s + 1)) + (v + (s + 1)) = ((v + (s + 1)) + v) + (s + 1) by omega]
  rw [hexp, hlinear, hpow, chart, pow_add π (v + (s + 1)) v]
  ring

/-- The first digit of the increment in the normalized chart is the same
linear form at every point, even if the original derivative was nonunit. -/
theorem chart_digit_linear (Q : (ι → R) → R) (A : (ι → R) → ι → R)
    (hexp : ∀ (x u : ι → R) (m : R),
      Q (fun i => x i + m * u i) = Q x + m * linearPart (A x) u + m ^ 2 * Q u)
    (π : R) (s j : ℕ) (a u d : ι → R) :
    ∃ t : R, chart Q a π s (fun i => u i + π ^ j * d i) - chart Q a π s u =
      π ^ j * linearPart a d + π ^ (j + 1) * t := by
  have hlinear : linearPart a (fun i => u i + π ^ j * d i) =
      linearPart a u + π ^ j * linearPart a d := by
    unfold linearPart
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  refine ⟨π ^ s * (linearPart (A u) d + π ^ j * Q d), ?_⟩
  unfold chart
  rw [hlinear, hexp, pow_succ π s, pow_succ π j]
  ring

end Chart

section Residue

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K]
  [DecidableEq K]

abbrev AffineFibre (a : ι → K) (b : K) := {d : ι → K // linearPart a d = b}

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
private theorem linearPart_add (a u v : ι → K) :
    linearPart a (u + v) = linearPart a u + linearPart a v := by
  simp only [linearPart, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
private theorem linearPart_sub (a u v : ι → K) :
    linearPart a (u - v) = linearPart a u - linearPart a v := by
  simp only [linearPart, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [Fintype K] [DecidableEq K] in
private theorem linearPart_pivot (a : ι → K) (i : ι) (hi : a i ≠ 0) (t : K) :
    linearPart a (Pi.single i (t / a i)) = t := by
  classical
  have h : linearPart a (Pi.single i (t / a i)) = a i * (t / a i) := by
    simp [linearPart, Pi.single_apply, Finset.sum_ite_eq']
  rw [h, mul_comm, div_mul_cancel₀ _ hi]

/-- The affine fibre is one of q parallel translates over a field of
cardinality q. The inverse explicitly solves for a pivot coordinate. -/
def affineFibreEquiv (a : ι → K) (b : K) (i : ι) (hi : a i ≠ 0) :
    (K × AffineFibre a b) ≃ (ι → K) where
  toFun p := p.2.1 + Pi.single i (p.1 / a i)
  invFun d := (linearPart a d - b,
    ⟨d - Pi.single i ((linearPart a d - b) / a i), by
      rw [linearPart_sub, linearPart_pivot a i hi, sub_sub_cancel]⟩)
  left_inv p := by
    rcases p with ⟨t, d⟩
    have h : linearPart a (d.1 + Pi.single i (t / a i)) - b = t := by
      rw [linearPart_add, linearPart_pivot a i hi, d.2]
      abel
    apply Prod.ext h
    apply Subtype.ext
    change d.1 + Pi.single i (t / a i) -
      Pi.single i ((linearPart a (d.1 + Pi.single i (t / a i)) - b) / a i) = d.1
    rw [h, add_sub_cancel_right]
  right_inv d := sub_add_cancel _ _

theorem card_mul_card_affineFibre (a : ι → K) (b : K) (i : ι) (hi : a i ≠ 0) :
    Fintype.card K * Fintype.card (AffineFibre a b) = Fintype.card K ^ Fintype.card ι := by
  have h := Fintype.card_congr (affineFibreEquiv a b i hi)
  simpa [Fintype.card_fun] using h

section Reduction

variable {R : Type*} [CommRing R] [IsDomain R]

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
/-- Reduce the next norm congruence through the actual residue-field map.
The target has difference π^j b from the normalized chart at its parent. -/
theorem chart_lift_iff_residue (Q : (ι → R) → R) (A : (ι → R) → ι → R)
    (hexp : ∀ (x u : ι → R) (m : R),
      Q (fun i => x i + m * u i) = Q x + m * linearPart (A x) u + m ^ 2 * Q u)
    (ρ : R →+* K) (π : R) (hπ : π ≠ 0) (hker : ∀ z, ρ z = 0 ↔ π ∣ z)
    (s j : ℕ) (a u d : ι → R) (β b : R) (hβ : β = chart Q a π s u + π ^ j * b) :
    π ^ (j + 1) ∣ (chart Q a π s (fun i => u i + π ^ j * d i) - β) ↔
      linearPart (ρ ∘ a) (ρ ∘ d) = ρ b := by
  have hp0 : ρ π = 0 := (hker π).mpr (dvd_refl π)
  obtain ⟨t, ht⟩ := chart_digit_linear Q A hexp π s j a u d
  have hdiff : chart Q a π s (fun i => u i + π ^ j * d i) - β =
      π ^ j * ((linearPart a d - b) + π * t) := by
    rw [hβ, ← sub_sub, ht, pow_succ]
    ring
  have hreduce : ρ (linearPart a d) = linearPart (ρ ∘ a) (ρ ∘ d) := by
    simp only [linearPart, map_sum, map_mul, Function.comp_apply]
  constructor
  · rintro ⟨w, hw⟩
    rw [hdiff, pow_succ, mul_assoc] at hw
    have hc := mul_left_cancel₀ (pow_ne_zero j hπ) hw
    have hp := congrArg ρ hc
    simpa only [map_add, map_sub, map_mul, hp0, zero_mul, add_zero, sub_eq_zero, hreduce] using hp
  · intro h
    have hz : ρ (linearPart a d - b) = 0 := by
      rw [map_sub, hreduce, h, sub_self]
    obtain ⟨w, hw⟩ := (hker _).mp hz
    refine ⟨w + t, ?_⟩
    rw [hdiff, hw, pow_succ]
    ring

/-- For a chosen section of the residue map, one in q digit vectors lifts to
the desired child value. The section can be any choice of representatives. -/
theorem card_chart_lift_digits (Q : (ι → R) → R) (A : (ι → R) → ι → R)
    (hexp : ∀ (x u : ι → R) (m : R),
      Q (fun i => x i + m * u i) = Q x + m * linearPart (A x) u + m ^ 2 * Q u)
    (ρ : R →+* K) (π : R) (hπ : π ≠ 0) (hker : ∀ z, ρ z = 0 ↔ π ∣ z)
    (lift : K → R) (hlift : ∀ d, ρ (lift d) = d)
    (s j : ℕ) (a u : ι → R) (i : ι) (hi : ρ (a i) ≠ 0)
    (β b : R) (hβ : β = chart Q a π s u + π ^ j * b) :
    Fintype.card K *
        Nat.card {d : ι → K // π ^ (j + 1) ∣
          (chart Q a π s (fun l => u l + π ^ j * lift (d l)) - β)} =
      Fintype.card K ^ Fintype.card ι := by
  have h (d : ι → K) : π ^ (j + 1) ∣
        (chart Q a π s (fun l => u l + π ^ j * lift (d l)) - β) ↔
      linearPart (ρ ∘ a) d = ρ b := by
    have hdl : ρ ∘ (lift ∘ d) = d := funext (fun l => hlift (d l))
    simpa only [Function.comp_apply, hdl] using
      (chart_lift_iff_residue Q A hexp ρ π hπ hker s j a u (lift ∘ d) β b hβ)
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
  exact card_mul_card_affineFibre (ρ ∘ a) (ρ b) i hi

end Reduction

end Residue

end LiuMarkedFibre

#print axioms LiuMarkedFibre.translated_quadratic_chart
#print axioms LiuMarkedFibre.coordinateNorm_expansion
#print axioms LiuMarkedFibre.chart_digit_linear
#print axioms LiuMarkedFibre.card_mul_card_affineFibre
#print axioms LiuMarkedFibre.chart_lift_iff_residue
#print axioms LiuMarkedFibre.card_chart_lift_digits
