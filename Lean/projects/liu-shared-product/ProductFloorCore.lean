import LiuMixedGramProduct
import Mathlib.NumberTheory.NumberField.ProductFormula

/-!
# Number-field product formula for the mixed Gram determinant

Instantiate the Tier A logarithmic formula with the actual places of a number
field. Divide every place contribution by the field degree, retaining the
real/complex multiplicity at each infinite place. The finite set may be any
set containing the multiplicative support of the shared scalar.
-/

open scoped BigOperators
open NumberField LiuTierA.MixedGram

namespace LiuSharedProduct

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

private def logAbs (v : AbsoluteValue F ℝ) : LogAbs F where
  eval x := Real.log (v x)
  one := by rw [map_one, Real.log_one]
  mul hx hy := by
    rw [map_mul, Real.log_mul ((v.pos_iff.mpr hx).ne') ((v.pos_iff.mpr hy).ne')]

/-- Both sides use Mathlib's product-formula absolute values. The finite
absolute value already includes the residue-field norm. -/
def placeFormula (S : Finset (FinitePlace F)) :
    LogProductFormula F (InfinitePlace F) {v // v ∈ S} where
  arch v := logAbs v.1
  localAbs v := logAbs v.1.1
  archWeight v := (v.mult : ℝ) / (Module.finrank ℚ F : ℝ)
  localWeight _ := (Module.finrank ℚ F : ℝ)⁻¹
  archWeight_nonneg _ := by positivity
  localWeight_nonneg _ := by positivity
  archWeight_sum := by
    have hdeg : 0 < (Module.finrank ℚ F : ℝ) := by
      exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
    rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, div_self hdeg.ne']

/-- The finite places at which the given nonzero scalar has absolute value
different from one. -/
def finiteSupport {x : F} (hx : x ≠ 0) : Finset (FinitePlace F) :=
  (FinitePlace.hasFiniteMulSupport hx).toFinset

theorem mulSupport_subset_finiteSupport {x : F} (hx : x ≠ 0) :
    Function.mulSupport (fun v : FinitePlace F => v x) ⊆
      (finiteSupport hx : Set (FinitePlace F)) := by
  intro v hv
  exact (Set.Finite.mem_toFinset _).mpr hv

/-- A finite support cover suffices to derive `HoldsAt` at any nonzero
number-field element. -/
theorem placeFormula_holdsAt (S : Finset (FinitePlace F)) {x : F} (hx : x ≠ 0)
    (hS : Function.mulSupport (fun v : FinitePlace F => v x) ⊆ (S : Set (FinitePlace F))) :
    (placeFormula S).HoldsAt x := by
  classical
  have hArch (v : InfinitePlace F) : v x ^ v.mult ≠ 0 :=
    pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'
  have hLocal (v : FinitePlace F) : v x ≠ 0 := (FinitePlace.pos_iff.mpr hx).ne'
  have hp := NumberField.prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset (fun v : FinitePlace F => v x) hS] at hp
  have hl := congrArg Real.log hp
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr (fun v _ => hArch v))
    (Finset.prod_ne_zero_iff.mpr (fun v _ => hLocal v)),
    Real.log_prod (fun v _ => hArch v), Real.log_prod (fun v _ => hLocal v),
    Real.log_one] at hl
  simp only [Real.log_pow] at hl
  change
    (∑ v : InfinitePlace F, (v.mult : ℝ) / (Module.finrank ℚ F : ℝ) * Real.log (v x)) +
      (∑ v : {v // v ∈ S}, (Module.finrank ℚ F : ℝ)⁻¹ * Real.log (v.1 x)) = 0
  simp only [div_eq_mul_inv]
  rw [Finset.sum_congr rfl (fun v _ => by ring :
    ∀ v ∈ (Finset.univ : Finset (InfinitePlace F)),
      ((v.mult : ℝ) * (Module.finrank ℚ F : ℝ)⁻¹) * Real.log (v x) =
        (Module.finrank ℚ F : ℝ)⁻¹ * ((v.mult : ℝ) * Real.log (v x)))]
  have hAttach : (Finset.univ : Finset {v // v ∈ S}) = S.attach := by
    ext v
    simp
  rw [← Finset.mul_sum, ← Finset.mul_sum, hAttach,
    Finset.sum_attach S (fun v : FinitePlace F => Real.log (v x)),
    ← mul_add, hl, mul_zero]

variable {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

/-- The formula evaluated on the same cleared determinant required by the
Tier A mixed Gram inequality. The indices retain the original two blocks. -/
theorem placeFormula_holdsAt_clearedDet
    (S : Finset (FinitePlace F)) (G : Matrix (J ⊕ K) (J ⊕ K) F)
    (gammaMultiplier ratioMultiplier : F)
    (hG : G.det ≠ 0) (hGamma : gammaMultiplier ≠ 0) (hRatio : ratioMultiplier ≠ 0)
    (hS : Function.mulSupport
      (fun v : FinitePlace F => v (gammaMultiplier ^ Fintype.card K * ratioMultiplier * G.det))
        ⊆ (S : Set (FinitePlace F))) :
    (placeFormula S).HoldsAt (gammaMultiplier ^ Fintype.card K * ratioMultiplier * G.det) :=
  placeFormula_holdsAt S (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hGamma) hRatio) hG) hS

/-- A place-by-place comparison transfers the formula from a number-field
element to the scalar measured in an ambient coefficient field. Grouping
over fibers permits separate labels for conjugate complex embeddings. -/
theorem holdsAt_of_place_comparison
    {E A L : Type*} [Field E] [Fintype A] [Fintype L]
    [DecidableEq (InfinitePlace F)] [DecidableEq (FinitePlace F)]
    (P : LogProductFormula E A L) (S : Finset (FinitePlace F))
    {x : F} (hx : x ≠ 0) (y : E)
    (hS : Function.mulSupport (fun v : FinitePlace F => v x) ⊆ (S : Set (FinitePlace F)))
    (archPlace : A → InfinitePlace F) (localPlace : L → {v // v ∈ S})
    (hArch : ∀ w, (∑ a ∈ Finset.univ with archPlace a = w, P.archWeight a * (P.arch a).eval y) =
      (placeFormula S).archWeight w * ((placeFormula S).arch w).eval x)
    (hLocal : ∀ w, (∑ v ∈ Finset.univ with localPlace v = w,
      P.localWeight v * (P.localAbs v).eval y) =
      (placeFormula S).localWeight w * ((placeFormula S).localAbs w).eval x) :
    P.HoldsAt y := by
  unfold LogProductFormula.HoldsAt
  rw [← Finset.sum_fiberwise Finset.univ archPlace (fun a => P.archWeight a * (P.arch a).eval y),
    ← Finset.sum_fiberwise Finset.univ localPlace (fun v => P.localWeight v * (P.localAbs v).eval y)]
  simp_rw [hArch, hLocal]
  exact placeFormula_holdsAt S hx hS

variable [StarRing F] in
/-- The Tier A mixed Gram floor over a number field, with the product formula
discharged. The clearing data and the archimedean and finite estimates
must still come from the common matrix and its two height multipliers. -/
theorem numberField_product_floor
    (S : Finset (FinitePlace F)) (G1 : Matrix (J ⊕ K) (J ⊕ K) F)
    (hG1 : G1.det ≠ 0) (localData : {v // v ∈ S} → LocalClearing F J K)
    (Z1 gammaMultiplier ratioMultiplier : F)
    (hGammaMultiplier : gammaMultiplier ≠ 0) (hRatioMultiplier : ratioMultiplier ≠ 0)
    (hRatio : ∀ v, G1.det = (localData v).G.det * (Z1 / (localData v).Z))
    (hS : Function.mulSupport
      (fun v : FinitePlace F => v (gammaMultiplier ^ Fintype.card K * ratioMultiplier * G1.det))
        ⊆ (S : Set (FinitePlace F)))
    (hIntegral : ∀ v x, x ∈ (localData v).integralRing → x ≠ 0 →
      ((placeFormula S).localAbs v).eval x ≤ 0)
    (charge gammaCharge ratioCharge : {v // v ∈ S} → ℝ)
    (hLeft : ∀ v, -charge v ≤ ((placeFormula S).localAbs v).eval (star (localData v).Ubar.det))
    (hRight : ∀ v, -charge v ≤ ((placeFormula S).localAbs v).eval (localData v).U.det)
    (hGammaLocal : ∀ v, ((placeFormula S).localAbs v).eval
      (gammaMultiplier * (star (localData v).gamma * (localData v).gamma)⁻¹) ≤ gammaCharge v)
    (hRatioLocal : ∀ v, ((placeFormula S).localAbs v).eval
      (ratioMultiplier * (Z1 / (localData v).Z)) ≤ ratioCharge v)
    {c δ bshort jGamma jZ aGamma aZ : ℝ}
    (hArchG : ∀ v, ((placeFormula S).arch v).eval G1.det ≤ c + (Fintype.card K : ℝ) * bshort)
    (hArchGamma : ∀ v, ((placeFormula S).arch v).eval gammaMultiplier ≤ aGamma)
    (hArchZ : ∀ v, ((placeFormula S).arch v).eval ratioMultiplier ≤ aZ)
    (hCharge : (∑ v, (placeFormula S).localWeight v * charge v) ≤ δ)
    (hGammaBudget : aGamma + (∑ v, (placeFormula S).localWeight v * gammaCharge v) ≤ jGamma)
    (hRatioBudget : aZ + (∑ v, (placeFormula S).localWeight v * ratioCharge v) ≤ jZ) :
    0 ≤ c + 2 * δ + (Fintype.card K : ℝ) * (bshort + jGamma) + jZ :=
  prop23_product_inequality (placeFormula S) G1 hG1 localData Z1 gammaMultiplier ratioMultiplier
    hGammaMultiplier hRatioMultiplier hRatio
    (placeFormula_holdsAt_clearedDet S G1 gammaMultiplier ratioMultiplier hG1
      hGammaMultiplier hRatioMultiplier hS)
    hIntegral charge gammaCharge ratioCharge hLeft hRight hGammaLocal hRatioLocal
    hArchG hArchGamma hArchZ hCharge hGammaBudget hRatioBudget

end

end LiuSharedProduct

#print axioms LiuSharedProduct.placeFormula
#print axioms LiuSharedProduct.mulSupport_subset_finiteSupport
#print axioms LiuSharedProduct.placeFormula_holdsAt
#print axioms LiuSharedProduct.placeFormula_holdsAt_clearedDet
#print axioms LiuSharedProduct.holdsAt_of_place_comparison
#print axioms LiuSharedProduct.numberField_product_floor
