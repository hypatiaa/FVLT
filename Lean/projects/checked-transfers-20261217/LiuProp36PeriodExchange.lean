import Mathlib

/-!
# Liu (arXiv:2611.38136v1) Proposition 36.1 Period Exchange & FLAG-B-02/B-01 Interface

Formalizes the algebraic and character-transport structure of Proposition 36.1 (`pp. 423–424`)
and `§35.1` (`pp. 396–410`) recorded in `LIU_UNCHECKED_SECTIONS_AUDIT_20261204.md`:
- `kernelTwist` & `kernelTwist_mul_first_char`: twisting `K_{X,Y}^{a,b}(x, y)` by `γ(det x)`
  shifts `(a, b) ↦ (a, b * γ⁻¹)`.
- `prop36_1_flipped_pair_match`: reconciles `Θ_small` carrying `(γ⁻¹ * υ^N, υ^r)` with
  multiplying by `γ(det x)` to match `(γ⁻¹ * υ^N, γ⁻¹ * υ^r)` from the `p. 423` flip rule.
- `prop36_1_W_exponent_balance`: verifies `r/2 - r = -(r/2) = a/2 - (a + r)/2`.
- `matched_adelic_array_invariance`: quantifies equality across all tame moduli `(M, χ)`
  given one Schwartz choice `x₀`, scalar `κ`, and matched local integrals.
- `flag_b01_idele_cancellation`: verifies `p. 410` idele norm-factor cancellation.

Scope boundary: proves the exact character-transport, exponent balance, and matched-array
lifting logic unconditionally; constructing the actual Schwartz vector `x₀` and evaluating the
adelic orbital/local integrals remains open in Lean.
-/

noncomputable section

namespace RHAssembly.LiuProp36

open Finset

/-- Kernel twist convention from Liu `p. 386 / p. 422 / p. 424 / p. 465`:
`K_{X,Y}^{a,b}(x, y) = a(det y) * b(det x)⁻¹ * K_{X,Y}^{1,1}(x, y)`. -/
def kernelTwist {G X Y : Type*} [CommGroup G]
    (detX : X → G) (detY : Y → G) (a b : G →* ℂˣ)
    (K11 : X → Y → ℂ) (x : X) (y : Y) : ℂ :=
  (a (detY y) : ℂ) * ((b (detX x) : ℂ)⁻¹) * K11 x y

/-- Multiplying `kernelTwist detX detY a b K11 x y` by `γ(det x)` replaces `(a, b)`
with `(a, b * γ⁻¹)`. -/
theorem kernelTwist_mul_first_char {G X Y : Type*} [CommGroup G]
    (detX : X → G) (detY : Y → G) (a b γ : G →* ℂˣ)
    (K11 : X → Y → ℂ) (x : X) (y : Y) :
    (γ (detX x) : ℂ) * kernelTwist detX detY a b K11 x y =
      kernelTwist detX detY a (b * γ⁻¹) K11 x y := by
  unfold kernelTwist
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]
  have hγ : (γ (detX x) : ℂ) ≠ 0 := Units.ne_zero _
  have hb : (b (detX x) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp [hγ, hb]

/-- **Proposition 36.1 Reconciled Character Flip (`FLAG-B-02`, pp. 423–424):**
On `(W, U⁻)`, `Θ_small` carries `(γ⁻¹ * υ^N, υ^r)`. Multiplying by `γ(det x)` shifts its
second character to `γ⁻¹ * υ^r`, matching the `p. 423` adjoint flip of `(γ, γ)` under
`(a₁, a₂) ↦ (a₂⁻¹ * υ^N, a₁⁻¹ * υ^r)`. -/
theorem prop36_1_flipped_pair_match {G X Y : Type*} [CommGroup G]
    (detX : X → G) (detY : Y → G) (γ υ : G →* ℂˣ) (N r : ℕ)
    (K11 : X → Y → ℂ) (x : X) (y : Y) :
    (γ (detX x) : ℂ) * kernelTwist detX detY (γ⁻¹ * υ ^ N) (υ ^ r) K11 x y =
      kernelTwist detX detY (γ⁻¹ * υ ^ N) (γ⁻¹ * υ ^ r) K11 x y := by
  rw [kernelTwist_mul_first_char]
  have hcomm : υ ^ r * γ⁻¹ = γ⁻¹ * υ ^ r := by
    ext g
    exact mul_comm _ _
  rw [hcomm]

/-- On `W`, both the small-kernel `υ`-weight `b/2 - b` and large-kernel weight
`a/2 - (a + b)/2` equal `-b/2`. -/
theorem prop36_1_W_exponent_balance (a b : ℝ) :
    b / 2 - b = -(b / 2) ∧ a / 2 - (a + b) / 2 = -(b / 2) := by
  constructor <;> ring

/-- **Quantified Matched-Array Interface for Proposition 36.1:**
Given one fixed Schwartz choice `x₀` and archimedean scalar `κ` satisfying the matched
infinite-place comparison `κ * L_inf x₀ = S_inf x₀`, whenever the local finite factors match
for every tame modulus `M`, character `χ`, and place `v ∈ finPlaces M`, the full adelic
product identity holds universally across all tame data `(M, χ)`. -/
theorem matched_adelic_array_invariance {X TameMod TameChar Place : Type*}
    (x₀ : X) (κ : ℂ)
    (L_inf S_inf : X → ℂ)
    (finPlaces : TameMod → Finset Place)
    (L_fin S_fin : X → TameMod → TameChar → Place → ℂ)
    (hinf : κ * L_inf x₀ = S_inf x₀)
    (hfin : ∀ M χ, ∀ v ∈ finPlaces M, L_fin x₀ M χ v = S_fin x₀ M χ v) :
    ∀ M χ,
      κ * L_inf x₀ * ∏ v ∈ finPlaces M, L_fin x₀ M χ v =
        S_inf x₀ * ∏ v ∈ finPlaces M, S_fin x₀ M χ v := by
  intro M χ
  rw [hinf, Finset.prod_congr rfl (hfin M χ)]

/-- **FLAG-B-01 (`§35.1`, p. 410):**
Exact idele-determinant cancellation `ν_bc(det_q) / (ν_bc(z_B) * ν_bc(det_Xf) * ν_bc(u)^2) = ν_bc(d₀)`
when `det_q = d₀ * z_B * det_Xf * u^2`. -/
theorem flag_b01_idele_cancellation {G : Type*} [CommMonoid G]
    (ν_bc : G →* ℂˣ) (d₀ z_B det_Xf u det_q : G)
    (hdet : det_q = d₀ * z_B * det_Xf * u ^ 2) :
    (ν_bc det_q : ℂ) /
        ((ν_bc z_B : ℂ) * (ν_bc det_Xf : ℂ) * (ν_bc u : ℂ) ^ 2) =
      (ν_bc d₀ : ℂ) := by
  rw [hdet]
  simp only [map_mul, pow_two, Units.val_mul]
  have hz : (ν_bc z_B : ℂ) ≠ 0 := Units.ne_zero _
  have hxf : (ν_bc det_Xf : ℂ) ≠ 0 := Units.ne_zero _
  have hu : (ν_bc u : ℂ) ≠ 0 := Units.ne_zero _
  field_simp [hz, hxf, hu]

end RHAssembly.LiuProp36
