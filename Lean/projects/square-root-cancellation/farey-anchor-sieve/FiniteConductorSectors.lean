import ConductorSupport

/-! An exact conductor for every supported composite Farey sector. -/

namespace FareyComposite

open Finset
open scoped Classical
noncomputable section

/-- A sector of a lifted character has exactly one lower-level character. -/
theorem sectorAmplitude_of_lift {f r q : ℕ} [NeZero r] [NeZero q]
    (N g : ℕ) (hg : 0 < g) (hq : g * r = q) (hfr : f ∣ r)
    (ξ : DirichletCharacter ℂ f) :
    sectorAmplitude N g (ξ.changeLevel (hfr.trans (hq ▸ dvd_mul_left r g))) =
      characterWeight (ξ.changeLevel hfr) * twistSum N g (ξ.changeLevel hfr) := by
  let hr : r ∣ q := hq ▸ dvd_mul_left r g
  let ψ := ξ.changeLevel hfr
  have hl : ξ.changeLevel (hfr.trans hr) = ψ.changeLevel hr :=
    ξ.changeLevel_trans hfr hr
  change sectorAmplitude N g (ξ.changeLevel (hfr.trans hr)) = _
  rw [hl, sectorAmplitude_eq_twists N g hg hq]
  have hs (ζ : DirichletCharacter ℂ r) : ζ.changeLevel hr = ψ.changeLevel hr ↔ ζ = ψ :=
    (DirichletCharacter.changeLevel_injective hr).eq_iff
  change (∑ ζ : DirichletCharacter ℂ r,
    if ζ.changeLevel hr = ψ.changeLevel hr then characterWeight ζ * twistSum N g ζ else 0)
      = characterWeight ψ * twistSum N g ψ
  simp [hs]

/-- Literal supported sectors of any character come from its own primitive character. -/
theorem sectorAmplitude_of_conductor {q r : ℕ} [NeZero q] [NeZero r]
    (N g : ℕ) (hg : 0 < g) (hq : g * r = q) (χ : DirichletCharacter ℂ q)
    (hf : χ.conductor ∣ r) :
    sectorAmplitude N g χ = characterWeight (χ.primitiveCharacter.changeLevel hf) *
      twistSum N g (χ.primitiveCharacter.changeLevel hf) := by
  let hr : r ∣ q := hq ▸ dvd_mul_left r g
  calc
    sectorAmplitude N g χ = sectorAmplitude N g (χ.primitiveCharacter.changeLevel (hf.trans hr)) :=
      congrArg (sectorAmplitude N g) χ.changeLevel_primitiveCharacter.symm
    _ = _ := sectorAmplitude_of_lift N g hg hq hf χ.primitiveCharacter

end
end FareyComposite
