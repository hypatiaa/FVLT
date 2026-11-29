import Mathlib

namespace ZeroFreeAtlas

def RealGap (c : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) →
    ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
      c ≤ (1 - β) * Real.log (q : ℝ)

def RightStrip : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    (7 / 8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → χ.LFunction s ≠ 0

def ZetaStrip : Prop :=
  ∀ s : ℂ, (7 / 8 : ℝ) < s.re → riemannZeta s ≠ 0

def MiddleStrip : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    (1 / 2 : ℝ) < s.re → s.re ≤ 7 / 8 →
    (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

/-- A half-plane uniform in the conductor gives an explicit real-zero gap. -/
theorem realGap_of_rightStrip (h : RightStrip) :
    0 < Real.log 3 / 8 ∧ RealGap (Real.log 3 / 8) := by
  constructor
  · positivity
  intro q _ hq χ _ hn _ β _ _ hz
  have hb : β ≤ 7 / 8 := by
    by_contra! h'
    exact h q χ (β : ℂ) (by simpa using h') (fun hx => hn hx.1) hz
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hq'
  calc
    Real.log 3 / 8 ≤ (1/8 : ℝ) * Real.log (q : ℝ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The real-zero theorem can be instantiated at any specified real character. -/
theorem real_zero_distance (c : ℝ) (h : RealGap c)
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (hn : χ ≠ 1) (hr : ∀ a : ZMod q, (χ a).im = 0)
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hz : χ.LFunction (β : ℂ) = 0) :
    β ≤ 1 - c / Real.log (q : ℝ) := by
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hd := (div_le_iff₀ hlog).mpr (h q hq χ hp hn hr β hβ hβ' hz)
  linarith

end ZeroFreeAtlas
