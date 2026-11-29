import EqualMixed
import ShiftGrid

namespace AtlasLog.GridMixed
open MeasureTheory Finset LowerEdgeTrilinear EqualBudget EqualMixed ShiftGrid
noncomputable section

/-- The finite, single-polynomial large-values input. Only dyadic levels on the
actual frequency band are requested; no integral or trilinear product occurs. -/
def SpacedTail (N W Q P : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ (χ : Char12) (T : ℝ), Q ≤ T → T ≤ Q*W^4 → ∀ (j : ℕ) (s : Finset ℝ),
    (∀ t ∈ s, W ≤ |t| ∧ |t| ≤ T ∧ (2:ℝ)^j ≤ ‖poly N a χ t‖) →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ |x-y|) →
    (s.card : ℝ) ≤ P*tail N T ((2:ℝ)^j)

theorem polynomialTail_of_spaced {N W Q P : ℝ} {a : ℕ → ℂ}
    (bound : SpacedTail N W Q P a) : PolynomialTail N W Q P a := by
  classical
  intro χ T lo hi j
  let E := {t : ℝ | (2:ℝ)^j ≤ ‖poly N a χ t‖} ∩ band W T
  have mg : Measurable fun t => ‖poly N a χ t‖ := by unfold poly; fun_prop
  have mg' : MeasurableSet {t : ℝ | (2:ℝ)^j ≤ ‖poly N a χ t‖} :=
    measurableSet_le measurable_const mg
  have em : MeasurableSet E := mg'.inter ((measurableSet_le measurable_const measurable_id.abs).inter
    (measurableSet_le measurable_id.abs measurable_const))
  change (volume.restrict (band W T)).real _ ≤ _
  rw [measureReal_def, Measure.restrict_apply mg']
  change volume.real E ≤ _
  let a₀ := -T-1
  let n := ⌈2*T+2⌉₊
  have inside : E ⊆ Set.Ioc a₀ (a₀+n) := by
    intro t ht
    have both := abs_le.mp ht.2.2
    have en : 2*T+2 ≤ (n:ℝ) := Nat.le_ceil _
    constructor <;> dsimp [a₀] <;> linarith
  apply measure_le_of_shift_counts E a₀ n _ em inside
  intro u _
  let g := fun k : ℕ => u+(a₀+k)
  let d := (range n).filter fun k => g k ∈ E
  have inj : Function.Injective g := by
    intro i k eqn
    dsimp [g] at eqn
    exact_mod_cast (by linarith : (i:ℝ) = (k:ℝ))
  have count := bound χ T lo hi j (d.image g) (by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    have mem := (mem_filter.mp hk).2
    exact ⟨mem.2.1, mem.2.2, mem.1⟩) (by
    intro x hx y hy hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    have neq : i ≠ k := fun e => hne (congrArg g e)
    rcases lt_or_gt_of_ne neq with lt | gt
    · have h : (i:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt lt
      dsimp [g]; rw [abs_of_nonpos (by linarith : u+(a₀+i)-(u+(a₀+k))≤0)]; linarith
    · have h : (k:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast Nat.succ_le_of_lt gt
      dsimp [g]; rw [abs_of_nonneg (by linarith : 0≤u+(a₀+i)-(u+(a₀+k)))]; linarith)
  rw [card_image_of_injective _ inj] at count
  have size : gridCount E a₀ n u = d.card := by
    unfold gridCount d
    apply congrArg Finset.card
    ext k
    simp only [Finset.mem_filter, g]
  rw [size]
  exact count

/-- Equal-length instance of the existing mixed moment from a finite-set theorem
for each of its three coefficient sequences. -/
theorem equal_mixed_of_spaced (X W Q K P : ℝ) (J : ℕ) (a b v : ℕ → ℂ)
    (hx : 1≤X) (hw : 1≤W) (hq : 0<Q) (hk : 0≤K) (hp : 0≤P)
    (wmax : W ≤ X^(1/40000:ℝ)) (qmax : Q ≤ X^(247/600:ℝ))
    (ha : height (X^(1/3:ℝ)) a ≤ 2^J) (hb : height (X^(1/3:ℝ)) b ≤ 2^J)
    (hv : height (X^(1/3:ℝ)) v ≤ 2^J)
    (high : HighFrequency (X^(1/3:ℝ)) W Q K v)
    (sa : SpacedTail (X^(1/3:ℝ)) W Q P a)
    (sb : SpacedTail (X^(1/3:ℝ)) W Q P b)
    (sv : SpacedTail (X^(1/3:ℝ)) W Q P v) :
    MixedMoment X (X^(1/3:ℝ)) (X^(1/3:ℝ)) (X^(1/3:ℝ)) W Q
      (2 + J*(3*P)*(4*K+8)) a b v :=
  equal_mixed_of_tails X W Q K P J a b v hx hw hq hk hp wmax qmax ha hb hv high
    (polynomialTail_of_spaced sa) (polynomialTail_of_spaced sb) (polynomialTail_of_spaced sv)

end
end AtlasLog.GridMixed
