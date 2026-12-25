import Mathlib
open Filter MeasureTheory Topology
namespace Neon31
theorem returns {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [FirstCountableTopology G] (g : G) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧ Tendsto (fun j => g ^ d j) atTop (𝓝 1) := by
  obtain ⟨x, n, hn, hx⟩ := CompactSpace.tendsto_subseq (fun k : ℕ => g ^ k)
  let d := fun j => n (j+j) - n j
  have hh : ∀ j, j ≤ d j := by
    intro j
    have e : ∀ k, n j + k ≤ n (j+k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := hn (Nat.lt_succ_self (j+k))
        rw [Nat.add_succ j k]
        omega
    unfold d
    have := e j
    omega
  refine ⟨d,tendsto_atTop_mono hh tendsto_id,?_⟩
  have h2 : Tendsto (fun j : ℕ => j+j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j j) tendsto_id
  have e := (hx.comp h2).mul hx.inv
  rw [mul_inv_cancel] at e
  apply e.congr'
  filter_upwards with j
  change g ^ n (j+j) * (g ^ n j)⁻¹ = g ^ (n (j+j) - n j)
  rw [← div_eq_mul_inv,div_eq_iff_eq_mul, ← pow_add,Nat.sub_add_cancel (hn.monotone (Nat.le_add_right _ _))]

theorem integralSq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℂ) (h : Integrable f μ)
    (h2 : Integrable (fun x => ‖f x‖^2) μ) :
    ‖∫ x, f x ∂μ‖^2 ≤ ∫ x, ‖f x‖^2 ∂μ := by
  let c := ‖∫ x, f x ∂μ‖
  have a : c ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
  have b := integral_mono (h.norm.const_mul (2*c))
    (h2.add (integrable_const (μ:=μ) (c^2)))
    (show (fun x => 2*c*‖f x‖) ≤ (fun x => ‖f x‖^2) + (fun _ => c^2) from by
      intro x; simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖f x‖ - c)])
  simp only [Pi.add_apply] at b
  rw [integral_const_mul,integral_add h2 (integrable_const _),integral_const] at b
  simp at b
  change c^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left a (show 0 ≤ c from norm_nonneg _)]
theorem late {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [FirstCountableTopology G] (g : G) (P : G → ℝ)
    (hp : ContinuousAt P 1) (b : ℝ) (hb : b < P 1)
    (q : ℕ → ℝ) (err : ℕ → ℝ) (he : Tendsto err atTop (𝓝 0))
    (major : ∀ᶠ n in atTop, P (g^n) ≤ q n + err n) :
    ∀ N : ℕ, ∃ n ≥ N, b < q n := by
  obtain ⟨d,hd,hr⟩ := returns g
  have ht := (hp.tendsto.comp hr).sub (he.comp hd)
  rw [sub_zero] at ht
  intro N
  obtain ⟨j,hj,hk,hl⟩ := ((hd.eventually (eventually_ge_atTop N)).and
    ((hd.eventually major).and (ht.eventually (lt_mem_nhds hb)))).exists
  refine ⟨d j,hj,?_⟩
  change b < P (g ^ d j) - err (d j) at hl
  linarith
#print axioms late
#print axioms returns
#print axioms integralSq
end Neon31
