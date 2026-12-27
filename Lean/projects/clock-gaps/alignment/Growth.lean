import Mask
open Filter
namespace Gap40
/-- A fixed-gap eventual estimate uniform over layers admits a growing common
range. No effective growth rate follows from these hypotheses. -/
theorem growing (P : ℕ → ℕ → Prop)
    (fixed : ∀ t : ℕ, 0 < t → ∀ᶠ j in atTop, P j t) :
    ∃ T : ℕ → ℕ, Monotone T ∧ Tendsto T atTop atTop ∧
      ∀ j, T j ≤ j ∧ ∀ t, 0 < t → t ≤ T j → P j t := by
  classical
  let ok := fun j k : ℕ => ∀ n ≥ j, ∀ t : ℕ, 0 < t → t ≤ k → P n t
  have zero : ∀ j, ok j 0 := fun _ _ _ _ ht he => by omega
  let T := fun j => Nat.findGreatest (ok j) j
  have spec : ∀ j, ok j (T j) := fun j =>
    Nat.findGreatest_spec (Nat.zero_le j) (zero j)
  refine ⟨T, ?_, ?_, fun j => ⟨Nat.findGreatest_le j, spec j j le_rfl⟩⟩
  · intro i j hij
    exact Nat.le_findGreatest ((Nat.findGreatest_le i).trans hij)
      (show ok j (T i) from fun n hn => spec i n (hij.trans hn))
  · refine tendsto_atTop.2 fun k => ?_
    have h : ∀ᶠ j in atTop, ∀ t ∈ Set.Ioc 0 k, P j t :=
      (eventually_all_finite (Set.finite_Ioc 0 k)).2 fun t ht => fixed t ht.1
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop N] with j hj hn
    exact Nat.le_findGreatest hj (show ok j k from
      fun n he t ht hk => hN n (hn.trans he) t ⟨ht,hk⟩)

theorem noRate (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) :
    (∀ t : ℕ, ∀ᶠ j in atTop, t < B j) ∧
    (∀ᶠ j in atTop, ∃ t : ℕ, 0 < t ∧ t ≤ B j ∧ ¬ t < B j) := by
  constructor
  · exact fun t => hB.eventually (eventually_gt_atTop t)
  · filter_upwards [hB.eventually (eventually_gt_atTop 0)] with j hj
    exact ⟨B j,hj,le_rfl,lt_irrefl _⟩
#print axioms growing
#print axioms noRate
end Gap40
