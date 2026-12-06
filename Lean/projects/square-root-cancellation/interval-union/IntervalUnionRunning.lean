import Mathlib

/-!
# Running maxima for the interval-union recurrence

The input scores already include the optimal compatible prefix and the left
endpoint contribution. Each result concerns an arbitrary finite block of starts.
The bottom score denotes an empty set of eligible candidates.
-/

namespace IntervalUnionRunning

abbrev Score := WithBot ℤ

/-- There is a strip position in the inclusive component `[first, ending]`. -/
def hasFlag (strip : ℕ → Bool) (first ending : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc first ending, strip k = true

/-- Best left score among all possible starts in the current block. -/
def leftMax (value : ℕ → Score) (first ending : ℕ) : Score :=
  (Finset.Icc first ending).sup value

/-- Best unrestricted-prefix left score among starts that hit the strip. -/
noncomputable def leftHas (strip : ℕ → Bool) (value : ℕ → Score)
    (first ending : ℕ) : Score := by
  classical
  exact ((Finset.Icc first ending).filter (fun i => hasFlag strip i ending)).sup value

private theorem starts_extend {first ending : ℕ} (h : first ≤ ending + 1) :
    Finset.Icc first (ending + 1) = insert (ending + 1) (Finset.Icc first ending) := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- An eligible new start extends either of the two ordinary maxima. -/
theorem leftMax_extend (value : ℕ → Score) {first ending : ℕ}
    (h : first ≤ ending + 1) :
    leftMax value first (ending + 1) = max (leftMax value first ending) (value (ending + 1)) := by
  rw [leftMax, starts_extend h, Finset.sup_insert, leftMax]
  exact max_comm _ _

/-- A block reset leaves just the new start. -/
theorem leftMax_reset (value : ℕ → Score) (ending : ℕ) :
    leftMax value ending ending = value ending := by
  simp [leftMax]

/-- The same update applies to the unrestricted and the strip-required prefix scores. -/
theorem leftMax_next (value : ℕ → Score) {first ending : ℕ}
    (h : first ≤ ending + 1) (reset : Bool) :
    leftMax value (if reset then ending + 1 else first) (ending + 1) =
      if reset then value (ending + 1) else max (leftMax value first ending) (value (ending + 1)) := by
  cases reset
  · exact leftMax_extend value h
  · exact leftMax_reset value (ending + 1)

private theorem flagAtEnd {strip : ℕ → Bool} {i ending : ℕ}
    (hi : i ≤ ending) (hflag : strip ending = true) : hasFlag strip i ending :=
  ⟨ending, Finset.mem_Icc.mpr ⟨hi, le_rfl⟩, hflag⟩

private theorem hasFlag_extend_unmarked {strip : ℕ → Bool} {i ending : ℕ}
    (hflag : strip (ending + 1) = false) :
    hasFlag strip i (ending + 1) ↔ hasFlag strip i ending := by
  constructor
  · rintro ⟨k, hk, hmark⟩
    obtain ⟨hki, hkend⟩ := Finset.mem_Icc.mp hk
    have hne : k ≠ ending + 1 := by
      rintro rfl
      simp [hflag] at hmark
    exact ⟨k, Finset.mem_Icc.mpr ⟨hki, by omega⟩, hmark⟩
  · rintro ⟨k, hk, hmark⟩
    obtain ⟨hki, hkend⟩ := Finset.mem_Icc.mp hk
    exact ⟨k, Finset.mem_Icc.mpr ⟨hki, by omega⟩, hmark⟩

/-- At a marked endpoint every current start is eligible for the strip maximum. -/
theorem leftHas_at_mark (strip : ℕ → Bool) (value : ℕ → Score) (first ending : ℕ)
    (hflag : strip ending = true) :
    leftHas strip value first ending = leftMax value first ending := by
  classical
  unfold leftHas leftMax
  congr 1
  exact Finset.filter_eq_self.mpr fun i hi => flagAtEnd (Finset.mem_Icc.mp hi).2 hflag

/-- An unmarked endpoint in a fresh block has no eligible start. -/
theorem leftHas_reset_unmarked (strip : ℕ → Bool) (value : ℕ → Score) (ending : ℕ)
    (hflag : strip ending = false) : leftHas strip value ending ending = ⊥ := by
  classical
  have h : ¬ hasFlag strip ending ending := by
    rintro ⟨k, hk, hmark⟩
    have hke : k = ending := le_antisymm (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hk).1
    simp [hke, hflag] at hmark
  simp [leftHas, h]

/-- An unmarked endpoint preserves the strip maximum within a block. -/
theorem leftHas_extend_unmarked (strip : ℕ → Bool) (value : ℕ → Score) (first ending : ℕ)
    (hflag : strip (ending + 1) = false) :
    leftHas strip value first (ending + 1) = leftHas strip value first ending := by
  classical
  unfold leftHas
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, hasFlag_extend_unmarked hflag]
  constructor
  · rintro ⟨⟨hi, _⟩, hmark⟩
    obtain ⟨k, hk, hmark⟩ := hmark
    obtain ⟨hik, hkend⟩ := Finset.mem_Icc.mp hk
    exact ⟨⟨hi, hik.trans hkend⟩, k, hk, hmark⟩
  · rintro ⟨⟨hi, hend⟩, hmark⟩
    exact ⟨⟨hi, by omega⟩, hmark⟩

/-- One strip-maximum update, with `reset` indicating a gap larger than `2R`. -/
theorem leftHas_next (strip : ℕ → Bool) (value : ℕ → Score)
    (first ending : ℕ) (reset : Bool) :
    leftHas strip value (if reset then ending + 1 else first) (ending + 1) =
      if strip (ending + 1) then
        leftMax value (if reset then ending + 1 else first) (ending + 1)
      else if reset then ⊥ else leftHas strip value first ending := by
  cases hflag : strip (ending + 1)
  · cases reset
    · simpa [hflag] using leftHas_extend_unmarked strip value first ending hflag
    · simpa [hflag] using leftHas_reset_unmarked strip value (ending + 1) hflag
  · simp [hflag, leftHas_at_mark]

private theorem sup_max (starts : Finset ℕ) (u v : ℕ → Score) :
    starts.sup (fun i => max (u i) (v i)) = max (starts.sup u) (starts.sup v) := by
  change starts.sup (u ⊔ v) = starts.sup u ⊔ starts.sup v
  exact Finset.sup_sup

private theorem sup_filter_eq (starts : Finset ℕ) (eligible : ℕ → Prop)
    [DecidablePred eligible] (u : ℕ → Score) :
    starts.sup (fun i => if eligible i then u i else ⊥) = (starts.filter eligible).sup u := by
  rw [Finset.sup_ite, Finset.sup_bot, sup_bot_eq]

private theorem max_add_right (u v right : Score) :
    max u v + right = max (u + right) (v + right) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, max_eq_right (add_le_add_left h right)]
  · rw [max_eq_left h, max_eq_left (add_le_add_left h right)]

private theorem sup_add_right (starts : Finset ℕ) (value : ℕ → Score) (right : Score) :
    starts.sup (fun i => value i + right) = starts.sup value + right := by
  classical
  induction starts using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih]
    exact (max_add_right _ _ _).symm

/-- Factor out the common right score for unrestricted candidates. -/
theorem unrestrictedCandidates_factor (value : ℕ → Score) (first ending : ℕ) (right : Score) :
    (Finset.Icc first ending).sup (fun i => value i + right) = leftMax value first ending + right :=
  sup_add_right (Finset.Icc first ending) value right

/-- Best candidate ending at `ending` whose union has already hit the strip or
    hits it in the new component. `anyValue` and `stripValue` include the left
    endpoint score. `right` is the common right endpoint score. -/
noncomputable def twoModeCandidates (strip : ℕ → Bool) (anyValue stripValue : ℕ → Score)
    (first ending : ℕ) (right : Score) : Score := by
  classical
  exact (Finset.Icc first ending).sup (fun i =>
    max (stripValue i) (if hasFlag strip i ending then anyValue i else ⊥) + right)

/-- Factor out the common right score after combining the already-marked prefix
    maximum with the maximum over components that newly hit the strip. -/
theorem twoModeCandidates_factor (strip : ℕ → Bool) (anyValue stripValue : ℕ → Score)
    (first ending : ℕ) (right : Score) :
    twoModeCandidates strip anyValue stripValue first ending right =
      max (leftMax stripValue first ending) (leftHas strip anyValue first ending) + right := by
  classical
  unfold twoModeCandidates leftMax leftHas
  rw [sup_add_right, sup_max, sup_filter_eq]

end IntervalUnionRunning

#print axioms IntervalUnionRunning.leftMax_next
#print axioms IntervalUnionRunning.leftHas_next
#print axioms IntervalUnionRunning.unrestrictedCandidates_factor
#print axioms IntervalUnionRunning.twoModeCandidates_factor
