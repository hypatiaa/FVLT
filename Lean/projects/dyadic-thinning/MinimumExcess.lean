import Potential
import Mathlib.Data.Finset.Sum

/-!
Exact minimum of WindCap.excess on supported rational covers.
The upper bound uses Hall with k temporary slots. It assumes no matching
optimality theorem, convergence hypothesis, or instance-specific data.
-/
open Finset
namespace WindCap.HallExcess
noncomputable section
open scoped Classical

variable {D A : Type} [Fintype D] [Fintype A]

def neighbors (E : D → A → Prop) (s : Finset D) : Finset A :=
  univ.filter fun j => ∃ i ∈ s, E i j

def deficiency (E : D → A → Prop) : ℕ :=
  (univ : Finset (Finset D)).sup fun s => s.card - (neighbors E s).card

def Live (E : D → A → Prop) : Prop := ∀ i, ∃ j, E i j

def Isolated (E : D → A → Prop) : Prop := ∃ i, ∀ j, ¬ E i j

structure Cover (E : D → A → Prop) (w : D → A → ℚ) : Prop where
  pos : ∀ i j, 0 ≤ w i j
  support : ∀ i j, w i j ≠ 0 → E i j
  pay : ∀ i, 1 ≤ ∑ j, w i j

def values (E : D → A → Prop) : Set ℚ :=
  {v | ∃ w : D → A → ℚ, Cover E w ∧ excess w = v}

theorem cut_le (E : D → A → Prop) (s : Finset D) :
    s.card ≤ (neighbors E s).card + deficiency E := by
  have h : s.card - (neighbors E s).card ≤ deficiency E :=
    Finset.le_sup (f := fun t : Finset D => t.card - (neighbors E t).card)
      (Finset.mem_univ s)
  omega

-- Natural subtraction in the finite sup gives the actual signed maximum.
-- In the zero case the empty cut attains it, even if every other cut is slack.
theorem tight (E : D → A → Prop) :
    ∃ s : Finset D, s.card = (neighbors E s).card + deficiency E := by
  by_cases z : deficiency E = 0
  · exact ⟨∅, by simp [neighbors, z]⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup (univ : Finset (Finset D))
    ⟨∅, mem_univ _⟩ (fun t => t.card - (neighbors E t).card)
  change deficiency E = s.card - (neighbors E s).card at hs
  exact ⟨s, by omega⟩

theorem maximumHall (E : D → A → Prop) :
    IsGreatest (Set.range fun s : Finset D =>
      (s.card : ℚ) - (neighbors E s).card) (deficiency E : ℚ) := by
  constructor
  · obtain ⟨s, hs⟩ := tight E
    refine ⟨s, ?_⟩
    change (s.card : ℚ) - (neighbors E s).card = (deficiency E : ℚ)
    rw [hs, Nat.cast_add]
    ring
  · rintro _ ⟨s, rfl⟩
    have h : (s.card : ℚ) ≤ (neighbors E s).card + (deficiency E : ℚ) := by
      exact_mod_cast cut_le E s
    linarith

theorem lower {E : D → A → Prop} {w : D → A → ℚ} (h : Cover E w) :
    (deficiency E : ℚ) ≤ excess w := by
  obtain ⟨s, hs⟩ := tight E
  have b : (s.card : ℚ) ≤ ((neighbors E s).card : ℚ) + excess w :=
    cutExcess E w h.pos h.support h.pay s
  rw [hs, Nat.cast_add] at b
  linarith

theorem live_of_cover {E : D → A → Prop} {w : D → A → ℚ} (h : Cover E w) :
    Live E := by
  intro i
  by_contra miss
  have zero : ∑ j, w i j = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_contra nz
    exact miss ⟨j, h.support i j nz⟩
  have p := h.pay i
  rw [zero] at p
  norm_num at p

-- For a nonempty cut, every temporary slot is available. For the empty
-- cut no temporary neighbor is needed.
def extend (E : D → A → Prop) (k : ℕ) (i : D) : A ⊕ Fin k → Prop
  | .inl j => E i j
  | .inr _ => True

theorem paddedHall (E : D → A → Prop) (k : ℕ)
    (bound : ∀ s : Finset D, s.card ≤ (neighbors E s).card + k) :
    ∃ f : D → A ⊕ Fin k, Function.Injective f ∧ ∀ i, extend E k i (f i) := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective (extend E k)).mp
  intro s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let t := (neighbors E s).disjSum (univ : Finset (Fin k))
  have size : s.card ≤ t.card := by
    simpa only [t, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] using bound s
  refine size.trans (Finset.card_le_card ?_)
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  cases x with
  | inl j =>
    have hj : j ∈ neighbors E s := Finset.inl_mem_disjSum.mp hx
    obtain ⟨i, hi, hij⟩ := (mem_filter.mp hj).2
    exact ⟨i, hi, hij⟩
  | inr b =>
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, hi, trivial⟩

-- Redirect temporary assignments to any allowed slot of that bill.
-- The original injection lands in image(g) ⊕ Fin k, giving a loss bound.
theorem manyUsed (E : D → A → Prop) (live : Live E) :
    ∃ g : D → A, (∀ i, E i (g i)) ∧
      Fintype.card D ≤ (univ.image g).card + deficiency E := by
  classical
  obtain ⟨f, inj, good⟩ := paddedHall E (deficiency E) (cut_le E)
  unfold Live at live
  choose pick ok using live
  let g : D → A := fun i => Sum.elim id (fun _ => pick i) (f i)
  refine ⟨g, ?_, ?_⟩
  · intro i
    cases e : f i with
    | inl j =>
      have h := good i
      rw [e] at h
      have eq : g i = j := by simp [g, e]
      rw [eq]
      exact h
    | inr b =>
      have eq : g i = pick i := by simp [g, e]
      rw [eq]
      exact ok i
  · let t := (univ.image g).disjSum (univ : Finset (Fin (deficiency E)))
    have c : (univ : Finset D).card ≤ t.card := by
      refine Finset.card_le_card_of_injOn f ?_ inj.injOn
      intro i hi
      change f i ∈ (univ.image g).disjSum (univ : Finset (Fin (deficiency E)))
      cases e : f i with
      | inl j =>
        apply Finset.inl_mem_disjSum.mpr
        exact mem_image.mpr ⟨i, hi, by simp [g, e]⟩
      | inr b => exact Finset.inr_mem_disjSum.mpr (mem_univ _)
    simpa only [t, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] using c

def point (g : D → A) (i : D) (j : A) : ℚ := if g i = j then 1 else 0

theorem point_cover {E : D → A → Prop} {g : D → A} (ok : ∀ i, E i (g i)) :
    Cover E (point g) := by
  constructor
  · intro i j
    unfold point
    split <;> norm_num
  · intro i j h
    by_cases e : g i = j
    · rw [← e]
      exact ok i
    · simp [point, e] at h
  · intro i
    simp [point]

-- The first unit at each occupied slot is free. Each further unit is excess.
theorem point_mass (g : D → A) :
    excess (point g) + ((univ.image g).card : ℚ) = (Fintype.card D : ℚ) := by
  classical
  let used := univ.image g
  have count : (used.card : ℚ) = ∑ j : A, if j ∈ used then (1 : ℚ) else 0 := by
    rw [← Finset.sum_filter]
    have h : (univ : Finset A).filter (fun j => j ∈ used) = used := by
      ext j
      simp
    rw [h]
    simp
  change excess (point g) + (used.card : ℚ) = _
  unfold excess
  rw [count, ← Finset.sum_add_distrib]
  calc
    _ = ∑ j : A, ∑ i : D, point g i j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ used
      · obtain ⟨i, hi, he⟩ := mem_image.mp hj
        have one : (1 : ℚ) ≤ ∑ a : D, point g a j := by
          calc
            (1 : ℚ) = point g i j := by simp [point, he]
            _ ≤ ∑ a : D, point g a j := by
              refine Finset.single_le_sum (f := fun a => point g a j) ?_ hi
              intro a _
              unfold point
              split <;> norm_num
        rw [if_pos hj, max_eq_left (sub_nonneg.mpr one)]
        ring
      · have zero : (∑ i : D, point g i j) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have ne : g i ≠ j := fun h => hj (mem_image.mpr ⟨i, hi, h⟩)
          simp [point, ne]
        rw [if_neg hj, zero]
        norm_num
    _ = (Fintype.card D : ℚ) := by
      rw [Finset.sum_comm]
      simp [point]

theorem attained (E : D → A → Prop) (live : Live E) :
    ∃ g : D → A, (∀ i, E i (g i)) ∧ excess (point g) = (deficiency E : ℚ) := by
  obtain ⟨g, ok, size⟩ := manyUsed E live
  refine ⟨g, ok, le_antisymm ?_ (lower (point_cover ok))⟩
  have c : (Fintype.card D : ℚ) ≤ ((univ.image g).card : ℚ) + (deficiency E : ℚ) := by
    exact_mod_cast size
  linarith [point_mass g]

theorem minimumExcess (E : D → A → Prop) (live : Live E) :
    IsLeast (values E) (deficiency E : ℚ) := by
  obtain ⟨g, ok, eq⟩ := attained E live
  refine ⟨⟨point g, point_cover ok, eq⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact lower hw

theorem empty_iff_isolated (E : D → A → Prop) :
    values E = ∅ ↔ Isolated E := by
  constructor
  · intro h
    by_contra no
    have live : Live E := by
      intro i
      by_contra miss
      exact no ⟨i, fun j e => miss ⟨j, e⟩⟩
    have mem := (minimumExcess E live).1
    rw [h] at mem
    exact (show False from mem)
  · rintro ⟨i, hi⟩
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨w, hw, _⟩
    obtain ⟨j, e⟩ := live_of_cover hw i
    exact hi j e

theorem exact_iff (E : D → A → Prop) (v : ℚ) :
    IsLeast (values E) v ↔ Live E ∧ v = (deficiency E : ℚ) := by
  constructor
  · intro h
    obtain ⟨w, hw, _⟩ := h.1
    have live := live_of_cover hw
    exact ⟨live, h.unique (minimumExcess E live)⟩
  · rintro ⟨live, rfl⟩
    exact minimumExcess E live

-- The feasible minimum and the signed Hall maximum coincide precisely
-- when there is no isolated bill. No convention for min ∅ is needed.
theorem min_eq_max_iff (E : D → A → Prop) :
    (IsLeast (values E) (deficiency E : ℚ) ∧
      IsGreatest (Set.range fun s : Finset D =>
        (s.card : ℚ) - (neighbors E s).card) (deficiency E : ℚ)) ↔ ¬ Isolated E := by
  constructor
  · rintro ⟨h, _⟩ iso
    have mem := h.1
    rw [(empty_iff_isolated E).mpr iso] at mem
    exact (show False from mem)
  · intro no
    have live : Live E := by
      intro i
      by_contra miss
      exact no ⟨i, fun j e => miss ⟨j, e⟩⟩
    exact ⟨minimumExcess E live, maximumHall E⟩

theorem isolated_positive (E : D → A → Prop) (iso : Isolated E) :
    0 < deficiency E := by
  obtain ⟨i, hi⟩ := iso
  have n : neighbors E {i} = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨a, ha, e⟩ := (mem_filter.mp hj).2
    have eq : a = i := mem_singleton.mp ha
    subst a
    exact hi j e
  have b := cut_le E {i}
  rw [n, card_empty, card_singleton] at b
  omega

theorem live_of_zero (E : D → A → Prop) (z : deficiency E = 0) : Live E := by
  intro i
  by_contra miss
  have pos := isolated_positive E ⟨i, fun j e => miss ⟨j, e⟩⟩
  omega

def ticketEdge (x r R : ℕ) (i : Bill x r) (j : Slot x r) : Prop :=
  allowed R i.val.1 j.val.1

theorem funding_of_zero (x R : ℕ)
    (h : ∀ r < 6, deficiency (ticketEdge x r R) = 0) :
    funded x 5 6 ∧ BaseCharge x 5 := by
  apply potentialFunding x R
  intro r hr
  let E := ticketEdge x r R
  have z : deficiency E = 0 := h r hr
  have live := live_of_zero E z
  obtain ⟨g, ok, eq⟩ := attained E live
  have cover := point_cover ok
  refine ⟨point g, cover.pos, cover.support, cover.pay, ?_⟩
  rw [eq, z]
  norm_num

end
end WindCap.HallExcess

#print axioms WindCap.HallExcess.maximumHall
#print axioms WindCap.HallExcess.attained
#print axioms WindCap.HallExcess.minimumExcess
#print axioms WindCap.HallExcess.empty_iff_isolated
#print axioms WindCap.HallExcess.exact_iff
#print axioms WindCap.HallExcess.min_eq_max_iff
#print axioms WindCap.HallExcess.isolated_positive
#print axioms WindCap.HallExcess.funding_of_zero
