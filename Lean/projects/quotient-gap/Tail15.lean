import Mathlib

namespace Tail15

theorem clock_two (x d e : ℕ) (hd : 2*x < d*d) (hde : d < e)
    (he : e*e ≤ 3*x) : 6*x/(d*e) = 2 := by
  have hp : 0 < d*e := by
    have h : 0 < d := by nlinarith
    have : 0 < e := by omega
    positivity
  have h₁ : 2 ≤ 6*x/(d*e) := (Nat.le_div_iff_mul_le hp).mpr (by nlinarith)
  have h₂ : 6*x/(d*e) < 3 := (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith)
  omega

theorem first_hit (f : ℕ → ℕ) (m t : ℕ) (hz : f 0 = 0)
    (hs : ∀ i < m, f (i+1) ≤ f i + 1) (ht : 0 < t) (hm : t ≤ f m) :
    ∃ i < m, f (i+1) = t ∧ f i < t := by
  have h : ∃ i, t ≤ f i := ⟨m,hm⟩
  have a := Nat.find_spec h
  have b := Nat.find_min' h hm
  generalize he : Nat.find h = k at a b
  cases k with
  | zero => omega
  | succ i =>
    have lo : f i < t := by
      by_contra! hi
      have hh := Nat.find_min' h hi
      omega
    have := hs i b
    exact ⟨i,b,by omega,lo⟩

theorem guaranteed_slots (f : ℕ → ℕ) (m : ℕ) (hz : f 0 = 0)
    (hs : ∀ i < m, f (i+1) ≤ f i + 1) (hm : 32 ≤ f m) :
    16 ≤ ((Finset.range m).filter (fun i => 16 < f (i+1) ∧ f (i+1) ≤ 32)).card := by
  let S := (Finset.range m).filter (fun i => 16 < f (i+1) ∧ f (i+1) ≤ 32)
  have sub : Finset.Icc 17 32 ⊆ S.image (fun i => f (i+1)) := by
    intro t ht
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp ht
    obtain ⟨i,hi,eq,_⟩ := first_hit f m t hz hs (by omega) (by omega)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hi,by omega⟩,eq⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Nat.card_Icc] at h
  exact h

theorem sign_step (a w : ℤ) (hw : |w| ≤ 1) :
    (a+w).natAbs ≤ a.natAbs + 1 := by
  rw [abs_eq_max_neg] at hw
  omega

theorem signed_slots (p : ℕ → ℤ) (m : ℕ) (hz : p 0 = 0)
    (step : ∀ i < m, |p (i+1) - p i| ≤ 1) (hm : 32 ≤ (p m).natAbs) :
    16 ≤ ((Finset.range m).filter
      (fun i => 16 < (p (i+1)).natAbs ∧ (p (i+1)).natAbs ≤ 32)).card := by
  apply guaranteed_slots (fun i => (p i).natAbs) m (by simp [hz]) _ hm
  intro i hi
  simpa using sign_step (p i) (p (i+1) - p i) (step i hi)

theorem paired_tail (old new : Finset ℕ) (p : ℕ → ℤ) (w : ℤ) (T : ℕ)
    (keep : ∀ i ∈ new, T < (p i + w - w).natAbs → i ∈ old) :
    (new.filter (fun i => T < (p i + w - w).natAbs ∧ (p i + w - w).natAbs ≤ 2*T)).card ≤
    (old.filter (fun i => T < (p i).natAbs ∧ (p i).natAbs ≤ 2*T)).card := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨h,a,b⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨keep i h a, by simpa using And.intro a b⟩

theorem enters_band (p T : ℤ) (ht : 0 < T) :
    ((¬ (T < |p| ∧ |p| ≤ 2*T)) ∧ T < |p+1| ∧ |p+1| ≤ 2*T) ↔
      p = T ∨ p = -2*T-1 := by
  simp only [abs_eq_max_neg]
  omega

theorem leaves_band (p T : ℤ) (ht : 0 < T) :
    ((T < |p| ∧ |p| ≤ 2*T) ∧ ¬ (T < |p+1| ∧ |p+1| ≤ 2*T)) ↔
      p = 2*T ∨ p = -T-1 := by
  simp only [abs_eq_max_neg]
  omega

end Tail15

#print axioms Tail15.enters_band
#print axioms Tail15.leaves_band

#print axioms Tail15.clock_two
#print axioms Tail15.first_hit
#print axioms Tail15.guaranteed_slots
#print axioms Tail15.sign_step
#print axioms Tail15.signed_slots
#print axioms Tail15.paired_tail
