import Mathlib
open Finset
namespace Reserve08

def funded (a b : ℕ → ℕ) (D S : ℕ) :=
  ∃ f : Fin D ↪ Fin S, ∀ i, a i.val ≤ b (f i).val

theorem rank_test (a b : ℕ → ℕ) (D S : ℕ)
    (ha : Antitone a) (hb : Antitone b) :
    funded a b D S ↔ D ≤ S ∧ ∀ i < D, a i ≤ b i := by
  constructor
  · rintro ⟨f,hf⟩
    have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hcard
    refine ⟨hcard, ?_⟩
    intro i hi
    by_contra! h
    have bound (j : Fin (i+1)) : (f ⟨j.val,lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi⟩).val < i := by
      by_contra! hji
      have h1 := hf ⟨j.val,lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi⟩
      have h2 := hb hji
      have h3 := ha (show j.val ≤ i by omega)
      exact (not_lt_of_ge (h3.trans (h1.trans h2))) h
    let g : Fin (i+1) → Fin i := fun j => ⟨_,bound j⟩
    have inj : Function.Injective g := by
      intro j k he
      have hval : (f ⟨j.val,lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hi⟩).val = (f ⟨k.val,lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) hi⟩).val := congrArg (fun z : Fin i => z.val) he
      have hfin := f.injective (Fin.ext hval)
      exact Fin.ext (congrArg (fun z : Fin D => z.val) hfin)
    have hc := Fintype.card_le_of_injective g inj
    simp at hc
  · rintro ⟨hle,h⟩
    exact ⟨⟨fun i => ⟨i.val, i.isLt.trans_le hle⟩,fun _ _ he => Fin.ext (congrArg (fun z : Fin S => z.val) he)⟩,
      fun i => h i.val i.isLt⟩

theorem reserve_test (low mid high paidLow paidMid paidHigh : ℕ)
    (h : low ≤ paidLow) :
    (paidLow-low + paidMid ≤ mid ∧ paidHigh ≤ high) ↔
    (paidLow+paidMid ≤ low+mid ∧ paidHigh ≤ high) := by omega

theorem finite_budget :
    450 < 588 ∧ 588 ≤ 623 ∧ 623 - 588 = (35 : ℕ) := by decide

theorem pooled_failure (s a b c : ℕ)
    (hs : s = 19784312) (ha : a = 2997483) (hb : b = 248395) (hc : c = 59774) :
    4*a + 16*b + 64*c = s + 5476 ∧
    ¬ Nonempty (Fin (4*a + 16*b + 64*c) ↪ Fin s) := by
  constructor
  · omega
  · rintro ⟨f⟩
    have bound := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at bound
    omega

theorem separate_layers (s a b c : ℕ)
    (hs : s = 19784312) (ha : a = 2997483) (hb : b = 248395) (hc : c = 59774) :
    4*a ≤ s ∧ 16*b ≤ s ∧ 64*c ≤ s := by omega

#print axioms pooled_failure
#print axioms separate_layers
#print axioms rank_test
#print axioms reserve_test
#print axioms finite_budget
end Reserve08
