import Mathlib

namespace Branch12

theorem reciprocal_exit (d e n X : ℕ) (hn : 0 < n) (hd : 0 < d)
    (hl : n < e) (h : n*d*e ≤ X) :
    n < X / (d*n) := by
  apply lt_of_lt_of_le hl
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < d*n)).mpr
    (by rw [show e*(d*n) = n*d*e by ring]; exact h)

theorem child_clock (X D : ℕ) (hd : 0 < D) :
    2*X / D = 2*(X / D) ∨ 2*X / D = 2*(X / D) + 1 := by
  have lo : 2*(X/D) ≤ 2*X / D := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self X D)
  have hi : 2*X / D < 2*(X/D) + 2 := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have t := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (X/D))
    nlinarith
  omega

theorem survives (u v T : ℤ) (h : 2*T < |u+v|) :
    T < |u| ∨ T < |v| := by
  by_contra! z
  linarith [abs_add_le u v, z.1, z.2]

theorem missed_band (u v T : ℤ) (h : 2*T < |u+v|)
    (hu : ¬ (T < |u| ∧ |u| ≤ 2*T)) (hv : ¬ (T < |v| ∧ |v| ≤ 2*T)) :
    2*T < |u| ∨ 2*T < |v| := by
  rcases survives u v T h with a | b
  · exact Or.inl (lt_of_not_ge fun c => hu ⟨a,c⟩)
  · exact Or.inr (lt_of_not_ge fun c => hv ⟨b,c⟩)

theorem ordered_lift {α β : Type} (f : α → β) (hf : Function.Injective f) :
    Function.Injective (fun p : α × α => (f p.1, f p.2)) := by
  intro p q h
  exact Prod.ext (hf (congrArg Prod.fst h)) (hf (congrArg Prod.snd h))

theorem direct_balance (a b : ℕ) :
    (2*a)^2 ≤ b^2 ↔ 2*a ≤ b := by
  constructor
  · intro h
    by_contra! z
    nlinarith
  · intro h
    exact Nat.pow_le_pow_left h 2

theorem reserve_injection (L M H A B C : ℕ) (h : C + (A-L) + (B-M) ≤ H) :
    ∃ f : Fin (A+B+C) → Fin (L+M+H), Function.Injective f ∧
      (∀ i, i.val < A → (f i).val < L ∨ L+M ≤ (f i).val) ∧
      (∀ i, A ≤ i.val → i.val < A+B → L ≤ (f i).val) ∧
      (∀ i, A+B ≤ i.val → L+M ≤ (f i).val) := by
  let g := fun i : ℕ =>
    if i < A then (if i < L then i else L+M+C+(i-L))
    else if i < A+B then (if i-A < M then L+(i-A) else L+M+C+(A-L)+(i-A-M))
    else L+M+(i-A-B)
  have hg (i : Fin (A+B+C)) : g i.val < L+M+H := by
    unfold g
    split_ifs <;> omega
  refine ⟨fun i => ⟨g i.val, hg i⟩, ?_, ?_, ?_, ?_⟩
  · intro i j he
    have heq : g i.val = g j.val := congrArg Fin.val he
    apply Fin.ext
    unfold g at heq
    split_ifs at heq <;> omega
  · intro i hi
    change g i.val < L ∨ L+M ≤ g i.val
    unfold g
    split_ifs <;> omega
  · intro i hi hi'
    change L ≤ g i.val
    unfold g
    split_ifs <;> omega
  · intro i hi
    change L+M ≤ g i.val
    unfold g
    split_ifs <;> omega

theorem example_reserve :
    ∃ f : Fin (1816+0+268) → Fin (1080+148+1871), Function.Injective f := by
  obtain ⟨f, hf, _⟩ := reserve_injection 1080 148 1871 1816 0 268 (by decide)
  exact ⟨f, hf⟩

end Branch12

#print axioms Branch12.reserve_injection
#print axioms Branch12.example_reserve

#print axioms Branch12.reciprocal_exit
#print axioms Branch12.child_clock
#print axioms Branch12.survives
#print axioms Branch12.missed_band
#print axioms Branch12.ordered_lift
#print axioms Branch12.direct_balance
