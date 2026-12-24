import SingleRosette
open Finset
namespace SingleBill.Phase
variable {I J : Type}
def touches (a b : Finset ℕ) : Prop := ∃ d ∈ a, d ∈ b
def reaches (hot : Finset ℕ) (bills : J → Finset ℕ) (safe : J → Prop) (k : ℕ) :=
  ∃ j, safe j ∧ (bills j).card ≤ k ∧ touches hot (bills j)

-- The search can be indexed by bills. The active population still matters.
theorem byBill (hot : Finset ℕ) (bills : J → Finset ℕ) (safe : J → Prop) (k : ℕ) :
    reaches hot bills safe k ↔
    ∃ d ∈ hot, ∃ j, d ∈ bills j ∧ safe j ∧ (bills j).card ≤ k := by
  constructor
  · rintro ⟨j,h,c,d,a,b⟩
    exact ⟨d,a,j,b,h,c⟩
  · rintro ⟨d,a,j,b,h,c⟩
    exact ⟨j,h,c,d,a,b⟩

theorem noPredictor {X S : Type} (support : X → S) (price : X → ℕ)
    (x y : X) (same : support x = support y) (diff : price x ≠ price y) :
    ¬ ∃ f : S → ℕ, ∀ z, price z = f (support z) := by
  rintro ⟨f,h⟩
  exact diff ((h x).trans ((congrArg f same).trans (h y).symm))

variable [DecidableEq J]
theorem phaseInvariant {P : Type} (exit : P → I → Finset J) (p q : P)
    (fixed : ∀ i, exit p i = exit q i) (C : ℕ) :
    CanAssign (exit p) C ↔ CanAssign (exit q) C := by rw [funext fixed]

theorem restrictAssignment {K : Type} (exit : I → Finset J) (keep : K ↪ I)
    (C : ℕ) (h : CanAssign exit C) : CanAssign (exit ∘ keep) C := by
  obtain ⟨f,hf,ok⟩ := h
  exact ⟨f ∘ keep,hf.comp keep.injective,fun i => ok (keep i)⟩

theorem signedPairs (paired : Finset I) (flip : I → I) (w : I → ℂ)
    (closed : ∀ i ∈ paired, flip i ∈ paired)
    (inv : ∀ i ∈ paired, flip (flip i) = i)
    (opp : ∀ i ∈ paired, w (flip i) = -w i) :
    ∑ i ∈ paired, w i = 0 := by
  have e : ∑ i ∈ paired, w i = -∑ i ∈ paired, w i := by
    rw [← Finset.sum_neg_distrib]
    exact sum_bij' (fun i _ => flip i) (fun i _ => flip i) closed closed inv inv
      (fun i hi => by rw [opp i hi,neg_neg])
  have q : (2:ℂ) * (∑ i ∈ paired, w i) = 0 := by rw [two_mul,← sub_neg_eq_add,← e,sub_self]
  exact (mul_eq_zero.mp q).resolve_left (by norm_num)

theorem oppositeCost (u a b : ℂ) (hu : u ≠ 0) :
    u*a + (-u)*b = 0 ↔ a=b := by
  rw [neg_mul,←sub_eq_add_neg,←mul_sub,mul_eq_zero,sub_eq_zero,or_iff_right hu]
-- Exact radius-three rule for a prime hot row, where w counts distinct prime factors.
def incident (w : ℕ → ℕ) (p d : ℕ) :=
  p%6=d%6 ∧ 3*p ≤ 2*d+2 ∧ w p ≤ w d ∧ w p+w d ≤ 3+2*w (Nat.gcd p d)
theorem primeRule {p d : ℕ} (hp : Nat.Prime p) (w : ℕ → ℕ)
    (wp : w p = 1) (w1 : w 1 = 0) :
    incident w p d ↔ p%6=d%6 ∧ 3*p ≤ 2*d+2 ∧ 1 ≤ w d ∧
      (w d ≤ 2 ∨ (p ∣ d ∧ w d ≤ 4)) := by
  unfold incident
  by_cases h : p ∣ d
  · rw [Nat.gcd_eq_left h,wp]
    simp only [h,true_and]
    omega
  · have g : Nat.gcd p d = 1 := (hp.coprime_iff_not_dvd.mpr h).gcd_eq_one
    rw [g,w1,wp]
    simp only [h,false_and,or_false]
    omega

theorem sameSign (u : I → ℤ) (h : ∀ i, u i = -1) (i j : I) :
    u i ≠ -u j := by rw [h i,h j]; decide

theorem unequalHeights (f : ℕ → ℕ → ℕ)
    (first : f 97103 283 = 1) (second : f 108631 283 = 2) :
    ¬ ∃ price : ℕ → ℕ, ∀ h p, f h p = price p := by
  rintro ⟨price,e⟩
  rw [e] at first second
  omega
-- A common exit-dependent multiplier may be arbitrary, including a phase.
theorem preserveReadout [DecidableEq I] {K : Type} (E : I → K) (g : K → ℂ)
    (allRows paired : Finset I) (sub : paired ⊆ allRows)
    (flip : I → I) (w : I → ℂ)
    (closed : ∀ i ∈ paired, flip i ∈ paired)
    (inv : ∀ i ∈ paired, flip (flip i) = i)
    (same : ∀ i ∈ paired, E (flip i) = E i)
    (opp : ∀ i ∈ paired, w (flip i) = -w i) :
    ∑ i ∈ allRows, w i*g (E i) = ∑ i ∈ allRows \ paired, w i*g (E i) := by
  classical
  have z := signedPairs paired flip (fun i => w i*g (E i)) closed inv
    (fun i hi => by rw [opp i hi,same i hi,neg_mul])
  simpa only [z,add_zero] using
    (Finset.sum_sdiff sub (f := fun i => w i*g (E i))).symm
theorem squareSurvives (a : ℤ) (h : a ≠ 0) :
    a + (-a) = 0 ∧ 0 < a^2 + (-a)^2 := by
  exact ⟨add_neg_cancel _, by positivity⟩
end SingleBill.Phase
open SingleBill.Phase
#print axioms byBill
#print axioms noPredictor
#print axioms phaseInvariant
#print axioms restrictAssignment
#print axioms signedPairs
#print axioms oppositeCost
#print axioms primeRule
#print axioms sameSign
#print axioms unequalHeights
#print axioms preserveReadout
#print axioms squareSurvives
