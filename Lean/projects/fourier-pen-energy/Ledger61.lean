import Mathlib
namespace Ledger61
def fee (s c : ℤ) := max s 0 + max c 0
/-- Each step removes a pair from the CURRENT set, so neither endpoint can reappear.
D is the signed change of the ordered shared contribution, old minus new. -/
inductive Walk (w : ℕ → ℤ) (share : Finset ℕ → ℤ) :
    Finset ℕ → Finset ℕ → ℕ → ℤ → Prop
| stop (A) : Walk w share A A 0 0
| step {A B : Finset ℕ} {a b k : ℕ} {D : ℤ}
    (ha : a ∈ A) (hb : b ∈ A) (ne : a ≠ b) (opp : w a + w b = 0)
    (rest : Walk w share ((A.erase a).erase b) B k D) :
    Walk w share A B (k+1) (share A - share ((A.erase a).erase b) + D)

open Finset
def cross (w : ℕ → ℤ) (A : Finset ℕ) : ℤ := (∑ i ∈ A, w i)^2 - A.card
variable {w : ℕ → ℤ} {share : Finset ℕ → ℤ}
    {A B : Finset ℕ} {k : ℕ} {D : ℤ}
theorem account (h : Walk w share A B k D) :
    B ⊆ A ∧ B.card + 2*k = A.card ∧
    (∑ i ∈ B, w i) = ∑ i ∈ A, w i ∧ share B = share A - D := by
  induction h with
  | stop => simp
  | @step A B a b k D ha hb ne opp rest ih =>
    have hb' : b ∈ A.erase a := mem_erase.mpr ⟨ne.symm,hb⟩
    refine ⟨ih.1.trans ((erase_subset _ _).trans (erase_subset _ _)),?_,?_,?_⟩
    · have h1 := card_erase_add_one ha
      have h2 := card_erase_add_one hb'
      omega
    · rw [ih.2.2.1]
      linarith [add_sum_erase A w ha, add_sum_erase (A.erase a) w hb']
    · omega
theorem shifted (h : Walk w share A B k D) :
    cross w B = cross w A + 2*k := by
  obtain ⟨_,hc,hs,_⟩ := account h
  unfold cross
  rw [hs]
  omega
theorem ledger (h : Walk w share A B k D) :
    fee (share B) (cross w B - share B) =
    max (share A - D) 0 + max ((cross w A - share A) + D + 2*k) 0 := by
  unfold fee
  rw [(account h).2.2.2, shifted h]
  congr 2
  ring
theorem pooled_floor (h : Walk w share A B k D) :
    max (cross w A + 2*k) 0 ≤ fee (share B) (cross w B - share B) := by
  rw [← shifted h]
  unfold fee
  omega
theorem zero_iff (h : Walk w share A B k D) :
    fee (share B) (cross w B - share B) = 0 ↔
    share A ≤ D ∧ D ≤ share A - cross w A - 2*k := by
  rw [ledger h]
  omega
#print axioms account
#print axioms ledger
#print axioms pooled_floor
#print axioms zero_iff
end Ledger61
