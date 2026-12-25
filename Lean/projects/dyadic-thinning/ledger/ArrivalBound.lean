import FluxDirection
open Finset
namespace SignedBalance
theorem eventBound (s : Finset ℕ) (w : ℕ → V) (c : ℕ)
    (small : ∀ b ∈ s, mag (w b) ≤ c) : mag (readout s w) ≤ (s.card : ℝ)*c := by
  induction s using Finset.induction_on with
  | empty => simp [readout,mag,E]
  | @insert b s hb ih =>
    have he : readout (insert b s) w = w b + readout s w := by
      funext i
      simp [readout,hb]
    rw [he,card_insert_of_notMem hb]
    push_cast
    have t := ih (fun a ha => small a (mem_insert_of_mem ha))
    have u := small b (mem_insert_self _ _)
    exact (triangle _ _).trans (by linarith)
theorem counted (v m a d : V) (u r s t : ℕ)
    (hm : mag m ≤ 2*r) (ha : mag a ≤ s) (hd : mag d ≤ t)
    (budget : mag v + (2*r+s+t:ℕ) ≤ Real.sqrt u) :
    E (v+(m+a-d)) ≤ (u:ℤ) := by
  apply fluxBound v _ m a d u rfl
  unfold K
  push_cast at budget
  linarith

theorem arrival (A B : Finset ℕ) (z : ℕ → V) (u : ℕ)
    (small : ∀ b ∈ B \ A, mag (z b) ≤ 1)
    (budget : mag (readout (A ∩ B) z) + ((B \ A).card : ℝ) ≤ Real.sqrt u) :
    E (readout B z) ≤ (u:ℤ) := by
  have he : readout B z = readout (A ∩ B) z + readout (B \ A) z := by
    funext i
    rw [inter_comm]
    exact (sum_inter_add_sum_sdiff B A (fun b => z b i)).symm
  have cnt : mag (readout (B \ A) z) ≤ ((B \ A).card : ℝ) := by
    simpa using eventBound (B \ A) z 1 (by simpa using small)
  have f : mag (readout B z) ≤ Real.sqrt u := by
    rw [he]
    exact (triangle _ _).trans (by linarith)
  have h := (Real.sqrt_le_sqrt_iff (show (0:ℝ) ≤ u by positivity)).mp f
  exact_mod_cast h
#print axioms eventBound
#print axioms counted
#print axioms arrival
end SignedBalance
