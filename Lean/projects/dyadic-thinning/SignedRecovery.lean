import Dyadic
import PhaseReuse
open Finset
namespace WindCap.Recovery
noncomputable section
def kept (x : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ d ∈ Icc 1 (ht x) \ P, ((layer x d 4).card : ℝ)^2
def removed (x : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ d ∈ P, ((layer x d 4).card : ℝ)^2

variable (x : ℕ) (P : Finset ℕ) (sub : P ⊆ Icc 1 (ht x))
include sub
theorem split : kept x P + removed x P = Q x 4 :=
  Finset.sum_sdiff sub
theorem exactGap :
    (4*Q x 5 - kept x P) - (4*Q x 5 - Q x 4) = removed x P := by
  linarith [split x P sub]
theorem noExact (d : ℕ) (h : d ∈ P) (pos : 0 < (layer x d 4).card) :
    4*Q x 5 - Q x 4 < 4*Q x 5 - kept x P := by
  have a : 0 < removed x P := by
    unfold removed
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨d,h,by positivity⟩
  linarith [exactGap x P sub]

theorem transfer {D J : Type} [Fintype D] [Fintype J] [DecidableEq J]
    (e : D → Finset J) (demand : (Fintype.card D : ℝ) = 4 * Q x 5)
    (supply : (Fintype.card J : ℝ) ≤ kept x P)
    (hall : ∀ s : Finset D, s.card ≤ (s.biUnion e).card) :
    4 * Q x 5 ≤ Q x 4 := by
  have cap := (SingleBill.capacity e 1).mpr (by simpa using hall)
  obtain ⟨f,inj,_⟩ := cap
  have h : Fintype.card D ≤ Fintype.card J := by
    simpa using Fintype.card_le_of_injective f inj
  have a : (Fintype.card D : ℝ) ≤ Fintype.card J := by exact_mod_cast h
  have b : 0 ≤ removed x P := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith [split x P sub]
def bandVec (x d : ℕ) : Space := ∑ n ∈ layer x d 4, packet x d n
def part (x : ℕ) (s : Finset ℕ) : Space := ∑ d ∈ s, bandVec x d
theorem corrected :
    part x (Icc 1 (ht x) \ P) + part x P = part x (Icc 1 (ht x)) :=
  Finset.sum_sdiff sub
theorem exactIff :
    part x (Icc 1 (ht x) \ P) = part x (Icc 1 (ht x)) ↔
    ∀ i : Fin 36, part x P i = 0 := by
  have a := corrected x P sub
  constructor
  · intro h
    rw [h] at a
    have z : part x P = 0 := add_left_cancel (a.trans (add_zero _).symm)
    intro i
    rw [z]; rfl
  · intro h
    have z : part x P = 0 := by ext i; exact h i
    rwa [z,add_zero] at a
theorem uniqueCorrection (c : Space)
    (eq : part x (Icc 1 (ht x) \ P) + c = part x (Icc 1 (ht x))) :
    c = part x P := add_left_cancel (eq.trans (corrected x P sub).symm)
end
end WindCap.Recovery
open WindCap.Recovery
#print axioms WindCap.Recovery.split
#print axioms exactGap
#print axioms noExact
#print axioms transfer
#print axioms corrected
#print axioms exactIff
#print axioms uniqueCorrection
