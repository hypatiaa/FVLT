import Stall
namespace WindCap.Adaptive
open Finset
theorem rescale (x y c : ℚ) (hc : c ≠ 0) : c*x/(c*y) = x/y :=
  mul_div_mul_left _ _ hc

theorem reclips (H U s : ℕ) (h : 0 < H) (q : 0 < s)
    (hover : 2*H < U) (fix : clipScore H U s = s) :
    s = 1 ∧ clipScore H U (4*s) = 1 := by
  have a := (clip_fixed H U s h q).mp fix
  have b : s = 1 := by omega
  refine ⟨b,?_⟩
  rw [b,clipScore]
  have t : 4*1*H / max H U < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  omega

-- One captive unit bill and one flexible unit bill, each slot capacity one.
def unit : ℕ := 1000000000000
def up (a b : ℕ) := (unit*a + b - 1)/b
def raw (z : ℕ × ℕ) :=
  (clipScore (unit/2) (unit + up z.1 (z.1+z.2)) z.1,
   clipScore (unit/2) (up z.2 (z.1+z.2)) z.2)
def step (z : ℕ × ℕ) :=
  if raw z = z then (4*z.1,4*z.2) else raw z
def live (z : ℕ × ℕ) : Prop :=
  z=(2,2) ∨ z=(1,2) ∨ z=(1,1) ∨ z=(4,4) ∨ z=(1,4)
theorem closed {z} (hz : live z) : live (step z) := by
  rcases hz with rfl|rfl|rfl|rfl|rfl <;> unfold live <;> decide
theorem trapped (n : ℕ) :
    let z := step^[n] (2,2)
    (1:ℚ) ≤ 5*z.1/((z.1:ℚ)+z.2) := by
  have h : live (step^[n] (2,2)) := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact closed ih
  generalize step^[n] (2,2) = z at *
  rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num
theorem resetWorks : raw (raw (32,32)) = (4,20) ∧
    5 * up 4 24 < unit ∧ up 20 24 ≤ unit := by decide
#print axioms reclips
#print axioms trapped
#print axioms resetWorks
#print axioms rescale
end WindCap.Adaptive

namespace WindCap
open Finset
-- Compare complete resolution rounds. The index may include every update up to the next stall.
theorem roundFunding (x R : ℕ)
    (cert : ∀ r < 6, ∃ w : ℕ → Bill x r → Slot x r → ℚ,
      (∀ n i j, 0 ≤ w n i j) ∧
      (∀ n i j, w n i j ≠ 0 → allowed R i.val.1 j.val.1) ∧
      (∀ n i, 1 ≤ ∑ j, w n i j) ∧
      ∃ ε : ℚ, 0 < ε ∧ ∀ n, 1 ≤ excess (w n) →
        excess (w (n+1)) + ε ≤ excess (w n)) :
    funded x 5 6 ∧ BaseCharge x 5 := by
  apply potentialFunding x R
  intro r hr
  obtain ⟨w,p,s,a,ε,he,drop⟩ := cert r hr
  suffices ∃ n, excess (w n) < 1 by
    obtain ⟨n,h⟩ := this
    exact ⟨w n,p n,s n,a n,h⟩
  by_contra! h
  have bound (n : ℕ) : excess (w n) + n*ε ≤ excess (w 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith [drop n (h n)]
  obtain ⟨n,hn⟩ := exists_nat_gt (excess (w 0)/ε)
  linarith [(div_lt_iff₀ he).mp hn,bound n,h n]
#print axioms roundFunding
end WindCap
