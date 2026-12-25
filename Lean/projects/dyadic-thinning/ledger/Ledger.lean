import Joint
open Finset
namespace Ledger
structure Packet where
  row : ℕ
  phase : Fin 36
  value : ℤ
variable {I : Type} [Fintype I] [DecidableEq I]
def S (p : I → Packet) (d : ℕ) (i : Fin 36) :=
  ∑ t, if (p t).row = d ∧ (p t).phase = i then (p t).value else 0
def count (p : I → Packet) (d k : ℕ) :=
  ∑ t, if (p t).row = d ∧ 2^k < (p t).value.natAbs ∧
     (p t).value.natAbs ≤ 2^(k+1) then 1 else (0 : ℕ)
def A (p : I → Packet) (rows : Finset ℕ) := ∑ d ∈ rows, (count p d 4)^2
def B (p : I → Packet) (rows ks : Finset ℕ) :=
  ∑ d ∈ rows, ∑ k ∈ ks, 4^(k-4) * (count p d k)^2
def gap (p : I → Packet) (rows ks : Finset ℕ) := (B p rows ks : ℤ) - A p rows
structure Pairing (p : I → Packet) where
  f : Equiv.Perm I
  inv : Function.Involutive f
  opp : ∀ t, f t ≠ t → (p (f t)).row = (p t).row ∧
    (p (f t)).phase = (p t).phase ∧ (p (f t)).value = -(p t).value
variable (p : I → Packet) (e : Pairing p)
omit [DecidableEq I] in
theorem unchanged (rows ks : Finset ℕ) :
    S (p ∘ e.f) = S p ∧ count (p ∘ e.f) = count p ∧
    A (p ∘ e.f) rows = A p rows ∧ B (p ∘ e.f) rows ks = B p rows ks ∧
    gap (p ∘ e.f) rows ks = gap p rows ks := by
  have c : count (p ∘ e.f) = count p := by
    funext d k
    exact Equiv.sum_comp e.f (fun t => if (p t).row = d ∧ 2^k < (p t).value.natAbs ∧
      (p t).value.natAbs ≤ 2^(k+1) then 1 else (0 : ℕ))
  refine ⟨?_, c, ?_, ?_, ?_⟩
  · funext d i
    exact Equiv.sum_comp e.f (fun t => if (p t).row = d ∧ (p t).phase = i then (p t).value else 0)
  all_goals simp only [gap, A, B, c]
theorem pairedZero (d : ℕ) (i : Fin 36) :
    S p d i = ∑ t, if e.f t = t then
      (if (p t).row = d ∧ (p t).phase = i then (p t).value else 0) else 0 := by
  let g := fun t => if (p t).row = d ∧ (p t).phase = i then (p t).value else 0
  let r := fun t => if e.f t = t then g t else 0
  have h (t : I) : g t + g (e.f t) = r t + r t := by
    by_cases w : e.f t = t
    · simp [r,w]
    obtain ⟨a,b,c⟩ := e.opp t w
    simp [r,g,w,a,b,c]; split <;> simp
  have z := sum_congr (s₁ := (univ : Finset I)) rfl (fun t _ => h t)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp e.f g] at z
  change (∑ t, g t) = ∑ t, r t
  omega
theorem erasedBills (n r k : ℕ) (hr : r ≤ n) :
    4^(k-4)*(n-r)^2 + 4^(k-4)*r*(2*n-r) = 4^(k-4)*n^2 := by
  rw [mul_assoc, ← mul_add, WindCap.Gram.reserveLoss n r hr]
theorem oldGap : (24004268 : ℤ) - 20901731 = 3102537 := by decide
#print axioms unchanged
#print axioms pairedZero
#print axioms erasedBills
#print axioms oldGap
end Ledger
