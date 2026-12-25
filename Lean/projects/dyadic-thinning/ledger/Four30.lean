import Sign30
open Disp23 ArithmeticFunction
namespace Sign30
def same (i j : ℕ) : Prop := i%9=j%9 ∨ i%9+j%9=9
def fourPairs (i j : ℕ) : Prop :=
  (i=7 ∧ j=11) ∨ (i=13 ∧ j=23) ∨ (i=17 ∧ j=19) ∨ (i=23 ∧ j=31)
theorem activeSmall (g i : ℕ) (hn : c (g*i) ≠ 0) :
    i.Coprime 6 ∧ i ≠ 25 := by
  have nz : c i ≠ 0 := by
    intro h
    apply hn
    rw [product,h]
    split <;> simp
  unfold c at nz
  split at nz
  next h =>
    refine ⟨h,?_⟩
    intro e
    subst i
    rw [show 25 = 5^2 by decide,moebius_apply_prime_pow (by decide) (by decide)] at nz
    simp at nz
  next => contradiction
set_option maxHeartbeats 3000000 in
theorem classify (g i j : ℕ) (hi : 2 ≤ i) (hl : i < j) (hj : j < 35)
    (h : j < 2*i) (hs : same i j) (a : c (g*i) ≠ 0) (b : c (g*j) ≠ 0) :
    fourPairs i j := by
  have x := activeSmall g i a
  have y := activeSmall g j b
  have f : ∀ i j : Fin 35, 2 ≤ i.val → i.val < j.val → j.val < 2*i.val →
      (i.val%9=j.val%9 ∨ i.val%9+j.val%9=9) →
      (i.val.Coprime 6 ∧ i.val ≠ 25) → (j.val.Coprime 6 ∧ j.val ≠ 25) →
      ((i.val=7 ∧ j.val=11) ∨ (i.val=13 ∧ j.val=23) ∨ (i.val=17 ∧ j.val=19) ∨
      (i.val=23 ∧ j.val=31)) := by decide +kernel
  exact f ⟨i,by omega⟩ ⟨j,hj⟩ hi hl h hs x y
#print axioms activeSmall
#print axioms classify
end Sign30
