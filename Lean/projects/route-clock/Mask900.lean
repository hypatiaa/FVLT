import Shift900
namespace Shift900
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

abbrev Axis := Fin 3 × Fin 2
def prime (i : Axis) : ℕ := ![2,3,5] i.1
def bit (x : Room) (i : Axis) : Bool := decide (prime i ^ (i.2.val + 1) ∣ label x)
def ex (x : Room) (i : Fin 3) : Fin 3 := ![x.1,x.2.1,x.2.2] i

theorem bits : ∀ x : Room, ∀ i : Axis, bit x i = decide (i.2.val < (ex x i.1).val) := by
  decide +kernel

theorem masks_meet : ∀ x y : Room, ∀ i : Axis, bit (x ⊓ y) i = (bit x i && bit y i) := by
  decide +kernel
theorem masks_join : ∀ x y : Room, ∀ i : Axis, bit (x ⊔ y) i = (bit x i || bit y i) := by
  decide +kernel
theorem masks_injective : Function.Injective bit := by
  intro x y h
  have hi : ∀ a b : Room, (∀ i : Axis, bit a i = bit b i) → a = b := by decide +kernel
  exact hi x y (congrFun h)

def mass (x : Room) (i : Axis) := if bit x i then Real.log (prime i) else 0

theorem mass_label (x : Room) : v x = ∑ i : Axis, mass x i := by
  have h : ∀ y : Room, label y = ∏ i : Axis, (if bit y i then prime i else 1) := by
    decide +kernel
  rw [v,h, Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i _
    unfold mass
    split <;> simp
  · intro i _
    have hp : ∀ j : Axis, prime j ≠ 0 := by decide +kernel
    split <;> simp [hp]

theorem gain (x y : Room) (h : x ≤ y) :
    v y - v x = ∑ i : Axis, if bit y i ≠ bit x i then Real.log (prime i) else 0 := by
  rw [mass_label, mass_label, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he := masks_meet x y i
  rw [inf_eq_left.mpr h] at he
  unfold mass
  cases hx : bit x i <;> cases hy : bit y i <;> simp_all
end
end Shift900
