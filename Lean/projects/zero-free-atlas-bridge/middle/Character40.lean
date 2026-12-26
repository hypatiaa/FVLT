import Parity40
open Finset
namespace Occupation
theorem characterHalf {T : ℕ} [NeZero T] (χ : DirichletCharacter ℤ T) (hne : χ ≠ 1)
    (X : ℕ) : ∀ r < 2, |total (fun n => χ n) X - 2*part (fun n => χ n) X r| ≤
       2*(T : ℤ)*X.sqrt := by
  apply eitherHalf _ T (Nat.pos_of_ne_zero (NeZero.ne T))
  · intro n
    simp
  · rw [← MulChar.sum_eq_zero_of_ne_one hne]
    apply sum_bij (fun (n : ℕ) _ => (n : ZMod T))
    · simp
    · intro i hi j hj e
      simpa [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)]
        using congrArg ZMod.val e
    · exact fun a _ => ⟨a.val,mem_range.mpr (ZMod.val_lt a),ZMod.natCast_zmod_val a⟩
    · intros; rfl
  · intro n
    by_cases z : χ n = 0
    · simp [z]
    have h := (MulChar.apply_ne_zero_iff.mp z).map χ
    rcases Int.isUnit_iff.mp h with a|a <;> simp [a]
  · intro m n
    simp
#print axioms characterHalf
theorem crossParity {T : ℕ} [NeZero T] (χ : DirichletCharacter ℤ T) (hne : χ ≠ 1)
    (X : ℕ) :
    |part (fun n => χ n) X 0| + |part (fun n => χ n) X 1| =
      max |total (fun n => χ n) X| |alt (fun n => χ n) X| ∧
    |part (fun n => χ n) X 0| + |part (fun n => χ n) X 1| ≤
      max |total (fun n => χ n) X| (2*(T : ℤ)*X.sqrt) := by
  let f : ℕ → ℤ := fun n => χ n
  have p := characterHalf χ hne X 0 (by decide)
  obtain ⟨e,a⟩ := identities f X
  change |total f X - 2*part f X 0| ≤ _ at p
  rw [e] at p
  have z (x y : ℤ) : |x| + |y| = max |x+y| |x-y| := by
    simp only [abs_eq_max_neg]
    omega
  change |part f X 0| + |part f X 1| = max |total f X| |alt f X| ∧
      |part f X 0| + |part f X 1| ≤ max |total f X| _
  rw [e,a,z]
  refine ⟨rfl,max_le_max le_rfl ?_⟩
  rw [abs_le] at p ⊢
  omega
#print axioms crossParity
end Occupation
