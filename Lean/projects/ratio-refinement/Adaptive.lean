import Init
namespace Adaptive
theorem exampleRow :
    ([2,-1] : List Int).sum = 1 ∧ ([3,1,-1] : List Int).sum = 3 ∧
    (([2,-1,3,1,-1] : List Int).map (fun z => z*z)).sum = 16 ∧
    (1+3 : Int)^2 - 16 = 0 := by decide
def inside (m i : Nat) := m=3*i+1 ∨ m=3*i+2
theorem doubles (m i : Nat) (h : inside m i) :
    inside (2*m) (2*i) ∨ inside (2*m) (2*i+1) := by
  unfold inside at *
  omega
def m (d : Nat) := 4 * 2^d
theorem occupied (d : Nat) : ∃ i, inside (m d) i := by
  induction d with
  | zero => exact ⟨1,Or.inl rfl⟩
  | succ d ih =>
    obtain ⟨i,hi⟩ := ih
    have e : m (d+1) = 2*m d := by unfold m; rw [Nat.pow_succ]; omega
    rw [e]
    rcases doubles _ _ hi with h|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
def num (n m i : Nat) := m*m*n + i*(i+1)*(9*n)
def den (m i : Nat) := m*(2*i+1)
theorem deficit (n m i : Nat) (h : inside m i) :
    num n m i + 2*n = 3*n*den m i := by
  unfold num den
  rcases h with h|h <;> subst m <;> grind
theorem unresolved (n m i : Nat) (h : inside m i) (hn : m*m ≤ n) :
    (num n m i + den m i - 1) / den m i < 3*n := by
  have hm : 0 < m := by unfold inside at h; omega
  have hd : 0 < den m i := Nat.mul_pos hm (by omega)
  have he : den m i ≤ n := Nat.le_trans (Nat.mul_le_mul_left m (by unfold inside at h; omega : 2*i+1 ≤ m)) hn
  have hf := deficit n m i h
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  omega
theorem longPath (d n : Nat) (hn : m d * m d ≤ n) :
    ∀ k ≤ d, ∃ i, inside (m k) i ∧
      (num n (m k) i + den (m k) i - 1) / den (m k) i < 3*n := by
  intro k hk
  obtain ⟨i,h⟩ := occupied k
  have e : m k ≤ m d := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) hk)
  exact ⟨i,h,unresolved _ _ _ h (Nat.le_trans (Nat.mul_le_mul e e) hn)⟩
theorem overBudget (C n : Nat) (hn : 0 < n) :
    C * Nat.sqrt ((5*n)^2) < n + (5*C+1)*n := by
  have h : Nat.sqrt ((5*n)^2) ≤ 5*n := by
    apply Nat.le_of_not_gt
    intro h
    have hl := Nat.mul_self_lt_mul_self h
    have he := Nat.sqrt_le ((5*n)^2)
    rw [Nat.pow_two] at he hl
    omega
  have hh := Nat.mul_le_mul_left C h
  have e : n + (5*C+1)*n = C*(5*n)+2*n := by grind
  omega
theorem obstruction (C : Nat) :
    ∃ n : Nat, C * Nat.sqrt ((5*n)^2) < n+(5*C+1)*n ∧
    ∀ k ≤ 5*C, ∃ i, inside (m k) i ∧
      (num n (m k) i + den (m k) i - 1) / den (m k) i < 3*n := by
  let a := m (5*C)
  exact ⟨a*a+1, overBudget C _ (by omega), longPath _ _ (Nat.le_succ _)⟩
def shrinks : List Nat → Prop
  | [] => True
  | [_] => True
  | a::b::xs => 4*b ≤ 3*a ∧ shrinks (b::xs)
theorem tailBudget (xs : List Nat) (h : shrinks xs) : xs.sum ≤ 4 * xs.headD 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp; omega
    | cons b ys =>
      rw [shrinks] at h
      have hb := ih h.2
      simp only [List.headD_cons] at hb ⊢
      rw [List.sum_cons]
      omega
end Adaptive
#print axioms Adaptive.obstruction
#print axioms Adaptive.tailBudget

