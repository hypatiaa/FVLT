import GarciaRecurrenceAdapter

open GarciaRecurrenceAdapter

private theorem sqrt_at {n k : ℕ} (lo : k*k ≤ n) (hi : n < (k+1)*(k+1)) :
    Nat.sqrt n = k := by
  apply le_antisymm _ (Nat.le_sqrt.2 lo)
  by_contra! h
  have h' : k+1 ≤ Nat.sqrt n := by omega
  exact (Nat.not_le_of_gt hi) ((Nat.mul_le_mul h' h').trans (sqrt_square_le n))

private theorem sqrt_fixtures :
    Nat.sqrt 1 = 1 ∧ Nat.sqrt 2 = 1 ∧ Nat.sqrt 3 = 1 ∧ Nat.sqrt 4 = 2 ∧
    Nat.sqrt 9 = 3 ∧ Nat.sqrt 15 = 3 ∧ Nat.sqrt 16 = 4 ∧ Nat.sqrt 17 = 4 :=
  ⟨sqrt_at (by decide) (by decide), sqrt_at (by decide) (by decide),
   sqrt_at (by decide) (by decide), sqrt_at (by decide) (by decide),
   sqrt_at (by decide) (by decide), sqrt_at (by decide) (by decide),
   sqrt_at (by decide) (by decide), sqrt_at (by decide) (by decide)⟩

example : (cutoff 1, cutoff 4, cutoff 9, cutoff 16) = (1, 1, 2, 2) := by
  obtain ⟨h1, _, _, h4, h9, _, h16, _⟩ := sqrt_fixtures
  norm_num [cutoff, h1, h4, h9, h16]
example : (1 : ℝ) - (3/2 : ℝ) / (2 : ℝ)^1 > 0 := by norm_num
example : (1 : ℝ) - (4 : ℝ) / (2 : ℝ)^2 = 0 := by norm_num
example : (1 : ℝ) - (4 : ℝ) / (2 : ℝ)^3 > 0 := by norm_num

example : IsRecord (fun _ => 0) 1 := by
  norm_num [IsRecord, recordMax, normalized]

example : ∃ r, IsRecord (fun _ => 0) r ∧ r ≤ 16 ∧
    recordMax (fun _ => 0) 16 = normalized (fun _ => 0) r :=
  recordMax_attained_record _ (by decide)

example : weight 4 ≤ weight 16 / 2 := by
  obtain ⟨_, _, _, _, _, _, h16, _⟩ := sqrt_fixtures
  simpa only [h16] using weight_sqrt_half (n := 16) (by decide)
