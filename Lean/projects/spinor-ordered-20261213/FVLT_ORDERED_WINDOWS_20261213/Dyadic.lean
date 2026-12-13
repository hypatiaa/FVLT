import Band

/-! Why the k=2 transfer alone buys no saving at the dyadic threshold.
No maximizing family, cancellation hypothesis, or asymptotic input. -/
namespace FVLT.Windows
open ClippedFaces720720 Matrix

private theorem separation : ∀ i j k : Vertex,
    divisor i ∣ divisor k → divisor k ∣ divisor j →
    4 * divisor i > divisor j → i = j ∧ k = j := by decide +kernel

private theorem diag_one : ∀ i : Vertex, mob i i = 1 := by
  unfold mob
  simp only [Matrix.of_apply]
  decide +kernel

private theorem pos : ∀ i : Vertex, 0 < divisor i := by decide

theorem small_entry (X m : ℕ) (i j : Vertex) (h : divisor j < 4 * divisor i) :
    cut X m i j = gate X m i j := by
  unfold cut
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [gate, Matrix.mul_diagonal, Matrix.diagonal_apply]
    have hz : zeta j j = 1 := by simp [zeta]
    rw [hz, mul_one]
    by_cases e : i = j
    · subst i
      rw [diag_one, one_mul]
      simp
    · have hd : ¬ divisor i ∣ divisor j :=
        fun hd => e (separation i j j hd dvd_rfl h).1
      simp [mob, hd, e]
  · intro k _ hne
    rw [gate, Matrix.mul_diagonal]
    by_cases hd : divisor i ∣ divisor k
    · have hn : ¬ divisor k ∣ divisor j :=
        fun he => hne (separation i j k hd he h).2
      simp [zeta, hn]
    · simp [mob, hd]
  · simp

private theorem gate_zero (X m : ℕ) (i j : Vertex) (h : 2 * divisor i ≤ divisor j) :
    gate X m i j = 0 := by
  have hne : i ≠ j := by
    intro e
    subst j
    have := pos i
    omega
  simp [gate, hne]

theorem one_window (X m : ℕ) :
    w1 divisor 2 (cut X m) = gate X m - cut X m := by
  apply Matrix.ext
  intro i j
  simp only [w1, fast, of_apply, Matrix.neg_apply, Matrix.sub_apply, pow_one]
  split
  · rename_i h
    rw [gate_zero X m i j h, zero_sub]
  · rw [small_entry X m i j (by omega), sub_self, neg_zero]

private theorem second_raw (X m : ℕ) :
    r2 divisor 2 (cut X m) = (2:ℤ) • (gate X m * cut X m) - cut X m := by
  rw [r2, one_window, zsmul_eq_mul, Int.cast_ofNat, mul_assoc 2, sub_mul, cut_bit]
  noncomm_ring

theorem two_window (X m : ℕ) :
    w2 divisor 2 (cut X m) = gate X m - r2 divisor 2 (cut X m) := by
  apply Matrix.ext
  intro i j
  simp only [w2, fast, of_apply, Matrix.neg_apply, Matrix.sub_apply]
  split
  · rename_i h
    have hh : 2 * divisor i ≤ divisor j := by norm_num at h; omega
    rw [gate_zero X m i j hh, zero_sub]
  · rename_i h
    norm_num at h
    have ht : (gate X m * cut X m) i j = gate X m i j := by
      calc
        _ = (gate X m * gate X m) i j := by
          unfold gate
          rw [Matrix.diagonal_mul, Matrix.diagonal_mul, small_entry X m i j h]
          rfl
        _ = _ := by rw [gate_bit]
    rw [second_raw, Matrix.sub_apply, Matrix.smul_apply, ht, small_entry X m i j h,
      smul_eq_mul]
    ring

theorem third_raw (X m : ℕ) : r3 divisor 2 (cut X m) = cut X m := by
  rw [r3, one_window, two_window, second_raw, zsmul_eq_mul, Int.cast_ofNat]
  simp only [cut_bit, mul_assoc, sub_mul]
  noncomm_ring

/-- The two terms are exactly 3 times and minus twice the SAME signed entry. -/
theorem dyadic_no_saving (X m : ℕ) :
    let M := cut X m
    (w2 divisor 2 M * (6*M - 3)) 0 15 = 3 * M 0 15 ∧
    2 * w3 divisor 2 M 0 15 = -2 * M 0 15 := by
  have hw : w3 divisor 2 (cut X m) 0 15 = -cut X m 0 15 := by
    rw [w3, third_raw, Matrix.neg_apply, fast, of_apply, ite_eq_left (by decide : 2^3 * divisor 0 ≤ divisor 15)]
  have he := high_entry divisor 2 _ (cut_bit X m) 0 15 (by decide) (by decide)
  dsimp only
  constructor <;> omega

#print axioms third_raw
#print axioms dyadic_no_saving
end FVLT.Windows
