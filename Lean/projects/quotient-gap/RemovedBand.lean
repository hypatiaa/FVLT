import WideCollar

namespace RemovedBand

theorem four (a b c d e t h : ℝ) (ha : t-2*h ≤ a) (he : e ≤ t+2*h)
    (ab : a+h < b) (bc : b+h < c) (cd : c+h < d) (de : d+h < e) : False := by
  linarith

theorem geometric (m : ℕ) :
    ∑ i ∈ Finset.range m, (1/2:ℝ)^i = 2-2*(1/2:ℝ)^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem tails (m : ℕ) (n : ℝ) (A : ℕ → ℝ) (hm : (m:ℝ) ≤ n)
    (h : ∀ i ∈ Finset.range m, A i ≤ 1+n*(1/2:ℝ)^i) :
    ∑ i ∈ Finset.range m, A i ≤ 3*n := by
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, geometric]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hn : 0 ≤ n := le_trans (by positivity) hm
  nlinarith [show 0 ≤ n*(1/2:ℝ)^m by positivity]

theorem budget (m : ℕ) (n : ℝ) (A B : ℕ → ℝ) (hm : (m:ℝ) ≤ n)
    (h : ∀ i ∈ Finset.range m, A i ≤ 1+n*(1/2:ℝ)^i)
    (b : ∀ i ∈ Finset.range m, B i ≤ 32*A i) :
    ∑ i ∈ Finset.range m, B i ≤ 96*n := by
  apply (Finset.sum_le_sum b).trans
  rw [← Finset.mul_sum]
  linarith [tails m n A hm h]

theorem triangle (m : ℕ) (n : ℝ) (A : ℕ → ℝ) (V : ℕ → ℕ → ℝ)
    (hm : (m:ℝ) ≤ n)
    (h : ∀ i ∈ Finset.range m, A i ≤ 1+n*(1/2:ℝ)^i)
    (sym : ∀ i j, V i j = V j i)
    (row : ∀ i ∈ Finset.range m,
      ∑ j ∈ Finset.range m, (if i ≤ j then |V i j| else 0) ≤ 16*A i) :
    |∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, V i j| ≤ 96*n := by
  let I := Finset.range m
  let U := fun i j : ℕ => if i ≤ j then |V i j| else 0
  have b : ∑ i ∈ I, 2*(∑ j ∈ I, U i j) ≤ 96*n := by
    apply budget m n A (fun i => 2*(∑ j ∈ I, U i j)) hm h
    intro i hi
    have t : ∑ j ∈ I, U i j ≤ 16*A i := row i hi
    linarith
  calc
    _ ≤ ∑ i ∈ I, |∑ j ∈ I, V i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, |V i j| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (U i j + U j i) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      unfold U
      rw [sym j i]
      split_ifs <;> first | omega | simp
    _ = ∑ i ∈ I, 2*(∑ j ∈ I, U i j) := by
      simp only [Finset.sum_add_distrib, two_mul]
      congr 1
      exact Finset.sum_comm
    _ ≤ _ := b

theorem fold {ι : Type} (I : Finset ι) (p e : ι → ℝ) (n : ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (h : ∑ i ∈ I, p i = 1)
    (he : ∀ i ∈ I, |e i| ≤ 96*n) : |∑ i ∈ I, p i*e i| ≤ 96*n := by
  exact MatchingArc.average I p e (96*n) hp h he

theorem band (x y n : ℝ) (hx : |x| ≤ 96*n) (hy : |y| ≤ 96*n) :
    |x-y| ≤ 192*n := by
  exact (abs_sub x y).trans (by linarith)

theorem expand (G F X R : ℝ) (hf : F = G+2*X+R) :
    G = F-2*(X+R)+R := by linarith

theorem transfer (G F X R n C : ℝ) (hf : F = G+2*X+R)
    (hr : |R| ≤ 96*n) (hc : |F-2*(X+R)| ≤ C*n) :
    |G| ≤ (C+96)*n := by
  rw [expand G F X R hf]
  exact (abs_add_le _ _).trans (by linarith)

end RemovedBand
#print axioms RemovedBand.triangle
#print axioms RemovedBand.four
#print axioms RemovedBand.geometric
#print axioms RemovedBand.tails
#print axioms RemovedBand.budget
#print axioms RemovedBand.fold
#print axioms RemovedBand.band
#print axioms RemovedBand.expand
#print axioms RemovedBand.transfer
