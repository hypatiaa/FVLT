import ChainGram

noncomputable section
namespace SignedCut.Scales.Sieve.Gram
open SignedCut.Scales.Dilation

def energy (n : ℕ) (a : ℕ → ℝ) := dot n a a
def diff (a m : ℕ → ℝ) (s : ℝ) := fun i => a i - s * m i
def cost (n : ℕ) (a m u : ℕ → ℝ) (s : ℝ) :=
  energy n a + s^2 * energy n m - 2 * dot n (diff a m s) u + energy n u

theorem ledger (n : ℕ) (a m u : ℕ → ℝ) (s : ℝ) :
    cost n a m u s = 2*s*dot n a m + energy n (diff (diff a m s) u 1) := by
  unfold cost energy dot diff
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem bound (n : ℕ) (a m u : ℕ → ℝ) (s : ℝ) :
    2*s*dot n a m ≤ cost n a m u s := by
  rw [ledger]
  apply le_add_of_nonneg_right
  unfold energy dot
  apply Finset.sum_nonneg
  intro i _
  exact mul_self_nonneg _

def trend (x h : ℕ) (c d : ℝ) := fun i : ℕ => (c + d*i) * K x h i

theorem chain_interval (x h n : ℕ) (s c d e f : ℝ) (hs : 0 < s) :
    let a := A 2 x h
    let m := model x h
    (-(cost n a m (trend x h e f) (-s)) / (2*s) ≤ dot n a m) ∧
      dot n a m ≤ cost n a m (trend x h c d) s / (2*s) := by
  dsimp only
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2*s)).2
    linarith only [bound n (A 2 x h) (model x h) (trend x h e f) (-s)]
  · apply (le_div_iff₀ (by positivity : 0 < 2*s)).2
    linarith only [bound n (A 2 x h) (model x h) (trend x h c d) s]

end SignedCut.Scales.Sieve.Gram

