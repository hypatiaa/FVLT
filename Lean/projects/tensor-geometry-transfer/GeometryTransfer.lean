import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Lean.Elab.Tactic.Omega

/-!
# Exponent boxes and signed prefixes

FVLT adaptations of support additivity and the one-dimensional width argument
in OpenAI's `MinkowskiSupport.meanWidth_add` and `TriangleWidth.meanWidth_pair`,
commit `3344da59991ed94f9ba711217b29c1d760badfa6`.
-/

open scoped BigOperators Pointwise

namespace FVLT.GeometryTransfer

/-- The integer exponent box with coordinatewise cap `cap`. -/
def exponentBox {ι : Type*} (cap : ι → ℕ) : Set (ι → ℕ) :=
  {e | ∀ i, e i ≤ cap i}

/-- Coordinatewise Minkowski addition of natural exponent boxes adds their caps. -/
theorem exponentBox_add {ι : Type*} (a b : ι → ℕ) :
    exponentBox a + exponentBox b = exponentBox (a + b) := by
  ext e
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩ i
    exact Nat.add_le_add (hu i) (hv i)
  · intro he
    refine ⟨fun i => min (e i) (a i), ?_, fun i => e i - min (e i) (a i), ?_, ?_⟩
    · intro i
      exact min_le_right _ _
    · intro i
      have hi : e i ≤ a i + b i := he i
      change e i - min (e i) (a i) ≤ b i
      omega
    · funext i
      change min (e i) (a i) + (e i - min (e i) (a i)) = e i
      omega

/-- Prime-exponent box addition, allowing repeated primes across the two factors. -/
theorem divisorExponentBox_mul {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    exponentBox (fun p => (A * B).factorization p) =
      exponentBox (fun p => A.factorization p) + exponentBox (fun p => B.factorization p) := by
  rw [Nat.factorization_mul hA hB, exponentBox_add]
  rfl

/-- The sum of the widths in the coordinate unit directions of the exponent box. -/
def axisWidthSum {ι : Type*} [Fintype ι] (cap : ι → ℕ) : ℕ :=
  ∑ i, cap i

/-- Unit-axis width sums are additive under addition of the exponent caps. -/
theorem axisWidthSum_add {ι : Type*} [Fintype ι] (a b : ι → ℕ) :
    axisWidthSum (a + b) = axisWidthSum a + axisWidthSum b :=
  Finset.sum_add_distrib

/-- The total prime-exponent width of a divisor lattice. -/
def divisorAxisWidthSum (N : ℕ) : ℕ := N.primeFactorsList.length

/-- The total prime-exponent width adds under multiplication of positive moduli. -/
theorem divisorAxisWidthSum_mul {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) :
    divisorAxisWidthSum (A * B) = divisorAxisWidthSum A + divisorAxisWidthSum B := by
  simpa [divisorAxisWidthSum] using (Nat.perm_primeFactorsList_mul hA hB).length_eq

/-- Sum of the integer weights through the first `k` indices, with empty prefix at zero. -/
def signedPrefix (weight : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, weight i

@[simp] theorem signedPrefix_zero (weight : ℕ → ℤ) : signedPrefix weight 0 = 0 := by
  simp [signedPrefix]

private theorem prefixRange_nonempty (n : ℕ) : (Finset.range (n + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩

/-- The difference of the largest and smallest prefixes among indices `0, …, n`. -/
def prefixOscillation (weight : ℕ → ℤ) (n : ℕ) : ℤ :=
  (Finset.range (n + 1)).sup' (prefixRange_nonempty n) (signedPrefix weight) -
    (Finset.range (n + 1)).inf' (prefixRange_nonempty n) (signedPrefix weight)

/-- The absolute difference between any two prefixes is bounded by their oscillation. -/
theorem abs_signedPrefix_sub_le_oscillation (weight : ℕ → ℤ) {n j k : ℕ}
    (hj : j ≤ n) (hk : k ≤ n) :
    |signedPrefix weight j - signedPrefix weight k| ≤ prefixOscillation weight n := by
  have hj' : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  unfold prefixOscillation
  exact abs_sub_le_iff.mpr
    ⟨sub_le_sub (Finset.le_sup' _ hj') (Finset.inf'_le _ hk'),
      sub_le_sub (Finset.le_sup' _ hk') (Finset.inf'_le _ hj')⟩

/-- Including the empty prefix bounds each prefix's absolute magnitude. -/
theorem abs_signedPrefix_le_oscillation (weight : ℕ → ℤ) {n k : ℕ} (hk : k ≤ n) :
    |signedPrefix weight k| ≤ prefixOscillation weight n := by
  simpa using abs_signedPrefix_sub_le_oscillation weight hk (Nat.zero_le n)

/-- A pair of prefixes attains the full oscillation. -/
theorem exists_signedPrefix_sub_eq_oscillation (weight : ℕ → ℤ) (n : ℕ) :
    ∃ j ≤ n, ∃ k ≤ n, signedPrefix weight j - signedPrefix weight k =
      prefixOscillation weight n := by
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup' (prefixRange_nonempty n) (signedPrefix weight)
  obtain ⟨k, hk, hinf⟩ := Finset.exists_mem_eq_inf' (prefixRange_nonempty n) (signedPrefix weight)
  refine ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj),
    k, Nat.le_of_lt_succ (Finset.mem_range.mp hk), ?_⟩
  rw [prefixOscillation, hsup, hinf]

#print axioms exponentBox_add
#print axioms divisorExponentBox_mul
#print axioms axisWidthSum_add
#print axioms divisorAxisWidthSum_mul
#print axioms abs_signedPrefix_sub_le_oscillation
#print axioms abs_signedPrefix_le_oscillation
#print axioms exists_signedPrefix_sub_eq_oscillation

end FVLT.GeometryTransfer
