import ArcOccupation
import ClockFourth

noncomputable section
namespace RosetteSmallPrime.Arc
open Polynomial Finset RosetteSmallPrime.ClockFourth

private theorem primes_eq (X : ℕ) : smallPrimes X = ClockFourth.primes X := by
  simp [smallPrimes,ClockFourth.primes,pow_two]

theorem clockSize_eq (X : ℕ) : clockSize X = ClockFourth.period X := by
  rw [clockSize,primes_eq]; rfl

private theorem weighted_counts (s : Finset ℕ) (f : ℕ → ℕ) (l : List ℕ)
    (h : ∀ p∈l,p∈s) :
    (l.map f).sum = ∑ p ∈ s, l.count p * f p := by
  classical
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons,List.sum_cons,ih (fun p hp => h p (by simp [hp]))]
    have ha := h a (by simp)
    simp only [List.count_cons,add_mul,Finset.sum_add_distrib]
    simp only [beq_iff_eq, ite_mul, one_mul, zero_mul]
    simp [ha,add_comm]

theorem exponent_eq_index {X d : ℕ} (hd : d ∈ support X) :
    exponent X d = index X d := by
  have hs := (Finset.mem_filter.mp hd).2
  unfold exponent index
  rw [weighted_counts (ClockFourth.primes X) _ _ (fun p hp => hs (by simpa using hp))]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Nat.primeFactorsList_count_eq, stride_eq_div hp, clockSize_eq]
  rfl

/-- The polynomial on the continuous circle uses the exact same indices and
weights as the finite fourth-moment clock. -/
def clockPolynomial (X : ℕ) : ℝ[X] :=
  ∑ d ∈ support X, C (mertensCoefficient X d) * Polynomial.X ^ index X d

theorem clock_at_tick (X j : ℕ) :
    (clockPolynomial X).eval₂ Complex.ofRealHom (phase ((j:ℝ)/period X)) =
      clock (support X) (frequency X) (mertensCoefficient X) j := by
  simp only [clockPolynomial, Polynomial.eval₂_finsetSum, clock,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Complex.ofRealHom_eq_coe]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  rw [frequency,← Nat.cast_mul]
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, phase, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem clockPolynomial_degree (X : ℕ) :
    (clockPolynomial X).natDegree ≤ (support X).sup (index X) := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  exact (Polynomial.natDegree_C_mul_X_pow_le ..).trans (Finset.le_sup hd)

/-- All cutoffs, all thresholds, actual signed Möbius coefficients and actual
ticks. This bounds only the difference between the two loud fractions. -/
theorem fair_clock_discrepancy (X : ℕ) (hX : 0<X) (T : ℝ) :
    |(∑ j ∈ Finset.range (period X), (if T <
      ‖clock (support X) (frequency X) (mertensCoefficient X) j‖^2 then (1:ℝ) else 0)) /
      (period X) - ∫ x in (0:ℝ)..1, loud (circleEnergy (clockPolynomial X)) T x| ≤
      2*(2*(X:ℝ)^(-(2/3:ℝ))+(Nat.log 2 X:ℝ)*(X:ℝ)^(-(3/4:ℝ))) := by
  classical
  have hn : (support X).Nonempty := ⟨1,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl,hX⟩,by simp⟩⟩
  obtain ⟨d,hd,htop⟩ := Finset.exists_mem_eq_sup (support X) hn (index X)
  have hh := Finset.mem_filter.mp hd
  obtain ⟨hd0,hdX⟩ := Finset.mem_Icc.mp hh.1
  have hs (p : ℕ) (hp : p ∈ d.primeFactorsList) : p^2≤X := by
    simpa [pow_two] using (Finset.mem_filter.mp (hh.2 (by simpa using hp))).2.2
  have hi := clockPolynomial_degree X
  rw [htop,← exponent_eq_index hd] at hi
  have hrat := div_le_div_of_nonneg_right
    (show ((clockPolynomial X).natDegree:ℝ) ≤ exponent X d by exact_mod_cast hi)
    (Nat.cast_nonneg (clockSize X))
  rw [exponent_div_clock X d hdX hs,clockSize_eq] at hrat
  have hdeg := hrat.trans (freq_le X d hX hd0 hdX hs)
  have ht := circle_discrepancy (clockPolynomial X) T (period X) (NeZero.pos _)
  simp only [loud,circleEnergy,clock_at_tick] at ht ⊢
  exact ht.trans (by rw [mul_div_assoc]; linarith)

end RosetteSmallPrime.Arc
