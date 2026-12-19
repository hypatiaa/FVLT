import Height
namespace AtlasPairs
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

def highMass (n y : ℕ) : ℝ := ∑ z ∈ highPairs n y, pairWeight z
def corrected (n y : ℕ) : ℝ := highMass n y + n * pairCoefficient y
def defect (n y : ℕ) : ℝ := lowMass n y - n * pairCoefficient y
def anchor (n : ℕ) : ℝ := bandSum n ^ 2 - bandDiagonal n

theorem split_scale (n y : ℕ) :
    corrected n y = anchor n - defect n y := by
  unfold corrected highMass anchor defect lowMass
  rw [cube_root_balance_identity n y]
  ring

theorem step_error (n a b : ℕ) :
    highMass n b - (highMass n a - n * (pairCoefficient b - pairCoefficient a)) =
    defect n a - defect n b := by
  have h := split_scale n a
  have k := split_scale n b
  unfold corrected at *
  linarith

theorem weighted_scales (n : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ y ∈ s, w y * corrected n y) =
      (∑ y ∈ s, w y) * anchor n - ∑ y ∈ s, w y * defect n y := by
  simp only [split_scale,mul_sub,sum_sub_distrib,sum_mul]

theorem zero_sum_blind (n : ℕ) (s : Finset ℕ) (w : ℕ → ℝ)
    (h : ∑ y ∈ s, w y = 0) :
    (∑ y ∈ s, w y * corrected n y) = -∑ y ∈ s, w y * defect n y := by
  rw [weighted_scales,h,zero_mul,zero_sub]

theorem average_cost (n : ℕ) (s : Finset ℕ) (w : ℕ → ℝ)
    (h : ∑ y ∈ s, w y = 1) (D : ℝ)
    (he : |∑ y ∈ s, w y * defect n y| ≤ D) :
    |(∑ y ∈ s, w y * corrected n y) - anchor n| ≤ D := by
  rw [weighted_scales,h,one_mul,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact he

/-- A dyadic or other positive aggregate still pays for each constituent square. -/
theorem across_bands (s : Finset ℕ) (y : ℕ → ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 ≤ w n)
    (m : ℕ) (hm : m ∈ s) :
    w m * bandSum m ^ 2 ≤
      ∑ n ∈ s, w n * (corrected n (y n) + defect n (y n) + bandDiagonal n) := by
  simp only [split_scale,sub_add_cancel,anchor]
  exact single_le_sum (f := fun n => w n * bandSum n ^ 2)
    (fun n hn => mul_nonneg (hw n hn) (sq_nonneg _)) hm

def UniformUpper (f : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → f n ≤ C * (n:ℝ)^(1+e)

theorem cube_defect {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2 ≤ n →
      |defect n (Nat.nthRoot 3 n)| ≤ A * (n:ℝ)^(1+e) :=
  actual_cube_root_error he

theorem uniform_equivalence :
    UniformUpper (fun n => corrected n (Nat.nthRoot 3 n)) ↔
    UniformUpper (fun n => bandSum n ^ 2) := by
  constructor
  · intro h e he
    obtain ⟨C,hC,hc⟩ := h e he
    obtain ⟨A,hA,ha⟩ := cube_defect he
    refine ⟨C+A+1,by positivity,?_⟩
    intro n hn
    dsimp only at hc ⊢
    have hu := hc n hn
    rw [split_scale,anchor] at hu
    have hl : (n:ℝ) ≤ (n:ℝ)^(1+e) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
        (show (1:ℝ) ≤ 1+e by linarith)
    linarith [(abs_le.mp (ha n hn)).2,(bandDiagonal_bounds n).2]
  · intro h e he
    obtain ⟨C,hC,hc⟩ := h e he
    obtain ⟨A,hA,ha⟩ := cube_defect he
    refine ⟨C+A,by positivity,?_⟩
    intro n hn
    dsimp only at hc ⊢
    rw [split_scale,anchor]
    linarith [hc n hn,(abs_le.mp (ha n hn)).1,(bandDiagonal_bounds n).1]


/-- Uniform control of all changes inside the proven height range. -/
theorem uniform_changes {e : ℝ} (he : 0 < e) :
    ∃ A : ℝ, 0 < A ∧ ∀ n a b : ℕ,
      2*a ≤ n → a^3 ≤ n → 2*b ≤ n → b^3 ≤ n →
      |corrected n b - corrected n a| ≤ A * (n:ℝ)^(1+e) := by
  obtain ⟨A,hA,h⟩ := actual_cube_height_error he
  refine ⟨2*A,by positivity,?_⟩
  intro n a b ha ha' hb hb'
  have x : |defect n a| ≤ A * (n:ℝ)^(1+e) := h n a ha ha'
  have y : |defect n b| ≤ A * (n:ℝ)^(1+e) := h n b hb hb'
  rw [split_scale,split_scale]
  rw [abs_le] at x y ⊢
  constructor <;> linarith

/-- A control signal changes the sign on band primes. It need not be Möbius. -/
def twin (n q : ℕ) : ℝ :=
  if q ∈ primeBand n then -(μ q : ℝ) else (μ q : ℝ)

theorem twin_square (n q : ℕ) : twin n q ^ 2 = (μ q : ℝ)^2 := by
  unfold twin
  split <;> ring

theorem twin_low {n y : ℕ} (hy : 2*y ≤ n) {q r : ℕ}
    (h : (q,r) ∈ actualPairs n y) :
    twin n q = (μ q : ℝ) ∧ twin n r = (μ r : ℝ) := by
  simp only [actualPairs,mem_filter,mem_product,mem_Icc,Nat.coprime_mul_iff_left] at h
  obtain ⟨⟨hq,hr⟩,hn,hl,⟨cq,cr⟩,hh⟩ := h
  have bq : q ∈ denominatorBand n := mem_filter.mpr ⟨mem_Icc.mpr hq,hn,cq⟩
  have br : r ∈ denominatorBand n := mem_filter.mpr ⟨mem_Icc.mpr hr,by omega,cr⟩
  have nh : (q,r) ∉ highPairs n y :=
    fun he => (not_lt_of_ge hh) (mem_filter.mp he).2.2
  constructor
  · apply ite_eq_right
    intro hp
    apply nh
    simpa only [min_eq_left hl.le,max_eq_right hl.le] using prime_high hy hp br hl.ne
  · apply ite_eq_right
    intro hp
    apply nh
    simpa only [min_eq_right hl.le,max_eq_left hl.le] using prime_high hy hp bq hl.ne.symm

theorem twin_difference (n : ℕ) :
    (∑ q ∈ denominatorBand n, twin n q)^2 - bandSum n ^ 2 =
      4 * (primeBand n).card * otherSum n := by
  have h : primeBand n ⊆ denominatorBand n := filter_subset _ _
  have ha : (∑ q ∈ denominatorBand n \ primeBand n, twin n q) = otherSum n := by
    apply sum_congr rfl
    intro q hq
    exact ite_eq_right (mem_sdiff.mp hq).2
  have hb : (∑ q ∈ primeBand n, twin n q) = ∑ _ ∈ primeBand n, (1:ℝ) := by
    apply sum_congr rfl
    intro q hq
    simp [twin,hq,moebius_apply_prime (mem_filter.mp hq).2]
  rw [← sum_sdiff h,ha,hb,sum_const,nsmul_eq_mul,prime_split]
  ring

end
end AtlasPairs

