import SignedCut
noncomputable section
namespace SignedCut
open RHConnections.ArithmeticFourierInversion RHConnections.CoherentEnergyBounds
open RHConnections.CoherentEnergyMeasure
open ArithmeticFunction MeasureTheory

def J : ArithmeticFunction ℝ :=
  (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (g 1).pmul (h 1)

theorem gm (B : ℕ) : (g B).IsMultiplicative :=
  ⟨by simp [g_apply], fun {a b} _ => g_mul B a b⟩

theorem J_eq (n : ℕ) (hn : 0 < n) : J n = j n := by
  let f := (g 1).pmul (g 1)
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f,pmul_apply,g_apply], ?_⟩
    intro a b _
    simp only [f,pmul_apply,g_mul]
    ring
  have e := IsMultiplicative.prodPrimeFactors_one_sub f hf hn.ne'
  unfold J j
  rw [coe_zeta_mul_apply,← show (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * f d) =
      ∑ d ∈ n.divisors, ((g 1).pmul (h 1)) d from by
        apply Finset.sum_congr rfl
        intro i _
        simp [f,pmul_apply,h_apply,g_apply,div_eq_mul_inv]
        ring,← e]
  simp [f,pmul_apply,g_apply,pow_two]

theorem w_prod (B n : ℕ) (hn : 0 < n) :
    w B n = ∏ p ∈ n.primeFactors, (1 - g B p) := by
  unfold w
  rw [coe_zeta_mul_apply, IsMultiplicative.prodPrimeFactors_one_sub (g B) (gm B) hn.ne']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [h_apply,g_apply,div_eq_mul_inv]

theorem w_bounds (B n : ℕ) (hn : 0 < n) : 0 ≤ w B n ∧ w B n ≤ 1 := by
  rw [w_prod B n hn]
  have hg (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ 1 - g B p ∧ 1 - g B p ≤ 1 := by
    have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    rw [g_apply]
    split
    · exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h),sub_le_self _ (by positivity)⟩
    · simp
  exact ⟨Finset.prod_nonneg fun p hp => (hg p hp).1,
    by
      have bound (s : Finset ℕ) (hs : s ⊆ n.primeFactors) : (∏ p ∈ s, (1 - g B p)) ≤ 1 := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert p s hp ih =>
          rw [Finset.prod_insert hp]
          obtain ⟨a,b⟩ := hg p (hs (Finset.mem_insert_self _ _))
          exact (mul_le_mul_of_nonneg_left (ih (Finset.Subset.trans
            (Finset.subset_insert _ _) hs)) a).trans (by simpa using b)
      exact bound _ (by rfl)⟩

theorem diagonal_transform : J * (g 1 * muR) = (g 1).pmul (w 1) := by
  unfold J w
  rw [← twist_convolution, pmul_zeta]
  calc
    _ = ((↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * muR) *
        (g 1 * (g 1).pmul (h 1)) := by ac_rfl
    _ = _ := by rw [show (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * muR = 1 from
      ArithmeticFunction.coe_zeta_mul_coe_moebius,one_mul]

theorem jordan_collapse (X Y : ℕ) (hxy : X ≤ Y) :
    ∑ k ∈ Finset.Ioc 0 Y, w 1 k * cross 1 X (Y/k) j =
      ∑ n ∈ Finset.Ioc 0 X, w 1 n / n := by
  rw [collapse 1 X Y _ hxy]
  have e := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum J (g 1 * muR) X
  rw [diagonal_transform] at e
  calc
    _ = ∑ r ∈ Finset.Ioc 0 X, J r * S 1 (X/r) :=
      Finset.sum_congr rfl fun r hr => by rw [J_eq r (Finset.mem_Ioc.mp hr).1]
    _ = _ := by
      unfold S
      rw [← e]
      simp [pmul_apply,g_apply,div_eq_mul_inv,mul_comm]

theorem at_self (X : ℕ) : cross 1 X X j = energy (S 1) 1 X := by
  unfold cross energy indices
  rw [show (Finset.Icc 1 X).filter (fun r => Nat.Coprime r 1) = Finset.Ioc 0 X by
    ext r; simp; omega]
  simp only [pow_two,mul_assoc]

def smaller (X : ℕ) := ∑ k ∈ Finset.Ioc 1 X, w 1 k * cross 1 X (X/k) j

theorem signed_energy (X : ℕ) (hx : 1 ≤ X) :
    (∫ ω, ‖D 1 X ω‖ ^ 2 ∂primeTorusMeasure) + smaller X =
      ∑ n ∈ Finset.Ioc 0 X, w 1 n / n := by
  have e := jordan_collapse X X le_rfl
  rw [show Finset.Ioc 0 X = insert 1 (Finset.Ioc 1 X) by ext i; simp; omega] at e
  rw [Finset.sum_insert (by simp),w_one,one_mul,Nat.div_one,at_self] at e
  rw [norm_sq_D_eq_coherent_energy (by decide : 1 ≤ 1)]
  unfold smaller
  rw [e,show insert 1 (Finset.Ioc 1 X) = Finset.Ioc 0 X by ext i; simp; omega]

theorem residual_bounds (X : ℕ) (hx : 1 ≤ X) :
    let A := (∫ ω, ‖D 1 X ω‖ ^ 2 ∂primeTorusMeasure) + smaller X
    0 ≤ A ∧ A ≤ ∑ n ∈ Finset.Ioc 0 X, (1:ℝ) / n := by
  simp only [signed_energy X hx]
  exact ⟨Finset.sum_nonneg fun n hn =>
    div_nonneg (w_bounds 1 n (Finset.mem_Ioc.mp hn).1).1 (by positivity),
    Finset.sum_le_sum fun n hn =>
    div_le_div_of_nonneg_right (w_bounds 1 n (Finset.mem_Ioc.mp hn).1).2 (by positivity)⟩

end SignedCut
