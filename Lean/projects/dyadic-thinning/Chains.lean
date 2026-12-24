import Potential
open Finset
namespace WindCap.Atlas
noncomputable section

def extend (N : ℕ) (w : ℕ → ℂ) (d : ℕ) := if d ∣ N then w d else 0
theorem overlap (N M d : ℕ) (w : ℕ → ℂ) :
    extend M (extend N w) d = extend (Nat.gcd N M) w d := by
  simp [extend,Nat.dvd_gcd_iff]
  split_ifs <;> simp_all
theorem ambient (N M d : ℕ) (w : ℕ → ℂ) :
    extend (Nat.lcm N M) (extend N w) d = extend N w d := by
  by_cases h : d ∣ N
  · simp [extend,h,dvd_trans h (Nat.dvd_lcm_left N M)]
  · simp [extend,h]

def gram (w : ℕ → ℂ) (i j : ℕ) := w i * star (w j)
theorem contraction (s : Finset ℕ) (w : ℕ → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, gram w i j) = (∑ i ∈ s, w i) * star (∑ i ∈ s, w i) := by
  simp [gram,star_sum,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm
theorem drift (old change fresh : ℂ) :
    (old+change+fresh)*star (old+change+fresh) - old*star old =
    change*star change + old*star change + change*star old +
    fresh*star fresh + (old+change)*star fresh + fresh*star (old+change) := by
  simp only [star_add];ring

-- Local sums of signed coefficients of a prime chain, with 2 and 3 excluded.
def localRef (p : ℕ) : ℤ := 1 + (if p ∣ 6 then 0 else -1)
def ref (N : ℕ) : ℤ := ∏ p ∈ N.primeFactors, localRef p
theorem refZero (N p : ℕ) (h : p ∈ N.primeFactors) (q : ¬ p ∣ 6) :
    ref N = 0 := by
  exact prod_eq_zero h (by simp [localRef,q])
theorem chainSwap (s : Finset ℕ) (p q : ℕ) :
    (∏ i ∈ insert p (insert q s), localRef i) =
    ∏ i ∈ insert q (insert p s), localRef i := by rw [Finset.insert_comm]

-- The full vector energy. Every term with e in supp lies inside the factorial ambient.
def restricted (N x : ℕ) :=
  E (ht x) (fun d => (supp x d).filter (fun e => e ∣ N)) (vec x)
theorem complete (x : ℕ) : restricted (ht x).factorial x = WindCap.A x := by
  have eq (d : ℕ) : (supp x d).filter (fun e => e ∣ (ht x).factorial) = supp x d := by
    apply filter_true_of_mem
    intro e he
    obtain ⟨p,q⟩ := mem_Icc.mp (mem_filter.mp he).1
    exact Nat.dvd_factorial p q
  simp [restricted,WindCap.A,eq]

def diagonal (x : ℕ) : ℝ := ∑ d ∈ Icc 1 (ht x), ((supp x d).card : ℝ)
def surplus (x : ℕ) := max (WindCap.A x - diagonal x) 0
theorem diagonalCap (x : ℕ) : diagonal x ≤ 3*(x:ℝ) := by
  have le (d : ℕ) : (supp x d).card ≤ ht x := by
    simpa using (card_le_card (show supp x d ⊆ Icc 1 (ht x) from filter_subset _ _))
  calc
    _ ≤ ∑ _d ∈ Icc 1 (ht x), (ht x : ℝ) :=
      sum_le_sum (fun d _ => by exact_mod_cast le d)
    _ = (ht x : ℝ)*(ht x : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (show ht x*ht x ≤ 3*x from Nat.sqrt_le _)

theorem signedTransfer : U WindCap.A ↔ U surplus := by
  have nn (x : ℕ) : 0 ≤ WindCap.A x := by unfold WindCap.A E; positivity
  have nz (x : ℕ) : 0 ≤ surplus x := le_max_right _ _
  have room (x : ℕ) : 3*(x:ℝ) ≤ 12*x*(1+Real.log (ht x)) := by
    by_cases h : x=0
    · simp [h]
    have hl := Real.log_nonneg (show (1:ℝ) ≤ ht x by exact_mod_cast (heightRules x (by omega)).1)
    nlinarith [Nat.cast_nonneg (α:=ℝ) x]
  constructor
  · apply transport ht heightRules nz nn
    intro x
    have d : 0 ≤ diagonal x := by unfold diagonal; positivity
    unfold surplus
    exact max_le (by linarith [room x,nn x]) (by linarith [room x,nn x])
  · apply transport ht heightRules nn nz
    intro x
    have z : WindCap.A x - diagonal x ≤ surplus x := le_max_left _ _
    linarith [room x,diagonalCap x,nz x]
#print axioms overlap
#print axioms ambient
#print axioms contraction
#print axioms drift
#print axioms refZero
#print axioms chainSwap
#print axioms complete
#print axioms diagonalCap
#print axioms signedTransfer
end
end WindCap.Atlas

namespace WindCap.Atlas
noncomputable section
theorem traceA (x : ℕ) :
    (∑ d ∈ Icc 1 (ht x), ∑ e ∈ supp x d, ‖vec x d e‖^2) = diagonal x := by
  simp [vec,norm_pow,diagonal]
def ambientN (x : ℕ) := 5 * (ht x).factorial
theorem referenceEnergy (x : ℕ) : ref (ambientN x) = 0 := by
  apply refZero _ 5 _ (by decide)
  exact Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_right _ _,by unfold ambientN;positivity⟩
def residual (x : ℕ) := restricted (ambientN x) x - (ht x:ℝ)*(ref (ambientN x):ℝ)^2
theorem actualResidual (x : ℕ) : residual x = WindCap.A x := by
  have eq (d : ℕ) : (supp x d).filter (fun e => e ∣ ambientN x) = supp x d := by
    apply filter_true_of_mem
    intro e he
    obtain ⟨p,q⟩ := mem_Icc.mp (mem_filter.mp he).1
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial p q) 5
  simp [residual,referenceEnergy,restricted,eq,WindCap.A]
theorem residualIff : U residual ↔ U surplus := by
  rw [show residual = WindCap.A from funext actualResidual]
  exact signedTransfer
#print axioms traceA
#print axioms referenceEnergy
#print axioms actualResidual
#print axioms residualIff
end
end WindCap.Atlas
