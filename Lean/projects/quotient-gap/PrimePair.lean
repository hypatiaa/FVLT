import PrimeVote
open Finset GramLift Pulse PrimeWalk
namespace PrimePair
noncomputable section
variable (n : ℕ) (cut : ℕ → ℝ)
def cuts := ((band n 1).filter (fun i => cut i ≠ 0)).card
variable (w g : ℕ → ℝ)
def windows (J : ℕ) := ∑ i ∈ band n 1, |∑ d ∈ range J, g (i+d)|
def tally (d : ℕ) := ∑ i ∈ band n 1, w i * g (i+d)
variable (hw : ∀ i, |w i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (hs : ∀ {i}, cut i = 0 → w i = w (i+1))
include hw hg hs in
theorem change (d : ℕ) :
    tally n w g d ≤ tally n w g (d+1) + (2+2*(cuts n cut:ℝ)) := by
  let v := fun i => w (i+1)*g (i+(d+1))
  have a : n ≤ top n := Nat.le_sqrt.mpr (by nlinarith)
  have t : ∑ i ∈ band n 1, (v i - v (i-1)) = (v (top n) - v n) := by
    simp only [band,Nat.div_one]
    rw [telescope v n (top n) a]
  let cost := fun i => if cut i ≠ 0 then (2:ℝ) else 0
  have c : ∑ i ∈ band n 1, cost i = 2*(cuts n cut:ℝ) := by
    unfold cost cuts
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have b : tally n w g d + (v (top n) - v n) ≤ tally n w g (d+1) + 2*(cuts n cut:ℝ) := by
    unfold tally
    rw [← t,← c,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have e : n < i := by simpa [band] using (mem_Ioc.mp hi).1
    unfold v cost
    rw [show i-1+(d+1)=i+d by omega,Nat.sub_add_cancel (by omega : 1 ≤ i)]
    by_cases z : cut i = 0
    · simp [z,hs z]
    · rw [ite_eq_left z]
      have aux (j : ℕ) : |w j * g (i+(d+1))| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hw j)).trans (hg _)
      linarith [(abs_le.mp (aux i)).1,(abs_le.mp (aux (i+1))).2]
  have z (j : ℕ) : |v j| ≤ 1 := by
    unfold v
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw _)).trans (hg _)
  linarith [(abs_le.mp (z n)).2,(abs_le.mp (z (top n))).1]

include hw hg hs in
theorem average (J : ℕ) :
    J*(tally n w g 0) ≤ windows n g J + (J:ℝ)^2*(2+2*(cuts n cut:ℝ)) := by
  have u (d : ℕ) : tally n w g 0 ≤ tally n w g d + (d:ℝ)*(2+2*(cuts n cut:ℝ)) := by
    induction d with
    | zero => simp
    | succ d ih => push_cast; linarith [change n cut w g hw hg hs d]
  have a : ∑ _d ∈ range J, tally n w g 0 ≤
      ∑ d ∈ range J, (tally n w g d + (J:ℝ)*(2+2*(cuts n cut:ℝ))) := by
    apply sum_le_sum
    intro d hd
    exact (u d).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (mem_range.mp hd).le) (by positivity)))
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
      ← mul_assoc (J:ℝ) (J:ℝ),← sq] at a
  apply a.trans
  apply add_le_add _ le_rfl
  unfold tally windows
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw i)

theorem leftover (a b : ℝ) : a+b = 2*min a b + |a-b| := by
  rcases le_total a b with e|e
  · rw [min_eq_left e,abs_of_nonpos (sub_nonpos.mpr e)]
    ring
  · rw [min_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)]
    ring

theorem siblings (a b : ℝ) : (a+b)^2 - (a-b)^2 = 4*a*b := by ring
end
#print axioms change
#print axioms average
#print axioms leftover
#print axioms siblings
end PrimePair
