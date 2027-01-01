import PrimeHits
open Finset GramLift Pulse
namespace PrimeWalk
noncomputable section
variable (n h : ℕ)

def hitSet (i : ℕ) := (Icc i (top n)).filter (fun j => pulse n h j ≠ 0)
def vote (i : ℕ) :=
  if e : (hitSet n h i).Nonempty then
    if pulse n h ((hitSet n h i).min' e) < 0 then (-1:ℝ) else 1
  else 0

theorem sizeVote (i : ℕ) : |vote n h i| ≤ 1 := by
  unfold vote
  split
  · split <;> norm_num
  · norm_num

theorem still {i : ℕ} (hi : pulse n h i = 0) : vote n h i = vote n h (i+1) := by
  have a : hitSet n h i = hitSet n h (i+1) := by
    ext j
    by_cases e : j = i
    · simp [hitSet,e,hi]
    · simp only [hitSet,mem_filter,mem_Icc]
      rw [show i ≤ j ↔ i+1 ≤ j by omega]
  unfold vote
  rw [a]

theorem voted {i : ℕ} (hi : i ≤ top n) (hp : pulse n h i ≠ 0) :
    vote n h i * pulse n h i = |pulse n h i| := by
  have m : i ∈ hitSet n h i := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hi⟩,hp⟩
  have e : (hitSet n h i).Nonempty := ⟨_,m⟩
  have a : (hitSet n h i).min' e = i :=
    le_antisymm (min'_le _ _ m) (mem_Icc.mp (mem_filter.mp (min'_mem _ e)).1).1
  unfold vote
  rw [dite_eq_left e,a]
  split
  · rename_i hlt; simp [abs_of_neg hlt]
  · rename_i hlt; simp [abs_of_nonneg (not_lt.mp hlt)]

def pot (i : ℕ) := vote n h (i+1)*remn n h i

theorem paid {i : ℕ} (hi : n < i) (hu : i ≤ top n) :
    vote n h i * f i = |pulse n h i| + (pot n h i - pot n h (i-1)) := by
  unfold pot
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
  by_cases z : pulse n h i = 0
  · rw [z,abs_zero,still n h z]
    unfold pulse err at z
    rw [sub_eq_zero.mp z]
    ring
  · have e : remn n h i = 0 := by
      cases i with
      | zero => omega
      | succ k =>
        unfold pulse err at z
        rw [Nat.add_sub_cancel,remn] at z
        rw [remn]
        split
        · rfl
        · rename_i he
          rw [ite_eq_right he] at z
          exact False.elim (z (by ring))
    rw [← voted n h hu z]
    unfold pulse err
    rw [e]
    ring

theorem finish : vote n h (top n + 1) = 0 := by
  simp [vote,hitSet]

def tally (d : ℕ) := ∑ i ∈ band n 1, vote n h i * f (i+d)

theorem start (hh : 0 < h) : tally n h 0 = (count n h:ℝ)*h := by
  have a : n ≤ top n := Nat.le_sqrt.mpr (by nlinarith)
  have m : mass n (pulse n h) = (count n h:ℝ)*h := by
    unfold mass count
    rw [← nsmul_eq_mul,← sum_const]
    rw [← sum_subset (filter_subset (fun i => pulse n h i ≠ 0) (band n 1))
        (show ∀ i ∈ band n 1, i ∉ (band n 1).filter (fun j => pulse n h j ≠ 0) →
           |pulse n h i| = 0 by intro i hi ht; simp [hi] at ht; simp [ht])]
    apply sum_congr rfl
    intro i hi
    exact hit n h hh (by simpa [band] using (mem_Ioc.mp (mem_filter.mp hi).1).1) (mem_filter.mp hi).2
  rw [← m]
  unfold tally mass
  simp only [band,Nat.div_one,Nat.add_zero]
  have v := telescope (pot n h) n (top n) a
  rw [show pot n h (top n) = 0 by simp [pot,finish],show pot n h n = 0 by simp [pot,reset],sub_zero] at v
  conv_rhs => rw [← add_zero (∑ i ∈ Ioc n (top n), |pulse n h i|),← v,← sum_add_distrib]
  exact sum_congr rfl fun i hi => paid n h (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2

theorem change (d : ℕ) :
    tally n h d ≤ tally n h (d+1) + (1+2*(count n h:ℝ)) := by
  let v := fun i => vote n h (i+1)*f (i+(d+1))
  have a : n ≤ top n := Nat.le_sqrt.mpr (by nlinarith)
  have t : ∑ i ∈ band n 1, (v i - v (i-1)) = -v n := by
    simp only [band,Nat.div_one]
    rw [telescope v n (top n) a]
    simp [v,finish]
  let cost := fun i => if pulse n h i ≠ 0 then (2:ℝ) else 0
  have c : ∑ i ∈ band n 1, cost i = 2*(count n h:ℝ) := by
    unfold cost count
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have b : tally n h d + -v n ≤ tally n h (d+1) + 2*(count n h:ℝ) := by
    unfold tally
    rw [← t,← c,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have e : n < i := by simpa [band] using (mem_Ioc.mp hi).1
    unfold v cost
    rw [show i-1+(d+1)=i+d by omega,Nat.sub_add_cancel (by omega : 1 ≤ i)]
    by_cases z : pulse n h i = 0
    · simp [z,still n h z]
    · rw [ite_eq_left z]
      have aux (j : ℕ) : |vote n h j * f (i+(d+1))| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (sizeVote n h j)).trans (GramLift.unit _)
      linarith [(abs_le.mp (aux i)).1,(abs_le.mp (aux (i+1))).2]
  have z : |v n| ≤ 1 := by
    unfold v
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sizeVote n h _)).trans (GramLift.unit _)
  linarith [(abs_le.mp z).2]

theorem average (hh : 0 < h) (J : ℕ) :
    J*((count n h:ℝ)*h) ≤ short n J + (J:ℝ)^2*(1+2*(count n h:ℝ)) := by
  have u (d : ℕ) : tally n h 0 ≤ tally n h d + (d:ℝ)*(1+2*(count n h:ℝ)) := by
    induction d with
    | zero => simp
    | succ d ih => push_cast; linarith [change n h d]
  have a : ∑ _d ∈ range J, tally n h 0 ≤
      ∑ d ∈ range J, (tally n h d + (J:ℝ)*(1+2*(count n h:ℝ))) := by
    apply sum_le_sum
    intro d hd
    exact (u d).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (mem_range.mp hd).le) (by positivity)))
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
      start n h hh,← mul_assoc (J:ℝ) (J:ℝ),← sq] at a
  apply a.trans
  apply add_le_add _ le_rfl
  unfold tally short
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (sizeVote n h i)

theorem absorb (hh : 0 < h) (J : ℕ) (hj : 4*J ≤ h) :
    J*((count n h:ℝ)*h) ≤ 2*short n J + 2*(J:ℝ)^2 := by
  have e : 4*(J:ℝ) ≤ h := by exact_mod_cast hj
  linarith [average n h hh J,mul_le_mul_of_nonneg_right e
    (show 0 ≤ (J:ℝ)*count n h by positivity)]
theorem fixed (hh : 0 < h) (J : ℕ) (hj : 4*J ≤ h) (hJ : 0 < J)
    {ρ : ℝ} (hr : 0 ≤ ρ) (hm : moment n J ≤ n*((J:ℝ)*ρ)^2) :
    (count n h:ℝ)*h ≤ 2*n*ρ + 2*J := by
  apply (mul_le_mul_iff_right₀ (show 0 < (J:ℝ) by positivity)).mp
  linarith [absorb n h hh J hj,mean n J (show 0 ≤ (J:ℝ)*ρ by positivity) hm]
end
#print axioms fixed
#print axioms sizeVote
#print axioms still
#print axioms voted
#print axioms paid
#print axioms finish
#print axioms start
#print axioms change
#print axioms average
#print axioms absorb
end PrimeWalk
