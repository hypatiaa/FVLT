import FVLTArithmeticPartialMovesV1

/-! Integer Manhattan distance and unit coordinate moves toward a target. -/
namespace FVLT.CoordinateDistanceV1
open ColoredMovesV1
variable {I : Type*} [Fintype I] [DecidableEq I]

def gap (a b : ℕ) : ℕ := (a-b)+(b-a)
def distance (x y : I → ℕ) : ℕ := ∑ i, gap (x i) (y i)

@[simp] theorem gap_self (a : ℕ) : gap a a = 0 := by simp [gap]
theorem gap_comm (a b : ℕ) : gap a b = gap b a := by unfold gap; omega
theorem gap_triangle (a b c : ℕ) : gap a c ≤ gap a b + gap b c := by unfold gap; omega
theorem gap_zero_iff (a b : ℕ) : gap a b=0 ↔ a=b := by unfold gap; omega

omit [DecidableEq I] in
@[simp] theorem distance_self (x : I → ℕ) : distance x x = 0 := by simp [distance]
omit [DecidableEq I] in
theorem distance_comm (x y : I → ℕ) : distance x y = distance y x := by
  unfold distance
  simp_rw [gap_comm]

omit [DecidableEq I] in
theorem distance_triangle (x y z : I → ℕ) : distance x z ≤ distance x y + distance y z := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => gap_triangle _ _ _)

omit [DecidableEq I] in
theorem distance_zero_iff (x y : I → ℕ) : distance x y=0 ↔ x=y := by
  constructor
  · intro h
    funext i
    apply (gap_zero_iff _ _).mp
    exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
  · rintro rfl
    exact distance_self x

theorem distance_raise (x : I → ℕ) (i : I) : distance x (rawRaise x i) = 1 := by
  have he : ∀ j, gap (x j) (rawRaise x i j) = if j=i then 1 else 0 := by
    intro j
    by_cases h : j=i
    · subst j; simp [gap,rawRaise]
    · simp [gap,rawRaise,h]
  unfold distance
  simp_rw [he]
  simp

theorem raise_toward (x y : I → ℕ) (i : I) (h : x i<y i) :
    distance (rawRaise x i) y + 1 = distance x y := by
  have he : ∀ j, gap (rawRaise x i j) (y j) + (if j=i then 1 else 0) = gap (x j) (y j) := by
    intro j
    by_cases hj : j=i
    · subst j; simp only [rawRaise,ite_true]; unfold gap; omega
    · simp [rawRaise,hj]
  have hs := congrArg (fun f : I → ℕ => ∑ j, f j) (funext he)
  simpa [distance,Finset.sum_add_distrib] using hs

theorem lower_toward (x y : I → ℕ) (i : I) (h : y i<x i) :
    distance (rawLower x i) y + 1 = distance x y := by
  have he : ∀ j, gap (rawLower x i j) (y j) + (if j=i then 1 else 0) = gap (x j) (y j) := by
    intro j
    by_cases hj : j=i
    · subst j; simp only [rawLower,ite_true]; unfold gap; omega
    · simp [rawLower,hj]
  have hs := congrArg (fun f : I → ℕ => ∑ j, f j) (funext he)
  simpa [distance,Finset.sum_add_distrib] using hs

end FVLT.CoordinateDistanceV1
