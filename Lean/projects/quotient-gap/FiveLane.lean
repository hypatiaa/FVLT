import Mathlib
noncomputable section
namespace FiveLane

-- j and k are the lane labels. x and y are folded times.
theorem mixed (j k x y : ℝ)
    (hj : j = -2 ∨ j = 0 ∨ j = 2) (hk : k = -1 ∨ k = 1)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    (0 < j+k+x+(1-y) ∧ j+k+x+(1-y) < 2) ↔
    (j+k = -1 ∧ y < x) ∨ (j+k = 1 ∧ x < y) := by
  rcases hj with rfl|rfl|rfl <;> rcases hk with rfl|rfl <;> norm_num <;> grind

theorem same (j : ℤ) (x y : ℝ) (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) :
    (0 < 2*(j:ℝ)+x+y ∧ 2*(j:ℝ)+x+y < 2) ↔ j = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy j 0 with h'|h'|h'
    · have hh : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      linarith
    · exact h'
    · have hh : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      linarith
  · rintro rfl
    push_cast
    constructor <;> linarith

def Q (a b c d e : ℝ) :=
  (a+b+c+d+e)^2+b^2+2*a*c+2*d*e+b*e+c*d+a*e+b*d

-- x,y,z,w count AE,BD,BE,CD with the odd site earlier.
theorem center (a b c d e x y z w : ℝ) :
    (a+b+c+d+e)^2+b^2+2*a*c+2*d*e+2*(x+y+(b*e-z)+(c*d-w)) =
    Q a b c d e + (2*x-a*e)+(2*y-b*d)-(2*z-b*e)-(2*w-c*d) := by
  unfold Q
  ring

abbrev V := Fin 5 → ℝ
def area (x y : V) := x 4 * (y 0-y 1) + x 3*(y 1-y 2) -
    y 4*(x 0-x 1) - y 3*(x 1-x 2)
def sweep : List V → ℝ
  | [] => 0
  | x::xs => area x xs.sum + sweep xs

theorem append (xs ys : List V) :
    sweep (xs ++ ys) = sweep xs + sweep ys + area xs.sum ys.sum := by
  induction xs with
  | nil => simp [sweep,area]
  | cons x xs ih =>
    simp only [List.cons_append, sweep, ih, List.sum_append, List.sum_cons]
    simp only [area, Pi.add_apply]
    ring

theorem blocks (bs : List (List V)) :
    sweep bs.flatten = sweep (bs.map List.sum) + (bs.map sweep).sum := by
  induction bs with
  | nil => simp [sweep]
  | cons b bs ih =>
    simp only [List.flatten_cons, append, ih, List.map_cons, sweep, List.sum_cons]
    rw [List.sum_flatten]
    ring

def evenMass (x : V) := |x 0|+|x 1|+|x 2|
def oddMass (x : V) := |x 3|+|x 4|
theorem pairBound (x y : V) :
    |area x y| ≤ oddMass x * evenMass y + oddMass y * evenMass x := by
  have aux (p q : V) : |p 4 * (q 0-q 1) + p 3*(q 1-q 2)| ≤ oddMass p * evenMass q := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, oddMass, add_mul, add_comm (|p 3| * _)]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_sub _ _).trans (by unfold evenMass; linarith [abs_nonneg (q 2)])
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_sub _ _).trans (by unfold evenMass; linarith [abs_nonneg (q 0)])
  unfold area
  rw [sub_sub]
  exact (abs_sub _ _).trans (add_le_add (aux x y) (aux y x))

def E (xs : List V) := (xs.map evenMass).sum
def O (xs : List V) := (xs.map oddMass).sum

theorem masses (xs : List V) : evenMass xs.sum ≤ E xs ∧ oddMass xs.sum ≤ O xs := by
  induction xs with
  | nil => simp [evenMass, oddMass, E, O]
  | cons x xs ih =>
    simp only [E,O,List.map_cons,List.sum_cons,evenMass,oddMass,Pi.add_apply] at *
    constructor
    · linarith [abs_add_le (x 0) (xs.sum 0), abs_add_le (x 1) (xs.sum 1),
        abs_add_le (x 2) (xs.sum 2)]
    · linarith [abs_add_le (x 3) (xs.sum 3), abs_add_le (x 4) (xs.sum 4)]

theorem inside (xs : List V) : |sweep xs| ≤ E xs * O xs := by
  induction xs with
  | nil => simp [sweep,E,O]
  | cons x xs ih =>
    rw [sweep]
    refine (abs_add_le _ _).trans (le_trans (add_le_add (pairBound x xs.sum) ih) ?_)
    have h := mul_le_mul_of_nonneg_left (masses xs).1
      (show 0 ≤ oddMass x by unfold oddMass; positivity)
    have k := mul_le_mul_of_nonneg_right (masses xs).2
      (show 0 ≤ evenMass x by unfold evenMass; positivity)
    have p : 0 ≤ evenMass x * oddMass x := by unfold evenMass oddMass; positivity
    rw [show E (x::xs) = evenMass x + E xs by simp [E],
        show O (x::xs) = oddMass x + O xs by simp [O]]
    nlinarith

def size (xs : List V) := E xs + O xs
theorem coarse (bs : List (List V)) (K : ℝ)
    (h : ∀ b ∈ bs, size b ≤ K) :
    |sweep bs.flatten - sweep (bs.map List.sum)| ≤ K * (bs.map size).sum / 4 := by
  rw [blocks, add_sub_cancel_left]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    have hp := masses b
    have hn : 0 ≤ size b := by
      unfold size
      exact add_nonneg (le_trans (by unfold evenMass; positivity) hp.1)
        (le_trans (by unfold oddMass; positivity) hp.2)
    simp only [List.map_cons,List.sum_cons]
    refine (abs_add_le _ _).trans ?_
    have hh := mul_le_mul_of_nonneg_right hb hn
    have he : 4 * |sweep b| ≤ size b * size b := by
      unfold size
      nlinarith [inside b, sq_nonneg (E b - O b)]
    linarith

#print axioms masses
#print axioms inside
#print axioms coarse
#print axioms mixed
#print axioms same
#print axioms center
#print axioms append
#print axioms blocks
#print axioms pairBound
end FiveLane
