import Mathlib

namespace EisensteinSix
open Finset

-- Coordinates in the basis (1,ζ), ζ² = ζ - 1.
def norm (x y : ℤ) : ℤ := x^2 + x*y + y^2
def turn (z : ℤ × ℤ) : ℤ × ℤ := (-z.2,z.1+z.2)
def mirror (z : ℤ × ℤ) : ℤ × ℤ := (z.1+z.2,-z.2)

theorem positive (x y : ℤ) : 0 ≤ norm x y := by
  unfold norm
  nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]

theorem rotation (x y : ℤ) : norm (-y) (x+y) = norm x y := by unfold norm; ring
theorem reflection (x y : ℤ) : norm (x+y) (-y) = norm x y := by unfold norm; ring

theorem sixTurns (z : ℤ × ℤ) : turn (turn (turn (turn (turn (turn z))))) = z := by
  ext <;> simp [turn]

theorem dihedral (z : ℤ × ℤ) : mirror (turn (mirror (turn z))) = z := by
  ext <;> simp [turn,mirror]

def X : Fin 6 → ℤ := ![1,0,-1,-1,0,1]
def Y : Fin 6 → ℤ := ![0,1,1,0,-1,-1]
def R : Fin 6 → ℤ := ![2,1,-1,-2,-1,1]
def dot (x y u v : ℤ) := 2*x*u + x*v + y*u + 2*y*v

theorem phaseTable : ∀ i j : Fin 6, dot (X i) (Y i) (X j) (Y j) = R (j-i) := by
  decide +kernel

theorem unitTable : ∀ i : Fin 6, norm (X i) (Y i) = 1 := by decide +kernel

theorem liftPair (a b : ℤ) (i j : Fin 6) :
    dot (a*X i) (a*Y i) (b*X j) (b*Y j) = a*b*R (j-i) := by
  rw [← phaseTable]
  unfold dot
  ring

def pairSum (s : Finset ℕ) (x y : ℕ → ℤ) :=
  ∑ i ∈ s, ∑ j ∈ s, if i < j then dot (x i) (y i) (x j) (y j) else 0

theorem energy (s : Finset ℕ) (x y : ℕ → ℤ) :
    norm (∑ i ∈ s, x i) (∑ i ∈ s, y i) =
    (∑ i ∈ s, norm (x i) (y i)) + pairSum s x y := by
  let f := fun i j : ℕ => if i < j then dot (x i) (y i) (x j) (y j) else 0
  have rev : (∑ i ∈ s, ∑ j ∈ s, f i j) = ∑ i ∈ s, ∑ j ∈ s, f j i := sum_comm
  have ds : (∑ i ∈ s, ∑ j ∈ s, dot (x i) (y i) (x j) (y j)) =
      2 * norm (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
    simp only [dot,norm,sum_add_distrib,← mul_sum,← sum_mul]
    ring
  have both : (∑ i ∈ s, ∑ j ∈ s, dot (x i) (y i) (x j) (y j)) =
      2*(∑ i ∈ s, norm (x i) (y i)) + (∑ i ∈ s, ∑ j ∈ s, f i j) +
      (∑ i ∈ s, ∑ j ∈ s, f j i) := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have diag : 2*norm (x i) (y i) = ∑ j ∈ s, if i = j then 2*norm (x i) (y i) else 0 := by simp [hi]
    rw [diag,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,h.ne,not_lt_of_ge h.le]
    · subst j; simp [dot,norm,f]; ring
    · simp [f,h,h.ne',not_lt_of_ge h.le,dot]; ring
  rw [← rev,ds] at both
  change _ = _ + (∑ i ∈ s, ∑ j ∈ s, f i j)
  omega

theorem classResponse (s : Finset ℕ) (a : ℕ → ℤ) (i : ℕ → Fin 6)
    (h : ∀ d ∈ s, a d ^ 2 = 1) :
    (∑ d ∈ s, ∑ e ∈ s, if d < e then a d*a e*R (i e-i d) else 0) =
    norm (∑ d ∈ s, a d*X (i d)) (∑ d ∈ s, a d*Y (i d)) - s.card := by
  rw [energy s (fun d => a d*X (i d)) (fun d => a d*Y (i d))]
  have diag : (∑ d ∈ s, norm (a d*X (i d)) (a d*Y (i d))) = (s.card:ℤ) := by
    calc
      _ = ∑ d ∈ s, (1:ℤ) := by
        refine sum_congr rfl fun d hd => ?_
        calc
          _ = a d ^ 2 * norm (X (i d)) (Y (i d)) := by unfold norm; ring
          _ = 1 := by rw [h d hd,unitTable,one_mul]
      _ = _ := by simp
  rw [diag]
  simp only [pairSum,liftPair]
  ring

theorem axes : ∀ x y : Fin 6, R x = R y → R (x-1) = R (y-1) → x = y := by
  decide +kernel

theorem rigid (f : Fin 6 → Fin 6) (h : ∀ i j, R (f j-f i) = R (j-i)) :
    (∀ i, f i = f 0 + i) ∨ (∀ i, f i = f 0 - i) := by
  have b : ∀ a b : Fin 6, R (b-a) = R 1 → b = a+1 ∨ b = a-1 := by decide +kernel
  have u := b (f 0) (f 1) (by simpa using h 0 1)
  have uniq : ∀ a b x i : Fin 6, (b = a+1 ∨ b = a-1) →
      R (x-a) = R i → R (x-b) = R (i-1) →
      (b = a+1 → x = a+i) ∧ (b = a-1 → x = a-i) := by
    decide +kernel
  have w := fun i => uniq (f 0) (f 1) (f i) i u (by simpa using h 0 i) (h 1 i)
  rcases u with t|t
  · exact Or.inl fun i => (w i).1 t
  · exact Or.inr fun i => (w i).2 t

theorem fixedZero (f : Fin 6 → Fin 6) (h : ∀ i j, R (f j-f i) = R (j-i))
    (z : f 0 = 0) : (∀ i, f i = i) ∨ (∀ i, f i = -i) := by
  simpa [z] using rigid f h

theorem sharedBand (A B C D E r T : ℤ)
    (phase : 6*D-3*C-2*B+A = E-r+T) :
    6*(A-D) = 5*A-(2*B-A)-(3*C-A)+r-T-E := by omega

theorem exactBudget (A B C D E r T k : ℤ)
    (phase : 6*D-3*C-2*B+A = E-r+T) :
    |A-D| ≤ k ↔
    |5*A-(2*B-A)-(3*C-A)+r-T-E| ≤ 6*k := by
  rw [← sharedBand A B C D E r T phase, abs_le,abs_le]
  omega

theorem vanished :
    6*(-13:ℤ)-3*(-33)-2*13+5 = 0 ∧
    (5:ℤ)-13 = -8 ∧ (5:ℤ)-(-33) = 38 ∧ (5:ℤ)-(-13) = 18 := by decide

theorem equalBins (t : ℤ) :
    2*t-t+t-2*t+t-t = 0 ∧ 2*(3*t)-6*t=0 ∧ 3*(2*t)-6*t=0 ∧
    6*t-3*t = 3*t ∧ 6*t-2*t = 4*t ∧ 6*t-t = 5*t := by
  omega

theorem gapOutside (n d e : ℤ) (l : n < d) (h : d < e) (r : e ≤ 2*n) :
    0 < e-d ∧ e-d < n ∧ d-e < 0 := by omega

theorem samePair (a b : ℤ) : a*b = b*a := mul_comm a b

-- A test of channel information only. No claim of Möbius realizability.
theorem blindMode (C : ℕ) :
    ∃ n t : ℤ, (C:ℤ) < n ∧ t = n^2 ∧
      2*(3*t)-6*t = 0 ∧ 3*(2*t)-6*t = 0 ∧ 6*t-3*(2*t)-2*(3*t)+6*t = 0 ∧
      (C:ℤ)*n < 6*t-3*t ∧ (C:ℤ)*n < 6*t-2*t ∧ (C:ℤ)*n < 6*t-t := by
  refine ⟨(C:ℤ)+1,((C:ℤ)+1)^2,?_⟩
  have h : (0:ℤ) ≤ C := by positivity
  constructor
  · omega
  refine ⟨rfl,by ring,by ring,by ring,?_,?_,?_⟩ <;> nlinarith [sq_nonneg (C:ℤ)]

theorem phaseObstruction (A B C D E r T : ℤ)
    (phase : 6*D-3*C-2*B+A = E-r+T) (vanish : E-r+T = 0) :
    A-D = 0 ↔ 5*A = (2*B-A)+(3*C-A) := by omega

#print axioms positive
#print axioms rotation
#print axioms reflection
#print axioms sixTurns
#print axioms dihedral
#print axioms phaseTable
#print axioms unitTable
#print axioms liftPair
#print axioms energy
#print axioms classResponse
#print axioms axes
#print axioms rigid
#print axioms fixedZero
#print axioms sharedBand
#print axioms exactBudget
#print axioms vanished
#print axioms equalBins
#print axioms gapOutside
#print axioms samePair
#print axioms blindMode
#print axioms phaseObstruction
end EisensteinSix
