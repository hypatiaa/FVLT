import Mathlib

namespace SquareOffset
open Finset

def mid (n d : ℕ) : Prop := 3*n^2 < 2*d^2 ∧ d^2 ≤ 2*n^2
def hit (n d e : ℕ) : Prop := 3*n^2 < 2*(d*e) ∧ d*e ≤ 2*n^2

theorem clique {n d e : ℕ} (hd : mid n d) (he : mid n e) : hit n d e := by
  unfold mid at hd he
  unfold hit
  rcases le_total d e with h|h
  · constructor <;> nlinarith [hd.1,he.2,Nat.mul_le_mul_left d h,Nat.mul_le_mul_left e h]
  · constructor <;> nlinarith [he.1,hd.2,Nat.mul_le_mul_left e h,Nat.mul_le_mul_left d h]

theorem lowEmpty {n d e : ℕ} (h : d ≤ e) (l : 2*e^2 ≤ 3*n^2) : ¬hit n d e := by
  intro a
  nlinarith [a.1,Nat.mul_le_mul_left e h]

theorem highEmpty {n d e : ℕ} (h : d ≤ e) (l : 2*n^2 < d^2) : ¬hit n d e := by
  intro a
  nlinarith [a.2,Nat.mul_le_mul_left d h]

open scoped Classical in
noncomputable def edge (n : ℕ) (a : ℕ → ℤ) (d e : ℕ) : ℤ :=
  if hit n d e then a d * a e else 0

open scoped Classical in
noncomputable def core (n : ℕ) (a : ℕ → ℤ) (d : ℕ) : ℤ :=
  if mid n d then a d else 0

noncomputable def between (n : ℕ) (a : ℕ → ℤ) (d e : ℕ) : ℤ :=
  edge n a d e - core n a d * core n a e

open scoped Classical in
theorem betweenSpec (n : ℕ) (a : ℕ → ℤ) (d e : ℕ) :
    between n a d e = if hit n d e ∧ ¬ (mid n d ∧ mid n e) then a d*a e else 0 := by
  classical
  by_cases h : mid n d
  · by_cases k : mid n e
    · simp [between,core,edge,h,k,clique h k]
    · simp [between,core,edge,k]
  · simp [between,core,edge,h]

noncomputable def upper (s : Finset ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  ∑ d ∈ s, ∑ e ∈ s, if d < e then f d e else 0

theorem split (n : ℕ) (s : Finset ℕ) (a : ℕ → ℤ) :
    upper s (edge n a) = upper s (between n a) +
      upper s (fun d e => core n a d * core n a e) := by
  unfold upper
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : d < e <;> simp [h,between]

theorem offDiag (s : Finset ℕ) (v : ℕ → ℤ) :
    2 * upper s (fun d e => v d * v e) =
      (∑ d ∈ s, v d)^2 - ∑ d ∈ s, v d^2 := by
  let f := fun d e : ℕ => if d < e then v d*v e else 0
  have rev : (∑ d ∈ s, ∑ e ∈ s, f d e) = ∑ d ∈ s, ∑ e ∈ s, f e d := sum_comm
  rw [two_mul,eq_sub_iff_add_eq,pow_two,sum_mul_sum]
  unfold upper
  change (∑ d ∈ s, ∑ e ∈ s, f d e) + (∑ d ∈ s, ∑ e ∈ s, f d e) + _ = _
  conv_lhs => lhs; rhs; rw [rev]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_add_distrib]
  have diag : v d ^ 2 = ∑ e ∈ s, if d = e then v d*v e else 0 := by
    simp [hd,pow_two]
  rw [diag,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases lt_trichotomy d e with h|h|h
  · simp [f,h,not_lt_of_ge h.le,h.ne]
  · subst e; simp [f]
  · simp [f,h,not_lt_of_ge h.le,h.ne',mul_comm]

theorem identity (n : ℕ) (s : Finset ℕ) (a : ℕ → ℤ) (m : ℤ) :
    2 * upper s (edge n a) + m*(m-1) =
    2 * upper s (between n a) + m^2 + (∑ d ∈ s, core n a d)^2 -
      ((∑ d ∈ s, (core n a d)^2) + m) := by
  rw [split,mul_add,offDiag]
  ring

theorem correction (n : ℕ) (s : Finset ℕ) (a : ℕ → ℤ)
    (unit : ∀ d ∈ s, |a d| ≤ 1) :
    (∑ d ∈ s, (core n a d)^2) + |∑ d ∈ s, a d| ≤ 2*(s.card : ℤ) := by
  have h : (∑ d ∈ s, (core n a d)^2) ≤ ∑ _d ∈ s, (1:ℤ) := by
    refine sum_le_sum fun d hd => ?_
    have b := abs_le.mp (unit d hd)
    unfold core
    split <;> nlinarith [b.1,b.2]
  have k := (abs_sum_le_sum_abs a s).trans (sum_le_sum unit)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h k
  omega

theorem residual (B C X m u k r : ℤ)
    (balance : 2*B = 2*X + u^2 - k) (triangle : 2*C = m*(m-1))
    (lo : 0 ≤ k+m) (hi : k+m ≤ 2*r) :
    |2*|B+C| - (|2*X+m^2+u^2|)| ≤ 2*r := by
  have h : 2*(B+C) = 2*X+m^2+u^2-(k+m) := by
    linear_combination balance + triangle
  have q : 2*|B+C| = |2*(B+C)| := by rw [abs_mul]; norm_num
  rw [q,h]
  rw [abs_le]
  generalize 2*X+m^2+u^2 = y
  rcases le_total 0 (y-(k+m)) with p|p
  · rw [abs_of_nonneg p,abs_of_nonneg (show 0 ≤ y by omega)]; omega
  rw [abs_of_nonpos p]
  rcases le_total 0 y with q'|q'
  · rw [abs_of_nonneg q']; omega
  rw [abs_of_nonpos q']; omega

theorem necessary (B C X m u k A : ℤ)
    (balance : 2*B = 2*X + u^2 - k) (triangle : 2*C = m*(m-1))
    (budget : |B+C| ≤ A) (large : 2*A+k+m < m^2+u^2) : X < 0 := by
  have h : 2*(B+C) = 2*X+m^2+u^2-(k+m) := by
    linear_combination balance + triangle
  have b := (abs_le.mp budget).2
  omega

noncomputable def debit (n : ℕ) (s : Finset ℕ) (a : ℕ → ℤ) (d : ℕ) : ℤ :=
  core n a d ^ 2 + (if 0 ≤ ∑ i ∈ s, a i then a d else -a d)

theorem debitSum (n : ℕ) (s : Finset ℕ) (a : ℕ → ℤ) :
    ∑ d ∈ s, debit n s a d = (∑ d ∈ s, core n a d ^ 2) + |∑ d ∈ s, a d| := by
  unfold debit
  rw [sum_add_distrib]
  by_cases p : 0 ≤ ∑ i ∈ s, a i
  · simp [p,abs_of_nonneg p]
  · simp [p,abs_of_neg (lt_of_not_ge p),sum_neg_distrib]

theorem debitBound (n : ℕ) (s : Finset ℕ) (a : ℕ → ℤ) (d : ℕ) (h : |a d| ≤ 1) :
    |debit n s a d| ≤ 2 := by
  have b := abs_le.mp h
  unfold debit core
  rw [abs_le]
  split_ifs <;> constructor <;> nlinarith [b.1,b.2]

def funded (s : Finset ℕ) (A z : ℤ) : Prop :=
  ∃ p : ℕ → ℤ, (∀ d ∈ s, |p d| ≤ A) ∧ (∑ d ∈ s, p d) = z

theorem transfer {s : Finset ℕ} {A z w : ℤ} (c : ℕ → ℤ)
    (h : ∀ d ∈ s, |c d| ≤ 2) (eq : w = z + ∑ d ∈ s, c d)
    (f : funded s A z) : funded s (A+2) w := by
  obtain ⟨p,b,r⟩ := f
  refine ⟨fun d => p d + c d,fun d hd => (abs_add_le _ _).trans
    (add_le_add (b d hd) (h d hd)), ?_⟩
  rw [sum_add_distrib,r,eq]

theorem sameOwners (n : ℕ) (s : Finset ℕ) (a : ℕ → ℤ)
    (unit : ∀ d ∈ s, |a d| ≤ 1) (A z w : ℤ)
    (eq : w = z + ((∑ d ∈ s, core n a d ^ 2) + |∑ d ∈ s, a d|)) :
    (funded s A z → funded s (A+2) w) ∧ (funded s A w → funded s (A+2) z) := by
  have h : ∀ d ∈ s, |debit n s a d| ≤ 2 := fun d hd => debitBound n s a d (unit d hd)
  constructor
  · exact transfer (debit n s a) h (by rw [debitSum,eq])
  · apply transfer (fun d => -debit n s a d) (fun d hd => by rw [abs_neg]; exact h d hd)
    rw [sum_neg_distrib,debitSum,eq]
    ring

def sites66 : Finset ℕ := {67,71,73,77,79,83,85,89,91,95,97,101,103,107,109,113}
def sign66 (d : ℕ) : ℤ := if d ∈ ([77,85,91,95] : List ℕ) then 1 else -1
def check66 : ℤ := ∑ d ∈ sites66, ∑ e ∈ sites66,
  if d < e ∧ 3*66^2 < 2*(d*e) ∧ d*e ≤ 2*66^2 then sign66 d * sign66 e else 0

theorem reinforce : upper sites66 (edge 66 sign66) = 14 ∧
    (∑ d ∈ sites66, sign66 d) = -8 := by
  have e : upper sites66 (edge 66 sign66) = check66 := by
    unfold upper check66
    refine sum_congr rfl fun d _ => sum_congr rfl fun j _ => ?_
    unfold edge hit
    by_cases h : d < j
    · simp [h]
    · simp [h]
  rw [e]
  decide +kernel

#print axioms clique
#print axioms lowEmpty
#print axioms highEmpty
#print axioms betweenSpec
#print axioms split
#print axioms offDiag
#print axioms identity
#print axioms correction
#print axioms residual
#print axioms necessary
#print axioms debitSum
#print axioms debitBound
#print axioms transfer
#print axioms sameOwners
#print axioms reinforce
end SquareOffset
