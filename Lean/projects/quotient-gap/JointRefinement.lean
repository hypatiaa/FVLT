import Mathlib
namespace JointRefinement
open Finset

-- Residue packet, ordered 1,...,6 on the quotient gap.
def packet (a b c d e f : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (a+b+c+d+e+f,-a+b-c+d-e+f,-a-b+2*c-d-e+2*f,a-b-2*c-d+e+2*f)

theorem decode (a b c d e f A R S T : ℤ)
    (h : packet a b c d e f = (A,R,S,T)) :
    2*(b+d+f) = A+R ∧ 3*(c+f) = A+S ∧ 6*f = A+R+S+T := by
  simp only [packet,Prod.mk.injEq] at h
  omega

theorem collision :
    packet (-3) 5 4 1 6 (-6) = (7,-7,-13,-23) ∧
    packet 6 1 1 2 0 (-3) = (7,-7,-13,-5) := by decide

theorem notDetermined :
    ¬ ∃ F : ℤ → ℤ → ℤ → ℤ, ∀ a b c d e f A R S T : ℤ,
      packet a b c d e f = (A,R,S,T) → F A R S = f := by
  rintro ⟨F,h⟩
  have h1 := h _ _ _ _ _ _ _ _ _ _ collision.1
  have h2 := h _ _ _ _ _ _ _ _ _ _ collision.2
  omega

theorem mixed (A B C D : ℤ) :
    (A-B)+(B-D) = (A-C)+(C-D) ∧
    6*(A-D) = 5*A-(2*B-A)-(3*C-A)-(6*D-2*B-3*C+A) := by
  constructor <;> ring

theorem compensation (x y : ℤ) :
    |x+y| < |x|+|y| ↔ (x < 0 ∧ 0 < y) ∨ (y < 0 ∧ 0 < x) := by
  rcases le_total 0 x with a|a <;> rcases le_total 0 y with b|b <;>
    rcases le_total 0 (x+y) with c|c <;>
    simp only [abs_eq_max_neg] <;> omega

def fee (x : ℤ) : ℕ := (x.natAbs+2)/3

theorem pays (x : ℤ) (k : ℕ) : fee x ≤ k ↔ |x| ≤ 3*(k:ℤ) := by
  unfold fee
  rw [← Int.natCast_natAbs]
  omega

theorem merge (x y : ℤ) : fee (x+y) ≤ fee x + fee y := by
  have h := (pays x (fee x)).mp le_rfl
  have k := (pays y (fee y)).mp le_rfl
  apply (pays _ _).mpr
  exact (abs_add_le x y).trans (by omega)

theorem trap37 :
    fee (13-8) < fee (13-4) ∧
    fee (13-4)+fee (4-1)+fee (1-0) = 5 ∧
    fee (13-8)+min (fee (8-1)+fee 1) (fee (8-4)+fee 4) = 6 := by decide

-- A is the undoubled live mass. One owner covers three undoubled units.
def fits (A : ℕ → ℤ) (H : ℕ → ℕ) (q t : ℕ) : Prop :=
  fee (A q - A t) + H t ≤ H q

def owners (H : ℕ → ℕ) (q t : ℕ) := Ico (H t) (H q)

theorem capacity {A : ℕ → ℤ} {H : ℕ → ℕ} {q t : ℕ} (h : fits A H q t) :
    |A q - A t| ≤ 3*((owners H q t).card:ℤ) := by
  apply (pays _ _).mp
  simp only [owners,Nat.card_Ico]
  unfold fits at h
  omega

theorem noReuse (H : ℕ → ℕ) {q t u v : ℕ} (later : H u ≤ H t) :
    Disjoint (owners H q t) (owners H u v) := by
  apply disjoint_left.mpr
  intro d a b
  exact (not_lt_of_ge (le_trans later (mem_Ico.mp a).1)) (mem_Ico.mp b).2

theorem combine {A : ℕ → ℤ} {H : ℕ → ℕ} {q t u : ℕ}
    (a : fits A H q t) (b : fits A H t u) : fits A H q u := by
  have h := merge (A q - A t) (A t - A u)
  rw [sub_add_sub_cancel] at h
  unfold fits at *
  omega

theorem propagate {A : ℕ → ℤ} {H : ℕ → ℕ} {q t : ℕ}
    (h : fits A H q t) (k : |A t| ≤ 3*(H t:ℤ)) : |A q| ≤ 3*(H q:ℤ) := by
  have b := merge (A q - A t) (A t)
  rw [sub_add_cancel] at b
  have c := (pays _ _).mpr k
  apply (pays _ _).mp
  unfold fits at h
  omega

theorem reserve (A : ℕ → ℤ) (H : ℕ → ℕ) (w : ℕ) (ok : ℕ → Prop)
    (endMass : ∀ q, w ≤ q → A q = 0)
    (move : ∀ q, ok q → q < w → ∃ t, q < t ∧ ok t ∧ fits A H q t)
    (q : ℕ) (hq : ok q) : |A q| ≤ 3*(H q:ℤ) := by
  by_cases he : w ≤ q
  · rw [endMass q he,abs_zero]
    omega
  obtain ⟨t,lt,ht,h⟩ := move q hq (by omega)
  exact propagate h (reserve A H w ok endMass move t ht)
termination_by w-q
decreasing_by omega

theorem rootBound {A : ℕ → ℤ} {H : ℕ → ℕ} {W D : ℤ} {n r : ℕ}
    (eq : W = D + 2*A 2) (h : |A 2| ≤ 3*(H 2:ℤ))
    (room : |D| + 6*(H 2:ℤ) ≤ 6*(r:ℤ)) (size : r ≤ n) :
    |W| ≤ 6*(n:ℤ) := by
  rw [eq,abs_le]
  have d := abs_le.mp (le_refl |D|)
  have e := abs_le.mp h
  omega

-- First two arguments represent the part of the sixth bin at gaps 2q' and 3q',
-- last argument is the part at q', where q' = 6q.
def tailCost (x y z : ℤ) :=
  min (fee (y+z) + fee x) (fee (x+z) + fee y)

theorem sameSpectrum :
    packet (-3) 0 7 2 4 (0-6+4) = (8,-8,7,-19) ∧
    packet (-4) 0 7 2 5 (-1-5+4) = (8,-8,7,-19) ∧
    tailCost (-6) 4 0 = 4 ∧ tailCost (-5) 4 (-1) = 3 := by decide

theorem jointReserve (A : ℕ → ℤ) (H : ℕ → ℕ) (w : ℕ) (ok : ℕ → Prop)
    (endMass : ∀ q, w ≤ q → A q = 0)
    (step : ∀ q, ok q → q < w →
      (ok (2*q) ∧ fits A H q (2*q)) ∨
      (ok (3*q) ∧ fits A H q (3*q)) ∨
      (ok (6*q) ∧ fits A H q (6*q)))
    (positive : ∀ q, ok q → 0 < q)
    (start : ok 2) (W D : ℤ) (n r : ℕ)
    (eq : W = D + 2*A 2)
    (room : |D| + 6*(H 2:ℤ) ≤ 6*(r:ℤ)) (size : r ≤ n) :
    |W| ≤ 6*(n:ℤ) := by
  apply rootBound eq _ room size
  apply reserve A H w ok endMass _ 2 start
  intro q h lt
  have p := positive q h
  rcases step q h lt with a|a|a
  · exact ⟨2*q,by omega,a⟩
  · exact ⟨3*q,by omega,a⟩
  · exact ⟨6*q,by omega,a⟩

#print axioms decode
#print axioms collision
#print axioms notDetermined
#print axioms mixed
#print axioms compensation
#print axioms pays
#print axioms merge
#print axioms trap37
#print axioms capacity
#print axioms noReuse
#print axioms combine
#print axioms propagate
#print axioms reserve
#print axioms rootBound
#print axioms sameSpectrum
#print axioms jointReserve
end JointRefinement
