import Mathlib
open Finset
namespace Ratio38
def edge (p q : Bool) (x y : ℤ) : ℤ × ℤ :=
  if p && q then (2,-1) else if p || q then (x*y,0) else (0,x*y)

theorem edgeSize (p q : Bool) (x y : ℤ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(edge p q x y).1| + |(edge p q x y).2| ≤ 3 := by
  have h : |x*y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg y) (by decide)).trans (by decide)
  rw [abs_mul] at h
  cases p <;> cases q <;> simp [edge] <;> omega

theorem primeRead (p q : Bool) (x y : ℤ) (hx : p = true → x = -1)
    (hy : q = true → y = -1) :
    (edge p q x y).1 = - ((if p then y else 0) + (if q then x else 0)) ∧
    (edge p q x y).1 + (edge p q x y).2 = x*y := by
  cases p <;> cases q <;> simp_all [edge]

theorem slots (s : Finset ℕ) (L g t Y : ℕ) (hL : 0 < L) (hg : 0 < g)
    (cop : Nat.Coprime g L)
    (band : ∀ u ∈ s, Y ≤ g*u ∧ g*u < 2*Y)
    (same : ∀ u ∈ s, g*u/L = (g*u+g*t)/L)
    (odd : ∀ u ∈ s, (g*u%L)%2 = 1) :
    s.card ≤ (Y/(g*L)+2)*((L-g*t)/2) := by
  let f : ℕ → ℕ × ℕ := fun u => (u/L-Y/(g*L), (g*u%L)/2)
  have lower (u) (hu : u ∈ s) : Y/(g*L) ≤ u/L := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right (Nat.div_le_of_le_mul (band u hu).1)
  refine le_trans (card_le_card_of_injOn (t := range (Y/(g*L)+2) ×ˢ range ((L-g*t)/2)) f ?_ ?_) (by simp)
  · intro u hu
    have hlo := lower u hu
    have hhi : u/L ≤ 2*Y/(g*L) := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right ((Nat.le_div_iff_mul_le hg).mpr (by rw [mul_comm]; exact (band u hu).2.le))
    have two : 2*Y/(g*L) < 2*(Y/(g*L))+2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have h := Nat.mod_lt Y (show 0 < g*L by positivity)
      have h' := Nat.mod_add_div Y (g*L)
      nlinarith
    have he := Nat.mod_add_div (g*u) L
    have hf := Nat.mod_add_div (g*u+g*t) L
    have hm := Nat.mod_lt (g*u+g*t) hL
    rw [← same u hu] at hf
    have ho := odd u hu
    simp [f]
    constructor <;> omega
  · intro u hu v hv eq
    have hu' := lower u hu
    have hv' := lower v hv
    have uo := odd u hu
    have vo := odd v hv
    simp only [f, Prod.mk.injEq] at eq
    have em : g*u ≡ g*v [MOD L] := by unfold Nat.ModEq; omega
    have hm : u%L = v%L := Nat.ModEq.cancel_left_of_coprime cop.symm em
    have ed : u/L = v/L := by omega
    have := Nat.mod_add_div u L
    rw [hm, ed, Nat.mod_add_div] at this
    exact this.symm
theorem edgeBudget (s : Finset ℕ) (L g t Y G : ℕ) (hL : 0 < L) (hg : 0 < g)
    (cop : Nat.Coprime g L)
    (band : ∀ u ∈ s, Y ≤ g*u ∧ g*u < 2*Y)
    (same : ∀ u ∈ s, g*u/L = (g*u+g*t)/L)
    (odd : ∀ u ∈ s, (g*u%L)%2 = 1)
    (x : ℕ → ℤ) (p : ℕ → Bool) (hx : ∀ u, |x u| ≤ 1)
    (narrow : 3*(Y/(g*L)+2)*((L-g*t)/2) ≤ Y/(G*g)) :
    |∑ u ∈ s, (edge (p u) (p (u+t)) (x u) (x (u+t))).1| +
    |∑ u ∈ s, (edge (p u) (p (u+t)) (x u) (x (u+t))).2| ≤ (↑(Y/(G*g)) : ℤ) := by
  refine le_trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)) ?_
  rw [← sum_add_distrib]
  refine le_trans (sum_le_sum (fun u _ => edgeSize (p u) (p (u+t)) (x u) (x (u+t)) (hx u) (hx (u+t)))) ?_
  rw [sum_const, nsmul_eq_mul]
  have hs := slots s L g t Y hL hg cop band same odd
  have h : s.card * 3 ≤ Y/(G*g) := by
    rw [mul_assoc, mul_left_comm] at narrow
    nlinarith
  exact_mod_cast h

theorem narrowEnough (L g t Y G : ℕ) (hL : 0 < L) (hg : 0 < g) (hG : 0 < G)
    (large : 6*g*L ≤ Y) (margin : 2*G*(L-g*t) ≤ L) :
    3*(Y/(g*L)+2)*((L-g*t)/2) ≤ Y/(G*g) := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*L by positivity)
  have h1 : 3*(Y/(g*L)+2)*(g*L) ≤ 4*Y := by
    nlinarith [Nat.div_mul_le_self Y (g*L)]
  have h2 : 4*((L-g*t)/2)*G ≤ L := by
    nlinarith [Nat.mul_le_mul_left (2*G) (Nat.div_mul_le_self (L-g*t) 2)]
  calc
    _ = (3*(Y/(g*L)+2)*(g*L)) * (4*((L-g*t)/2)*G) := by ring
    _ ≤ 4*Y*L := Nat.mul_le_mul h1 h2
    _ = _ := by ring

#print axioms edgeBudget
#print axioms narrowEnough
#print axioms slots
#print axioms primeRead
#print axioms edgeSize
end Ratio38
