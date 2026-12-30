import BoundaryPath

namespace WideCollar

theorem collision :
    let n : ℕ := 251
    let L := (3*n^4)^128
    L*3^132 < (281*335)^256*4^132 ∧
    (281*337)^256*4^123 < L*3^123 := by
  decide +kernel

theorem walk (a b c d e : ℝ) (ha : -48/25 < a) (he : e < 48/25)
    (ab : a+b ≤ -1+10/256) (bc : 1-10/256 ≤ b+c)
    (cd : c+d ≤ -1+10/256) (de : 1-10/256 ≤ d+e) : False := by
  linarith

theorem spacing (a b c : ℤ) (ab : a < b) (bc : b < c)
    (ha : a%6 = 1 ∨ a%6 = 5) (hb : b%6 = 1 ∨ b%6 = 5)
    (hc : c%6 = 1 ∨ c%6 = 5) : 6 ≤ c-a := by omega

theorem lower (a b : ℤ) (ab : a < b) (h : b-a < 4)
    (ha : a%6 = 1 ∨ a%6 = 5) (hb : b%6 = 1 ∨ b%6 = 5) : b-a = 2 := by omega

theorem reinforce (x y : ℤ) (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (h : x ≠ -y) : |x+y| = 2 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num at *

theorem component (k : ℕ) (h : k ≤ 3) (b : Bool) (l : b = true → 2*k+1 < 4) :
    2*(2*k + if b then 1 else 0) ≤ 3*(k+1) := by
  cases b
  · simpa using BoundaryPath.path k h
  · simpa using BoundaryPath.loop k (l rfl)

theorem slots {ι : Type} (I : Finset ι) (E V : ι → ℕ) (D : ℕ)
    (hv : ∑ i ∈ I, V i ≤ 2*D) (h : ∀ i ∈ I, 2*E i ≤ 3*V i) :
    ∑ i ∈ I, E i ≤ 3*D := by
  have t := Finset.sum_le_sum h
  rw [← Finset.mul_sum, ← Finset.mul_sum] at t
  omega

theorem transfer (W S R E D n C : ℝ) (hw : W = S+R)
    (he : |R| ≤ E) (hd : E ≤ 3*D) (hn : D ≤ n) (hs : |S| ≤ C*n) :
    |W| ≤ (C+3)*n := by
  rw [abs_le] at *
  constructor <;> linarith

end WideCollar
#print axioms WideCollar.collision
#print axioms WideCollar.walk
#print axioms WideCollar.spacing
#print axioms WideCollar.lower
#print axioms WideCollar.reinforce
#print axioms WideCollar.component
#print axioms WideCollar.slots
#print axioms WideCollar.transfer
