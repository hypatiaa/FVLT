import PhysicalFold

namespace BoundaryPath

theorem width : (3:ℕ)^121 < 4^96 := by norm_num

theorem walk (a b c d e : ℝ) (ha : -48/25 < a) (he : e < 48/25)
    (ab : a+b ≤ -1+3/128) (bc : 1-3/128 ≤ b+c)
    (cd : c+d ≤ -1+3/128) (de : 1-3/128 ≤ d+e) : False := by
  linarith

theorem path (k : ℕ) (h : k ≤ 3) : 2*(2*k) ≤ 3*(k+1) := by omega

theorem loop (k : ℕ) (h : 2*k+1 < 4) : 2*(2*k+1) ≤ 3*(k+1) := by omega

theorem cell (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 1/3 ≤ y ∧ y ≤ 2/3) :
    |x-y| ≤ 2/3 := by
  rw [abs_le]
  constructor <;> linarith

theorem cost (E D R : ℝ) (h : 2*E ≤ 3*D) (hr : |R| ≤ 2*E/3) :
    |R| ≤ D := by linarith

theorem merge {ι : Type} (I : Finset ι) (E D R : ι → ℝ)
    (h : ∀ i ∈ I, 2*E i ≤ 3*D i) (hr : ∀ i ∈ I, |R i| ≤ 2*E i/3) :
    |∑ i ∈ I, R i| ≤ ∑ i ∈ I, D i := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i hi => cost _ _ _ (h i hi) (hr i hi)

theorem aligned (E D R : ℝ) (h : E ≤ D) (hr : |R| ≤ 2*E/3) :
    |R| ≤ 2*D/3 := by linarith

theorem vanish (P Q M r : ℝ) (hp : P = M/3) (hq : Q = M/3) :
    r*(P-M/3)-(-r/2)*(Q-M/3) = 0 := by rw [hp, hq]; ring

theorem transfer (W S M n D C : ℝ) (hd : D ≤ n)
    (h : |W-(4*M/3+S)| ≤ D) (hs : |4*M/3+S| ≤ C*n) :
    |W| ≤ (C+1)*n := by
  rw [abs_le] at *
  constructor <;> linarith

end BoundaryPath
#print axioms BoundaryPath.aligned
#print axioms BoundaryPath.width
#print axioms BoundaryPath.walk
#print axioms BoundaryPath.path
#print axioms BoundaryPath.loop
#print axioms BoundaryPath.cell
#print axioms BoundaryPath.cost
#print axioms BoundaryPath.merge
#print axioms BoundaryPath.vanish
#print axioms BoundaryPath.transfer
