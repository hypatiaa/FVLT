import Mathlib
namespace GridPen
open Finset
variable {ι κ : Type}

theorem split (a b c d : ℂ) :
    let w := (a+b+c+d)/4
    let x := (a-b+c-d)/4
    let y := (a+b-c-d)/4
    let z := (a-b-c+d)/4
    w+x+y+z=a ∧ w-x+y-z=b ∧ w+x-y-z=c ∧ w-x-y+z=d := by
  dsimp
  exact ⟨by ring, by ring, by ring, by ring⟩

theorem positiveBlock (x : ℝ) (p : 0 < x) :
    0 < 1/x-1/(x+4)-1/(x+6)+1/(x+10) := by
  have a : 0 < x+4 := by linarith
  have b : 0 < x+6 := by linarith
  have c : 0 < x+10 := by linarith
  field_simp
  nlinarith

theorem frequency (a m v r s : ℝ) :
    v*m*(s-r) = (a/6)*s-(a/6)*r+(v*m-a/6)*(s-r) := by ring

theorem shift (v i j H : ℝ) (a : 0 ≤ i) (b : i ≤ H)
    (c : 0 ≤ j) (d : j ≤ H) : |v*(i-j)| ≤ |v| * H := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)

theorem physical (m n a b c d : ℝ) (h : b ≤ c)
    (x : a < m*n ∧ m*n ≤ b) (y : c < m*n ∧ m*n ≤ d) : False :=
  (not_lt.mpr (x.2.trans h)) y.1

theorem disjointSum (s : Finset ι) (cells : ι → Finset κ) (whole : Finset κ)
    (h : Set.PairwiseDisjoint (↑s : Set ι) cells)
    (u : ∀ i ∈ s, cells i ⊆ whole) (f : κ → ℝ) (p : ∀ n, 0 ≤ f n) :
    ∑ i ∈ s, ∑ n ∈ cells i, f n ≤ ∑ n ∈ whole, f n := by
  classical
  rw [← sum_biUnion h]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => p n)
  intro n hn
  obtain ⟨i,hi,hni⟩ := mem_biUnion.mp hn
  exact u i hi hni

theorem energy (a b z : ℂ) (h : ‖z‖ ≤ 1) :
    2*‖z*a*b‖ ≤ ‖a‖^2+‖b‖^2 := by
  rw [norm_mul,norm_mul]
  have q := mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg a) (norm_nonneg b))
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem scale (X M P : ℝ) (m : 0 < M) :
    M * (X/M) * P = X*P := by field_simp

theorem budgets (X L P E H : ℝ) (l : 0 < L) (p : 0 < P) :
    X/L*(L/P*E)*(H*P) = X*P*E*(H/P) ∧
    X/L*(L/P*E)*P^2 = X*P*E := by
  constructor <;> field_simp

theorem margins (p l : ℚ) (u : l ≤ 67/100)
    (g : 21/100*(1-l)+1/1000 ≤ p) :
    17/100*(1-l+p+1/1000) < p-14/10000 ∧
    398/1000 < 1-l+p-2/1000 ∧
    (857:ℚ)^6/1000^6 < 398/1000 ∧ (85:ℚ)/100 < 857/1000 := by
  norm_num
  constructor <;> linarith
end GridPen
#print axioms GridPen.split
#print axioms GridPen.positiveBlock
#print axioms GridPen.frequency
#print axioms GridPen.shift
#print axioms GridPen.physical
#print axioms GridPen.disjointSum
#print axioms GridPen.energy
#print axioms GridPen.scale
#print axioms GridPen.budgets
#print axioms GridPen.margins
