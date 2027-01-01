import ScaleTone
namespace EdgeShift
open Finset
noncomputable section

def part (q x z : ℝ) : ℝ := if q < x then z else 0
def tri (q u x y : ℝ) : ℝ := if q < x ∧ q < y ∧ x*y ≤ u then 1 else 0
def strip (l u x y : ℝ) : ℝ := 1 + if l < x*y ∧ x*y ≤ u then 1 else 0

theorem scale (r n : ℝ) (hr : r^2 = 3) (hp : 0 < r) (hn : 0 < n) :
    n < 2*n/r ∧ (2*n/r)*(r*n)=2*n^2 ∧
    (3/2)*(2*n/r)^2=2*n^2 ∧ (3/2)*n^2 ≤ 2*n^2 := by
  have hr2 : r < 2 := by nlinarith
  refine ⟨(lt_div_iff₀ hp).mpr ?_, ?_, ?_, ?_⟩
  · nlinarith
  · field_simp
  · rw [div_pow,hr]
    ring
  · nlinarith [sq_nonneg n]

theorem support (n q b l u x y : ℝ) (hn : 0 < n) (hq : n < q)
    (hl : l ≤ n*b) (hu : u = q*b)
    (h : (n < x ∧ n < y ∧ x*y ≤ l) ∨ (q < x ∧ q < y ∧ x*y ≤ u)) :
    n < x ∧ n < y ∧ x ≤ b ∧ y ≤ b := by
  rcases h with ⟨hx,hy,hxy⟩ | ⟨hx,hy,hxy⟩
  · refine ⟨hx,hy,?_,?_⟩ <;> by_contra! he <;> nlinarith
  · refine ⟨hq.trans hx,hq.trans hy,?_,?_⟩ <;> by_contra! he <;> nlinarith

theorem atom (n q b l u x y z w : ℝ) (hn : 0 < n) (hq : n < q)
    (hl : l ≤ u) (hu : u = q*b)
    (hx : n < x ∧ x ≤ b) (hy : n < y ∧ y ≤ b) :
    z*w*strip l u x y = 2*(z*w) - part q x z * part q y w +
        z*w*tri q u x y - z*w*tri n l x y := by
  have hi : u < x*y → q < x ∧ q < y := by
    intro h
    constructor <;> by_contra! he <;> nlinarith [hx.1,hx.2,hy.1,hy.2]
  unfold strip part tri
  by_cases h : x*y ≤ u
  · by_cases k : x*y ≤ l <;> by_cases a : q < x <;> by_cases c : q < y <;>
      simp [hx.1,hy.1,a,c,h,k,show l < x*y ↔ ¬ x*y ≤ l by exact not_le.symm] <;> ring
  · have hh := hi (lt_of_not_ge h)
    have k : ¬ x*y ≤ l := fun e => h (e.trans hl)
    simp [hh.1,hh.2,h,k]
    ring

def B (s : Finset ℕ) (x f : ℕ → ℝ) (K : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, f i * f j * K (x i) (x j)

theorem full (s : Finset ℕ) (x f : ℕ → ℝ) (n q b l u : ℝ)
    (hn : 0 < n) (hq : n < q) (hl : l ≤ u) (hu : u = q*b)
    (h : ∀ i ∈ s, n < x i ∧ x i ≤ b) :
    B s x f (strip l u) = 2*(∑ i ∈ s, f i)^2 -
      (∑ i ∈ s, part q (x i) (f i))^2 + B s x f (tri q u) - B s x f (tri n l) := by
  unfold B
  simp only [sq, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mul_comm (f j) (f i), mul_comm (part q (x j) (f j)) (part q (x i) (f i))]
  exact atom n q b l u _ _ _ _ hn hq hl hu (h i hi) (h j hj)

theorem telescope (A E : ℕ → ℝ) (k : ℕ)
    (h : ∀ i, E i = A (i+1) - A i) :
    ∑ i ∈ range k, E i = A k - A 0 := by
  simp_rw [h]
  exact sum_range_sub A k

theorem contraction (u v e M : ℝ) (step : v = (3/4)*(u+e))
    (hu : |u| ≤ 3*M) (he : |e| ≤ M) : |v| ≤ 3*M := by
  rw [step,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/4)]
  linarith [abs_add_le u e]
end
end EdgeShift
#print axioms EdgeShift.scale
#print axioms EdgeShift.support
#print axioms EdgeShift.atom
#print axioms EdgeShift.full
#print axioms EdgeShift.telescope
#print axioms EdgeShift.contraction
