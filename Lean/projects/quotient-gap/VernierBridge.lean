import Mathlib
namespace VernierBridge
open Finset

-- Scalar step after the geometric crossing estimate. r = sqrt X.
theorem balance (r m D E S W : ℝ) (hr : 1 ≤ r) (hm : 0 ≤ m)
    (hcross : (S - E / r * W) / r ≤
      (1 + 1/r)*m + D + (1/r)*r^2*((1 + 1/r)*m + D*(1/r)))
    (B : ℝ) (hpaid : E * W ≤ B * r^2) :
    S ≤ m*r^2 + (3*m + 2*D + B)*r := by
  have hp : 0 < r := by linarith
  have eq : (1 + 1/r)*m + D + (1/r)*r^2*((1 + 1/r)*m + D*(1/r)) =
      (m*r^2 + (2*m+2*D)*r + m)/r := by field_simp; ring
  rw [eq, div_le_div_iff_of_pos_right hp] at hcross
  have hh : E / r * W ≤ B*r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    convert hpaid using 1; ring
  linarith [mul_le_mul_of_nonneg_left hr hm]

-- Collapse each row of signed channels once, then compare two disjoint scales.
theorem split_energy {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, (a i + b i)^2) + (∑ i ∈ s, (a i - b i)^2) =
    2 * (∑ i ∈ s, ((a i)^2 + (b i)^2)) := by
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by ring

-- A parent overlap bound suffices when a block is the disjoint union of two children.
theorem parent_bound {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (U V : ℝ)
    (hd : (∑ i ∈ s, ((a i)^2 + (b i)^2)) ≤ U)
    (hc : 2 * (∑ i ∈ s, a i * b i) ≤ V - U) :
    (∑ i ∈ s, (a i + b i)^2) ≤ V := by
  have e : (∑ i ∈ s, (a i + b i)^2) =
      (∑ i ∈ s, ((a i)^2 + (b i)^2)) + 2 * (∑ i ∈ s, a i * b i) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith

-- Input rows are MCP G components multiplied by 72, in conductor order.
def energy (xs : List ℤ) : ℤ := (xs.map fun x => x*x).sum
def cross (rows : List (List ℤ)) : ℤ :=
  energy (rows.map List.sum) - (rows.map energy).sum
def pairLast (rows : List (List ℤ)) : ℤ :=
  (rows.map fun row => (2 : ℤ) * row[10]! * row[11]!).sum
def rows6 : List (List ℤ) := [[0,-24,-9,16,225,8,63,-172,231,52,102,-60],[0,-24,-27,112,75,-8,9,344,165,416,714,600],[0,-24,36,48,450,-24,-45,258,-165,312,-918,1440],[0,24,-27,-80,-225,8,-9,-688,-231,-260,-2040,1080],[0,8,-18,-16,-50,24,-18,-344,132,-468,-918,300],[0,8,-18,-48,-50,-24,0,0,-66,156,102,-60],[0,8,0,48,250,24,0,774,462,-624,-714,420],[0,24,-36,-16,150,-8,-9,430,231,-208,-306,180],[0,0,0,0,0,0,0,0,0,0,0,0],[0,8,-9,16,25,8,-9,-172,-33,52,102,-60],[0,8,-9,16,25,8,-9,-172,-33,52,102,-60]]
def rows12 : List (List ℤ) := [[0,-48,-36,128,300,0,72,172,396,468,816,540],[0,0,9,-32,225,-16,-54,-430,-396,52,-2958,2520],[0,16,-36,-64,-100,0,-18,-344,66,-312,-816,240],[0,32,-36,32,400,16,-9,1204,693,-832,-1020,600],[0,8,-9,16,25,8,-9,-172,-33,52,102,-60],[0,8,-9,16,25,8,-9,-172,-33,52,102,-60]]
set_option maxRecDepth 4096 in
theorem widths :
    cross rows6 = 35431 * 48 ∧ cross rows12 = -(632551 * 16) ∧
    pairLast rows6 = -(52105 * 144) ∧ pairLast rows12 = -(27200 * 576) ∧
    energy (rows6.map List.sum) = 3122 * 72^2 ∧
    energy (rows12.map List.sum) = 2334 * 72^2 := by decide +kernel
-- A disjoint slot certificate for an aggregate crossing. No assertion that
-- the needed slots exist for a given arithmetic population.
theorem slots {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (f : ι → κ) (charge : ι → ℝ) (cap : κ → ℝ)
    (unique : Set.InjOn f (↑s)) (inside : ∀ i ∈ s, f i ∈ t)
    (paid : ∀ i ∈ s, charge i ≤ cap (f i)) (nn : ∀ j ∈ t, 0 ≤ cap j) :
    ∑ i ∈ s, charge i ≤ ∑ j ∈ t, cap j := by
  have sub : s.image f ⊆ t := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact inside i hi
  calc
    _ ≤ ∑ i ∈ s, cap (f i) := sum_le_sum paid
    _ = ∑ j ∈ s.image f, cap j := (sum_image unique).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => nn j hj)

-- A half-turn on the 72-cell population keeps conductor 36 and negates 72.
theorem half_turn (a b : ℝ) :
    (a+b)^2 - (a-b)^2 = 4*a*b := by ring
end VernierBridge

#print axioms VernierBridge.balance
#print axioms VernierBridge.split_energy
#print axioms VernierBridge.parent_bound
#print axioms VernierBridge.widths
#print axioms VernierBridge.slots
#print axioms VernierBridge.half_turn
