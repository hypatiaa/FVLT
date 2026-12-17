import Geometry
import Walker
import Play

namespace GardenComparison
open GardenLift GardenGeometry Real
noncomputable section

def bill (price : Edge → ℝ) (w : List Nat) := ((edges 1 w).map price).sum

theorem equal_bill (price : Edge → ℝ) : bill price A = bill price B :=
  (same_edges.map price).sum_eq

theorem no_decoder (price : Edge → ℝ) (read : Nat → ℝ → ℤ)
    (h : ∀ w, legal w = true → read (finish w) (bill price w) = run test 1 w) : False := by
  have a := h A legal_twins.1
  have b := h B legal_twins.2.1
  rw [equal_bill, show finish A = finish B by decide +kernel, closed] at a
  exact folded (b.symm.trans a)

theorem sheet_return (k : ℝ) :
    let pos := fun w : List Nat => H k (1/(finish w : ℝ)) (1/(finish w : ℝ))
    pos A = pos [] ∧ pos B = pos [] := by
  dsimp only
  rw [show finish A = finish [] by decide +kernel, show finish B = finish [] by decide +kernel]
  exact ⟨rfl,rfl⟩

-- Any continuous height path must pass the opposite meridian. Its
-- horizontal variation alone is at least 7/10. No geodesic solver is used.
theorem surface_detour (r t : ℝ → ℝ) (ht : Continuous t)
    (nn : ∀ x, 0 ≤ r x) (a : t 0 = 2/5) (b : t 1 = 1/2)
    (c : r 0 = 1/5) (d : r 1 = 1/2) :
    let X := fun y => (H (2*π*10) (r y) (t y)).1
    ∃ y ∈ Set.Icc (0:ℝ) 1, 7/10 ≤ |X y-X 0| + |X 1-X y| := by
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    ht.continuousOn (show (9/20:ℝ) ∈ Set.Icc (t 0) (t 1) by rw [a,b]; constructor <;> norm_num)
  refine ⟨y,hy,?_⟩
  dsimp only [H]
  rw [a,b,c,d,ey,show 2*π*10*(9/20) = π+4*(2*π) by ring,
      show 2*π*10*(2/5) = 0+4*(2*π) by ring,
      show 2*π*10*(1/2) = 0+5*(2*π) by ring]
  simp only [show (4:ℝ) = ↑(4:ℕ) by norm_num,show (5:ℝ) = ↑(5:ℕ) by norm_num,
    Real.cos_add_nat_mul_two_pi, Real.cos_pi, Real.cos_zero]
  norm_num
  have := nn y
  rw [abs_of_nonpos (by linarith),abs_of_nonneg (by linarith)]
  linarith

theorem gap : √(1/10 : ℝ) < 7/10 := by
  rw [Real.sqrt_lt (by norm_num)] <;> norm_num

-- At twist 2 the plane x=-1/10 isolates the first bead.
theorem sliding :
    (H (2*π*2) (1/3) (1/3)).1 < -1/10 ∧
    -1/10 < (H (2*π*2) (1/5) (2/5)).1 ∧
    -1/10 < (H (2*π*2) (1/2) (1/2)).1 := by
  dsimp only [H]
  rw [show 2*π*2*(1/3) = π/3+π by ring, Real.cos_add_pi, Real.cos_pi_div_three,
      show 2*π*2*(2/5) = -(2*π/5)+2*π by ring,Real.cos_add_two_pi,Real.cos_neg,
      show 2*π*2*(1/2) = 2*π by ring,Real.cos_two_pi]
  have h : 0 < cos (2*π/5) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  constructor
  · norm_num
  constructor
  · linarith
  · norm_num

end
#print axioms equal_bill
#print axioms no_decoder
#print axioms surface_detour
#print axioms sliding
#print axioms GardenGeometry.metric
end GardenComparison
