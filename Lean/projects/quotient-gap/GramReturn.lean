import WeilGram
namespace GramReturn
open Finset
noncomputable section

def pen (N A k s : ℝ) : ℂ :=
  (A:ℂ) * Complex.exp (((Real.pi*k*s/N : ℝ):ℂ)*Complex.I)

theorem ratio (N A t₁ t₂ s : ℝ) (ha : A ≠ 0) :
    pen N A (N*t₁+t₂) s / pen N A (N*t₁-t₂) s =
    Complex.exp (((2*Real.pi*t₂*s/N : ℝ):ℂ)*Complex.I) := by
  unfold pen
  rw [mul_div_mul_left _ _ (show (A:ℂ) ≠ 0 by exact_mod_cast ha), ← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem mode (N A t₁ t₂ s : ℝ) (ha : A ≠ 0) (j : ℕ) :
    (pen N A (N*t₁+t₂) s / pen N A (N*t₁-t₂) s)^j =
    Complex.exp (((2*Real.pi*(j*t₂)*s/N : ℝ):ℂ)*Complex.I) := by
  rw [ratio _ _ _ _ _ ha, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem tick (N t j : ℕ) (hn : 0 < N) :
    N ∣ t*j ↔ N / Nat.gcd N t ∣ j := by
  have hp := Nat.gcd_pos_of_pos_left t hn
  have h : Nat.Coprime (N/Nat.gcd N t) (t/Nat.gcd N t) :=
    Nat.coprime_div_gcd_div_gcd hp
  have he : N ∣ t*j ↔ N/Nat.gcd N t ∣ (t/Nat.gcd N t)*j := by
    symm
    rw [← Nat.mul_dvd_mul_iff_left hp, ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left N t), Nat.mul_div_cancel' (Nat.gcd_dvd_right N t)]
  rw [he]
  exact ⟨h.dvd_of_dvd_mul_left,fun h' => dvd_mul_of_dvd_right h' _⟩

theorem symbol (R Q A s a : ℂ) (h : R = Q*A) :
    2*(R-1)^2 - (R-Q)^2 + (Q^2-1)*((a*s-1)*A+1) =
    R^2-4*R+1+R*Q+A+a*s*(R*Q-A) := by
  rw [h]; ring

theorem mesh (j g t : ℝ) (hg : 1/1000 ≤ g)
    (ht : |t-g| ≤ 1/10000000000) (hj : |j-t| ≤ 121/200000) :
    3/10000 ≤ j := by
  linarith [(abs_le.mp ht).1,(abs_le.mp hj).1]

theorem large (u v w : ℂ) (hu : 160 ≤ ‖u‖)
    (hv : 1/5*‖u‖ ≤ ‖v‖) (hw : ‖w‖ ≤ 15) :
    ‖u‖/10 ≤ ‖v+w‖ := by
  have h := norm_sub_le (v+w) w
  rw [add_sub_cancel_right] at h
  linarith

theorem recurrence (x y u v : ℂ) (hu : ‖u‖=1) (hy : ‖y‖ ≤ 4) :
    ‖x*u-y*v‖ ≤ ‖x-y‖ + 4*‖u-v‖ := by
  rw [show x*u-y*v=(x-y)*u+y*(u-v) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,hu,mul_one]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hy (norm_nonneg _)) _

theorem entry {ι : Type} [Fintype ι] (H : Matrix ι ι ℝ) (a b : ι)
    (L : ℝ) (hl : 0 ≤ L) (ht : Matrix.trace (H.transpose*H) ≤ L^2) :
    |H a b| ≤ L := by
  rw [WeilGram.energy] at ht
  apply le_of_sq_le_sq _ hl
  rw [sq_abs]
  calc
    _ ≤ ∑ j, H a j ^ 2 := single_le_sum (f := fun j => H a j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ b)
    _ ≤ ∑ i, ∑ j, H i j ^ 2 := single_le_sum (f := fun i => ∑ j, H i j ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a)
    _ ≤ _ := ht

theorem loss (d : ℝ) :
    (2-d)*(1+4*(d/16)) - (2-2*(d/16)) ≤ -6*(d/16) := by
  nlinarith [sq_nonneg d]

theorem packet (z : ℂ) (t : ℝ) (ht : 0 ≤ t) (h : ‖z*z‖ ≤ t^2) :
    ‖z‖ ≤ t := by
  rw [norm_mul,← sq] at h
  exact le_of_sq_le_sq h ht
end
end GramReturn
#print axioms GramReturn.symbol
#print axioms GramReturn.mesh
#print axioms GramReturn.large
#print axioms GramReturn.recurrence
#print axioms GramReturn.entry
#print axioms GramReturn.loss
#print axioms GramReturn.packet
#print axioms GramReturn.ratio
#print axioms GramReturn.mode
#print axioms GramReturn.tick
