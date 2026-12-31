import Moving
open ArithmeticFunction TypeTwo PartnerBand
noncomputable section
namespace LaneScale

theorem single (a : ℕ) (p : Nat.Prime (a+1)) (t : ℝ) :
    ‖lane ((a+1)%6) t a (a+1)‖ = 1/((a:ℝ)+1) := by
  have e : Finset.Ioc a (a+1) = {a+1} := by
    ext d
    simp only [Finset.mem_Ioc, Finset.mem_singleton]
    omega
  rw [lane,e,Finset.sum_singleton,moebius_apply_prime p]
  rw [norm_div,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_natCast]
  simp [mark]

theorem floorCost (U N a : ℕ) (t V : ℝ) (s : Source U N t V)
    (p : Nat.Prime (a+1)) (r : (a+1)%6 = 1 ∨ (a+1)%6 = 5)
    (u : U ≤ a) (n : a+1 ≤ N) : 1/((a:ℝ)+1) ≤ V := by
  have h := p.two_le
  rw [← single a p t]
  exact s a (a+1) u n (by omega) (by omega) _ r

theorem necessary (U N a : ℕ) (t V R F : ℝ) (s : Source U N t V)
    (p : Nat.Prime (a+1)) (r : (a+1)%6 = 1 ∨ (a+1)%6 = 5)
    (u : U ≤ a) (n : a+1 ≤ N) (save : R^10*(2*F^2*V) ≤ 1) :
    2*F^2*R^10 ≤ (a:ℝ)+1 := by
  have h := mul_le_mul_of_nonneg_left (floorCost U N a t V s p r u n)
    (show 0 ≤ 2*F^2*R^10 by positivity)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
  apply le_trans h
  convert mul_le_mul_of_nonneg_right save (show 0 ≤ (a:ℝ)+1 by positivity) using 1 <;> ring

theorem thirty (N : ℕ) (t V R F : ℝ) (s : Source 30 N t V)
    (n : 31 ≤ N) (h : 2 ≤ R) (f : 1 ≤ F) : ¬ R^10*(2*F^2*V) ≤ 1 := by
  intro save
  have l := necessary 30 N 30 t V R F s (by decide) (by decide) le_rfl n save
  have b : (2:ℝ)*1^2*2^10 ≤ 2*F^2*R^10 := by gcongr
  norm_num at l b
  linarith

def LocalBound (U N A k : ℕ) (C : ℝ) : Prop :=
  ∀ a b : ℕ, U ≤ a → b ≤ N → a < b → b ≤ 2*a →
    ∀ r : ℕ, r = 1 ∨ r = 5 → ∀ t : ℝ, |t| ≤ (a:ℝ)^A →
      ‖lane r t a b‖ * (Real.log a)^(10*k+3) ≤ C

theorem uniform (U N A k : ℕ) (C t : ℝ) (u : 1 < U)
    (freq : |t| ≤ (U:ℝ)^A) (loc : LocalBound U N A k C) :
    Source U N t (C / (Real.log U)^(10*k+3)) := by
  intro a b ua bn ab cap r hr
  have up : (1:ℝ) < U := by exact_mod_cast u
  have m : (U:ℝ) ≤ a := by exact_mod_cast ua
  have z := Real.log_pos up
  have j := Real.log_le_log (by linarith : (0:ℝ) < U) m
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (loc a b ua bn ab cap r hr t (freq.trans (by gcongr)))
  gcongr

theorem saving (U k : ℕ) (C R F D : ℝ) (u : 1 < U) (c : 0 ≤ C)
    (r : 0 ≤ R) (f : 0 ≤ F)
    (hr : R ≤ D * (Real.log U)^k) (hf : F ≤ D * Real.log U)
    (large : 2*C*D^12 ≤ Real.log U) :
    R^10*(2*F^2*(C/(Real.log U)^(10*k+3))) ≤ 1 := by
  have z := Real.log_pos (show (1:ℝ) < U by exact_mod_cast u)
  calc
    _ ≤ (D * (Real.log U)^k)^10*(2*(D * Real.log U)^2*(C/(Real.log U)^(10*k+3))) := by gcongr
    _ = 2*C*D^12 / Real.log U := by rw [pow_add, Nat.mul_comm 10 k, pow_mul]; have zz := pow_pos z k; field_simp
    _ ≤ 1 := (div_le_one z).mpr large

open Moving MeasureTheory Set Real
theorem product (sw odd : Bool) (U a b l r c d v w : ℕ) (n L R M X H : ℝ)
    (hl : 2 ≤ L) (hr : L^3 ≤ R)
    (hx : H ≤ X) (m : 1 ≤ M) (x : M ≤ X)
    (left : ∀ k ∈ Finset.Ioc a b, M ≤ k ∧ (k:ℝ) ≤ 2*M)
    (right : ∀ k ∈ Finset.Ioc c d, X/M ≤ 3*k ∧ (k:ℝ) ≤ 3*(X/M))
    (xx : X ≤ 2*n) (h : R^9 ≤ H) (base : Real.sqrt n ≤ 64*H*L^24)
    (scaleM : M ≤ Real.sqrt X)
    (N J A k : ℕ) (F C D : ℝ) (hc : 0 ≤ C) (fl : 1 ≤ F)
    (hj : (J:ℝ) ≤ F) (hf : 1+Real.log (N/(U+1) : ℕ) ≤ F)
    (cap : N ≤ 2^J*U) (hb : b ≤ N) (hu : 1 < U)
    (rr : R ≤ D * (Real.log U)^k) (ff : F ≤ D * Real.log U)
    (large : 2*C*D^12 ≤ Real.log U) (freq : X*R^30/H ≤ (U:ℝ)^A)
    (loc : LocalBound U N A k C) :
    R^9*((∫ x in Icc X (2*X), window (sites a b c d)
      (weights sw odd U a b l r c d v w) H x ^2)/X) ≤ 4380*LogMean.constant X/π := by
  have rp : 0 < R := lt_of_lt_of_le (by positivity) hr
  have z := Real.log_pos (show (1:ℝ) < U by exact_mod_cast hu)
  exact Moving.product sw odd U a b l r c d v w n L R M X H hl hr hx m x left right
    xx h base scaleM N J F (C/(Real.log U)^(10*k+3)) (by positivity) fl hj hf cap
    (fun t ht => uniform U N A k C t hu (ht.trans freq) loc) hb
    (saving U k C R F D hu hc rp.le (by linarith) rr ff large)

end LaneScale
#print axioms LaneScale.product
#print axioms LaneScale.single
#print axioms LaneScale.floorCost
#print axioms LaneScale.necessary
#print axioms LaneScale.thirty
#print axioms LaneScale.uniform
#print axioms LaneScale.saving
