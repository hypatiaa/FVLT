import Rough57
import Robin58
import Mathlib.NumberTheory.Chebyshev
open Finset Real Rough57 Wheel57 Robin58
namespace Floor59
noncomputable section
def rhs (B W x : ℕ) : ℝ :=
  (sigma B / B) * ∑ d ∈ B.divisors, ((M W (x/d) : ℝ) / √((x:ℝ)/d))^2

theorem unit_term (B W x : ℕ) (hb : 0 < B) (hx : 0 < x) :
    (M W x : ℝ)^2 ≤ rhs B W x * x := by
  have xp : 0 < (x:ℝ) := by exact_mod_cast hx
  have bp : 0 < (B:ℝ) := by exact_mod_cast hb
  have s : 1 ≤ sigma B / B := by
    rw [le_div_iff₀ bp, one_mul]
    exact single_le_sum (f:=fun d : ℕ => (d:ℝ)) (fun d _ => Nat.cast_nonneg d)
      (Nat.mem_divisors.mpr ⟨dvd_refl _, hb.ne'⟩)
  have e : ((M W x : ℝ) / √(x:ℝ))^2 ≤ rhs B W x := by
    let f := fun d : ℕ => ((M W (x/d) : ℝ) / √((x:ℝ)/d))^2
    have h : f 1 ≤ ∑ d ∈ B.divisors, f d :=
      single_le_sum (f:=f) (fun d _ => sq_nonneg _) (Nat.mem_divisors.mpr ⟨one_dvd _,hb.ne'⟩)
    have hf : 0 ≤ ∑ d ∈ B.divisors, f d := sum_nonneg (fun _ _ => sq_nonneg _)
    have a := h.trans (le_mul_of_one_le_left hf s)
    simpa [f,rhs] using a
  rwa [div_pow,Real.sq_sqrt xp.le,div_le_iff₀ xp] at e

theorem small_count (x y : ℕ) : x.primeCounting ≤ y + (survivors x y).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have h : x.primesLE ⊆ Ioc 0 y ∪ survivors x y := by
    intro n hn
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hn
    by_cases he : n ≤ y
    · exact mem_union_left _ (mem_Ioc.mpr ⟨hp.pos, he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hle⟩,hp,by omega⟩)
  simpa only [Nat.card_Ioc,Nat.sub_zero] using (card_le_card h).trans (card_union_le _ _)

def gap (x y : ℕ) : ℝ := x * log 2 - log ((x:ℝ)+1) - ((y:ℝ)+1)*log x

theorem cost_floor (B x y : ℕ) (hb : 0 < B) (hx : 0 < x) (hy : Nat.sqrt x ≤ y) :
    (max 0 (gap x y))^2 ≤ rhs B (Rough57.primorial y) x * x * (log x)^2 := by
  have h := (Chebyshev.psi_ge x).trans (Chebyshev.psi_le_primeCounting_mul_log x)
  have lx : 0 ≤ log x := log_nonneg (by exact_mod_cast hx)
  have hc : (x.primeCounting:ℝ) ≤ (y:ℝ) + ((survivors x y).card:ℝ) := by
    exact_mod_cast small_count x y
  have hr : (M (Rough57.primorial y) x:ℝ) = 1 - ((survivors x y).card:ℝ) := by
    exact_mod_cast rough x y hx hy
  have ha : max 0 (gap x y) ≤ |(M (Rough57.primorial y) x:ℝ)| * log x := by
    apply max_le (mul_nonneg (abs_nonneg _) lx)
    unfold gap
    have ht := h.trans (mul_le_mul_of_nonneg_right hc lx)
    have hs := mul_le_mul_of_nonneg_right (neg_le_abs (M (Rough57.primorial y) x:ℝ)) lx
    rw [hr] at hs ⊢
    linarith
  have he := pow_le_pow_left₀ (le_max_left 0 _) ha 2
  rw [mul_pow,sq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_right (unit_term B _ x hb hx) (sq_nonneg _))
#print axioms cost_floor
end
end Floor59
