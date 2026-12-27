import Bulk44
open Finset Rect43
namespace Shift44

theorem windowCS (J : Finset ℕ) (x : ℕ → ℤ) :
    (∑ j ∈ J, x j)^2 ≤ (J.card:ℤ) * ∑ j ∈ J, (x j)^2 := by
  simpa using (sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℤ)) x)

theorem windows (R : Finset ℕ) (J : ℕ → Finset ℕ) (x : ℕ → ℕ → ℤ) :
    (∑ r ∈ R, ∑ j ∈ J r, x r j)^2 ≤ (R.card:ℤ) *
      ∑ r ∈ R, ((J r).card:ℤ) * ∑ j ∈ J r, (x r j)^2 := by
  apply (windowCS R (fun r => ∑ j ∈ J r, x r j)).trans
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => windowCS (J r) (x r)) (by positivity)

theorem windowGate (T : Finset ℕ) (R : ℕ → Finset ℕ) (J : ℕ → ℕ → Finset ℕ)
    (x : ℕ → ℕ → ℕ → ℤ) (B G : ℕ) (hg : 0 < G)
    (hb : (∑ t ∈ T, ((R t).card:ℤ) *
      ∑ r ∈ R t, ((J t r).card:ℤ) * ∑ j ∈ J t r, (x t r j)^2) ≤ (G:ℤ)*B^2) :
    (T.filter fun t => (B:ℤ) < |∑ r ∈ R t, ∑ j ∈ J t r, x t r j|).card < G :=
  strict T _ B G hg ((sum_le_sum fun t _ => windows (R t) (J t) (x t)).trans hb)

#print axioms windowGate
end Shift44
