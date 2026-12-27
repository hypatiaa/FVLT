import Rect43
open Finset Actual Trim39 Mask40 ArithmeticFunction
open scoped Classical
noncomputable section
namespace Rect43

def pairWeight (t u : ℕ) : ℤ := moebius u * moebius (u+t)
def rectangles (s : Finset ℕ) (g L t : ℕ) : ℤ :=
  ∑ r ∈ rows s g L, off (fiber s g L r) (pairWeight t)

theorem bound (s : Finset ℕ) (g L t : ℕ) (hl : 0 < L) :
    (A s t + D s t)^2 ≤ (L:ℤ) * (s.card + rectangles s g L t) := by
  rw [Actual.identity]
  have hr : (rows s g L).card ≤ L := by
    refine (card_le_card (t := range L) ?_).trans (by simp)
    · intro x hx
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hl)
  have hdiag : (∑ u ∈ s, pairWeight t u ^ 2) ≤ (s.card:ℤ) := by
    have h : ∀ u ∈ s, pairWeight t u ^ 2 ≤ 1 := by
      intro u _
      simp only [pairWeight, mul_pow, moebius_sq]
      split_ifs <;> norm_num
    simpa using sum_le_card_nsmul s (fun u => pairWeight t u ^ 2) 1 h
  have hn : 0 ≤ (∑ u ∈ s, pairWeight t u ^ 2) + rectangles s g L t := by
    unfold rectangles
    rw [← partition s g L (fun u => pairWeight t u ^ 2), ← sum_add_distrib]
    apply sum_nonneg
    intro r _
    rw [← expand]
    exact sq_nonneg _
  apply (occupied s g L (pairWeight t)).trans
  exact mul_le_mul (by exact_mod_cast hr) (add_le_add hdiag le_rfl) hn (by positivity)

theorem layer (T : Finset ℕ) (s : ℕ → Finset ℕ) (g L G : ℕ)
    (hl : 0 < L) (hg : 0 < G*g) (hsize : G*g ≤ L)
    (ht : T.card ≤ L) (hs : ∀ t ∈ T, (s t).card ≤ L^4)
    (h : (∑ t ∈ T, rectangles (s t) g L t) ≤ ((G:ℤ)-1)*L^5) :
    (∑ t ∈ T, (A (s t) t + D (s t) t)^2) ≤ (G:ℤ) * (↑(L^4/(G*g) : ℕ) : ℤ)^2 := by
  have hb : L^3 ≤ L^4/(G*g) := (Nat.le_div_iff_mul_le hg).mpr (by
    rw [show L^4 = L^3*L by ring]; exact Nat.mul_le_mul_left _ hsize)
  have hd : (∑ t ∈ T, ((s t).card : ℤ)) ≤ (L:ℤ)^5 := by
    have h1 : (∑ t ∈ T, (s t).card) ≤ L^5 := by
      calc
        _ ≤ ∑ _t ∈ T, L^4 := sum_le_sum hs
        _ = T.card * L^4 := by simp
        _ ≤ L * L^4 := Nat.mul_le_mul_right _ ht
        _ = _ := by ring
    exact_mod_cast h1
  apply (sum_le_sum (fun t _ => bound (s t) g L t hl)).trans
  rw [← mul_sum, sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add hd h) (Int.natCast_nonneg L)).trans
  rw [show (L:ℤ) * (L^5 + ((G:ℤ)-1)*L^5) = G*((L:ℤ)^3)^2 by ring]
  gcongr
  exact_mod_cast hb
end Rect43
