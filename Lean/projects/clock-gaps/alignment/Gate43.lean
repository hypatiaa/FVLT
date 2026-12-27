import Layer43
open Finset Actual Trim39
open scoped Classical
noncomputable section
namespace Rect43

def starts (L g t : ℕ) :=
  (Ico (L^4) (2*L^4)).filter fun a =>
    g ∣ a ∧ a+g*t < 2*L^4 ∧ a/L = (a+g*t)/L ∧ eligible (6*g) (a/g) (a/g+t)
def band (L g t : ℕ) := (starts L g t).image (· / g)
def gaps (L g : ℕ) := (range L).filter fun t => 0 < t ∧ g*t < L ∧ t%2=0
def F (L g t : ℕ) := A (band L g t) t + D (band L g t) t

theorem easy (L g G : ℕ) (h : L ≤ 2*g*(G+1)) : (gaps L g).card ≤ G := by
  have sub : gaps L g ⊆ (Icc 1 G).image (fun k => 2*k) := by
    intro t ht
    obtain ⟨_,hp,htg,he⟩ := mem_filter.mp ht
    have ht' : t < 2*(G+1) := by
      by_contra! h'
      have := Nat.mul_le_mul_left g h'
      rw [show g*(2*(G+1)) = 2*g*(G+1) by ring] at this
      omega
    exact mem_image.mpr ⟨t/2,mem_Icc.mpr (by omega),by omega⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem strict (T : Finset ℕ) (f : ℕ → ℤ) (B G : ℕ) (hG : 0 < G)
    (h : (∑ t ∈ T, f t ^ 2) ≤ (G:ℤ)*B^2) :
    (T.filter fun t => (B:ℤ) < |f t|).card < G := by
  let U := T.filter fun t => (B:ℤ) < |f t|
  by_contra! h'
  have hc : (G:ℤ) ≤ (U.card:ℤ) := by exact_mod_cast h'
  have he : (∑ _t ∈ U, (B:ℤ)^2) < ∑ t ∈ U, f t ^ 2 := by
    apply sum_lt_sum_of_nonempty (card_pos.mp (lt_of_lt_of_le hG h'))
    intro t ht
    have hu : (B:ℤ) < |f t| := (mem_filter.mp ht).2
    rw [← sq_abs (f t)]
    exact pow_lt_pow_left₀ hu (by positivity) (by decide)
  rw [sum_const, nsmul_eq_mul] at he
  exact (not_lt_of_ge h) ((lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) he).trans_le
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)))

theorem actual (L g G : ℕ) (hg : 0 < G*g) (hsize : G*g ≤ L)
    (h : (∑ t ∈ gaps L g, rectangles (band L g t) g L t) ≤ ((G:ℤ)-1)*L^5) :
    ((gaps L g).filter fun t => (↑(L^4/(G*g) : ℕ) : ℤ) < |F L g t|).card < G := by
  have ht : (gaps L g).card ≤ L := (card_filter_le _ _).trans (by simp)
  have hs : ∀ t ∈ gaps L g, (band L g t).card ≤ L^4 := by
    intro t _
    apply card_image_le.trans
    unfold starts
    apply (card_filter_le _ _).trans
    rw [Nat.card_Ico]; omega
  exact strict _ (F L g) _ G (Nat.pos_of_mul_pos_right hg)
    (layer _ _ g L G (hg.trans_le hsize) hg hsize ht hs h)
#print axioms actual
#print axioms easy
#print axioms spaced
end Rect43
