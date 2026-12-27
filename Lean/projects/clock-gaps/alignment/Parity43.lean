import Gate43
open Finset Actual Trim39
open scoped Classical
namespace Rect43

theorem parity {L g t : ℕ} (h : (band L g t).Nonempty) : t%2=0 := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
  have he := (mem_filter.mp ha).2.2.2.2
  have hd : 2 ∣ 6*g := by exact dvd_mul_of_dvd_left (by decide) g
  have h1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (he.2.2.1.of_dvd_right hd))
  have h2 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (he.2.2.2.1.of_dvd_right hd))
  omega

theorem by_count (L g G B : ℕ) (h : L ≤ 2*g*(G+1)) :
    ((range L).filter fun t => 0 < t ∧ g*t < L ∧ (B:ℤ) < |F L g t|).card ≤ G := by
  apply le_trans _ (easy L g G h)
  apply card_le_card
  intro t ht
  obtain ⟨ht,hp,hg,hb⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨ht,hp,hg,parity (L := L) (g := g) ?_⟩
  by_contra! hempty
  simp [F, Actual.identity, hempty] at hb
  omega

theorem positive_only (L g G : ℕ) (hg : 0 < G*g) (hsize : G*g ≤ L)
    (h : (∑ t ∈ gaps L g, max (rectangles (band L g t) g L t) 0) ≤ ((G:ℤ)-1)*L^5) :
    ((gaps L g).filter fun t => (↑(L^4/(G*g) : ℕ) : ℤ) < |F L g t|).card < G :=
  actual L g G hg hsize ((sum_le_sum (fun _ _ => le_max_left _ _)).trans h)
#print axioms by_count
#print axioms positive_only
end Rect43
