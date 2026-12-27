import Cross46
open Finset
open scoped Classical
namespace Prefix47
variable {α β : Type} [DecidableEq β]
def bucket (s : Finset α) (f : α → ℤ) (k : α → β) (b : β) : ℤ :=
  ∑ x ∈ s with k x = b, f x
def kept (s : Finset α) (f : α → ℤ) (k : α → β) : ℤ :=
  ∑ x ∈ s, ∑ y ∈ s with k y = k x, f x * f y
theorem regroup (s : Finset α) (f : α → ℤ) (k : α → β) :
    kept s f k = ∑ b ∈ s.image k, (bucket s f k b)^2 := by
  unfold kept
  rw [← sum_fiberwise_of_maps_to (s := s) (g := k) (t := s.image k)
    (fun x hx => mem_image_of_mem k hx)]
  apply sum_congr rfl
  intro b _
  rw [sq,bucket,sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2, mul_sum]

theorem empty_bound (s : Finset α) (f : α → ℤ) (k : α → β) (b : β) :
    (bucket s f k b)^2 ≤ kept s f k := by
  rw [regroup]
  by_cases h : b ∈ s.image k
  · exact single_le_sum (f := fun j => (bucket s f k j)^2) (fun _ _ => sq_nonneg _) h
  · have e : s.filter (fun x => k x = b) = ∅ := by
      ext x
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun hx => h (mem_image.mpr ⟨x,hx⟩)
    simp only [bucket,e,sum_empty,zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => sq_nonneg _

theorem split (s : Finset α) (f : α → ℤ) (k : α → β) :
    (∑ x ∈ s, f x)^2 = kept s f k +
      ∑ x ∈ s, ∑ y ∈ s with k y ≠ k x, f x * f y := by
  rw [sq,sum_mul,kept,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [mul_sum, ← sum_filter_add_sum_filter_not s (fun y => k y = k x) (fun y => f x * f y)]
#print axioms empty_bound
#print axioms split
end Prefix47
