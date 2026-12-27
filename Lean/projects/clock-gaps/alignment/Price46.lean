import Prime46
open Finset
namespace Price46
variable {α : Type} [DecidableEq α]
theorem deficit (A X Y used : Finset α) (f : α → α) (sub : X ⊆ A)
    (inj : Set.InjOn f ↑used) (hit : ∀ x ∈ X ∩ used, f x ∈ Y) :
    X.card ≤ Y.card + (A \ used).card := by
  have h : (X ∩ used).card ≤ Y.card :=
    card_le_card_of_injOn f hit (fun _ hx _ hy => inj (mem_inter.mp hx).2 (mem_inter.mp hy).2)
  have k : (X \ used).card ≤ (A \ used).card := card_le_card (sdiff_subset_sdiff sub (Subset.refl _))
  have j := card_sdiff_add_card_inter X used
  omega

-- P is all positives, Z the target. N is the negative population within Z.
theorem price (P Z N X Y U V a b : Finset α) (f : α → α)
    (pos : X ⊆ P \ Z) (neg : U ⊆ N)
    (ia : Set.InjOn f ↑a) (ib : Set.InjOn f ↑b)
    (h : ∀ x ∈ X ∩ a, f x ∈ Y) (k : ∀ x ∈ U ∩ b, f x ∈ V)
    (balanced : ((P ∩ Z) \ a).card = (N \ b).card) :
    X.card + U.card ≤ Y.card + V.card + (P \ a).card := by
  have h1 := deficit _ _ _ _ f pos ia h
  have h2 := deficit _ _ _ _ f neg ib k
  have e : (P \ Z) \ a = (P \ a) \ Z := by ext; simp; tauto
  have j : (P ∩ Z) \ a = (P \ a) ∩ Z := by ext; simp; tauto
  rw [e] at h1
  rw [j] at balanced
  have q := card_sdiff_add_card_inter (P \ a) Z
  omega

theorem smooth2 (loss : ℕ) (h : 498+211 ≤ 189+83+(398+loss)) : 39 ≤ loss := by omega
theorem smooth10 (loss : ℕ) (h : 2059+770 ≤ 1172+259+(1317+loss)) : 81 ≤ loss := by omega
#print axioms price
end Price46
