import WindowGate

namespace RatioCycle

theorem split (p l t u : ℤ) (hl : l ≤ t) (hu : t ≤ u) :
    (if l < p ∧ p ≤ u then (1:ℤ) else 0) =
    (if l < p ∧ p ≤ t then 1 else 0) + (if t < p ∧ p ≤ u then 1 else 0) := by
  split_ifs <;> omega

theorem middle (a b c : ℤ) : (b-a)+(c-b) = c-a := by ring

theorem triangle (a b c : ℤ) (ha : a ≤ b+c) (hb : b ≤ a+c) (hc : c ≤ a+b) :
    ∃ x y z : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y = 2*a ∧ y+z = 2*b ∧ z+x = 2*c := by
  exact ⟨a+c-b,a+b-c,b+c-a,by omega⟩

theorem oddCycle (a b c d e l u : ℤ)
    (ha : l ≤ a ∧ a ≤ u) (hb : l ≤ b ∧ b ≤ u) (hc : l ≤ c ∧ c ≤ u)
    (hd : l ≤ d ∧ d ≤ u) (he : l ≤ e ∧ e ≤ u) (h : 2*u ≤ 3*l) :
    ∃ p q r s t : ℤ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧
      t+p = 2*a ∧ p+q = 2*b ∧ q+r = 2*c ∧ r+s = 2*d ∧ s+t = 2*e := by
  exact ⟨a+b-c+d-e,b+c-d+e-a,c+d-e+a-b,d+e-a+b-c,e+a-b+c-d,by omega⟩

theorem roundDown (a p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q = 2*a) :
    0 ≤ p/2 ∧ 0 ≤ q/2 ∧ a-1 ≤ p/2+q/2 ∧ p/2+q/2 ≤ a := by omega

theorem leftover (p m z : ℤ) (hz : min p m - 1 ≤ z) (hu : z ≤ min p m) :
    0 ≤ p-z ∧ 0 ≤ m-z ∧ p+m-2*z ≤ |p-m|+2 := by
  simp only [abs_eq_max_neg]
  omega

theorem capacity (H p m z : ℤ) (hu : z ≤ min p m) (ht : p+m ≤ 2*H) : z ≤ H := by omega

theorem transfer {α : Type} (V : Finset α) (f g : α → ℤ) (H : ℤ)
    (l u : α → α → Prop) [DecidableRel l] [DecidableRel u]
    (K : α → α → ℤ) (hs : ∀ a b, K a b = K b a)
    (hk : ∀ a b, K a b = 1 + (if u a b then 1 else 0) - (if l a b then 1 else 0))
    (hz : ∑ b ∈ V, (f b - g b) = 0) (ha : ∀ a ∈ V, |f a + g a| ≤ 2)
    (hl : ∀ a ∈ V, |∑ b ∈ V, if l a b then f b - g b else 0| ≤ H)
    (hu : ∀ a ∈ V, |∑ b ∈ V, if u a b then f b - g b else 0| ≤ H) :
    |(∑ a ∈ V, ∑ b ∈ V, K a b * f a * f b)| ≤
    |(∑ a ∈ V, ∑ b ∈ V, K a b * g a * g b)| + 4*H*(V.card : ℤ) := by
  have h := EdgeFilter.linear V f g H l u K hs hk hz ha hl hu
  rw [abs_le] at h
  simp only [abs_eq_max_neg]
  omega

theorem isolated (V : Finset ℤ) (g : ℤ → ℤ) (a H : ℤ)
    (hgap : ∀ b ∈ V, |a-b| ≤ 2*H → b = a)
    (hp : g a = 0 → ∃ b ∈ V, b ≠ a ∧ |a-b| ≤ 2*H) : g a ≠ 0 := by
  intro hz
  obtain ⟨b, hb, hne, hd⟩ := hp hz
  exact hne (hgap b hb hd)

theorem surviving (V J : Finset ℤ) (g : ℤ → ℤ) (H : ℤ)
    (hj : J ⊆ V) (hgap : ∀ a ∈ J, ∀ b ∈ V, |a-b| ≤ 2*H → b = a)
    (hp : ∀ a ∈ J, g a = 0 → ∃ b ∈ V, b ≠ a ∧ |a-b| ≤ 2*H) :
    (J.card : ℤ) ≤ ∑ a ∈ V, |g a| := by
  calc
    _ = ∑ _a ∈ J, (1:ℤ) := by simp
    _ ≤ ∑ a ∈ J, |g a| := by
      refine Finset.sum_le_sum fun a ha => ?_
      have h := isolated V g a H (hgap a ha) (hp a ha)
      rw [abs_eq_max_neg]
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hj (fun i _ _ => abs_nonneg _)

end RatioCycle
#print axioms RatioCycle.isolated
#print axioms RatioCycle.surviving
#print axioms RatioCycle.split
#print axioms RatioCycle.middle
#print axioms RatioCycle.triangle
#print axioms RatioCycle.oddCycle
#print axioms RatioCycle.roundDown
#print axioms RatioCycle.leftover
#print axioms RatioCycle.capacity
#print axioms RatioCycle.transfer
