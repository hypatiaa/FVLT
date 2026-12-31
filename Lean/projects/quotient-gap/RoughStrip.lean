import Mathlib
noncomputable section
open Finset
namespace RoughStrip

def form (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (f g : ℕ → ℝ) :=
  ∑ x ∈ s, ∑ y ∈ s, f x * g y * K x y

def gated (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (bad : ℕ → ℕ → Prop) [DecidableRel bad] :=
  ∑ x ∈ s, ∑ y ∈ s, if bad x y then 0 else g x * g y * K x y

theorem switch (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (f g : ℕ → ℝ)
    (sym : ∀ x y, K x y = K y x) :
    form s K g f = form s K f g := by
  unfold form
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [sym y x, mul_comm (g y)]

theorem replaceRow (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (a f g : ℕ → ℝ)
    (E : ℝ) (err : ∀ x ∈ s, |∑ y ∈ s, (f y - g y) * K x y| ≤ E) :
    |form s K a f - form s K a g| ≤ (∑ x ∈ s, |a x|) * E := by
  unfold form
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x hx
  rw [← sum_sub_distrib]
  have eq : (∑ y ∈ s, (a x * f y * K x y - a x * g y * K x y)) =
      a x * ∑ y ∈ s, (f y - g y) * K x y := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  rw [eq, abs_mul]
  exact mul_le_mul_of_nonneg_left (err x hx) (abs_nonneg _)

theorem dropCost (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (bad : ℕ → ℕ → Prop) [DecidableRel bad] (B : ℝ)
    (hk : ∀ x ∈ s, ∀ y ∈ s, |K x y| ≤ 2) (hg : ∀ x ∈ s, |g x| ≤ B) :
    |form s K g g - gated s K g bad| ≤
      ∑ x ∈ s, ((s.filter (bad x)).card:ℝ) * (2*B^2) := by
  unfold form gated
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x hx
  rw [← sum_sub_distrib]
  have eq : (∑ y ∈ s, (g x*g y*K x y - (if bad x y then 0 else g x*g y*K x y))) =
      ∑ y ∈ s.filter (bad x), g x*g y*K x y := by
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    split <;> simp
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : (∑ y ∈ s.filter (bad x), (2*B^2)) = ((s.filter (bad x)).card:ℝ) * (2*B^2) := by simp
  rw [← h]
  apply sum_le_sum
  · intro y hy
    have hs := (mem_filter.mp hy).1
    rw [abs_mul, abs_mul]
    have m := mul_le_mul (hg x hx) (hg y hs) (abs_nonneg _) ((abs_nonneg _).trans (hg x hx))
    nlinarith [mul_le_mul m (hk x hx y hs) (abs_nonneg _) (mul_self_nonneg B)]

theorem combined (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (f g : ℕ → ℝ)
    (bad : ℕ → ℕ → Prop) [DecidableRel bad] (B E : ℝ)
    (sym : ∀ x y, K x y = K y x)
    (hk : ∀ x ∈ s, ∀ y ∈ s, |K x y| ≤ 2) (hg : ∀ x ∈ s, |g x| ≤ B)
    (err : ∀ x ∈ s, |∑ y ∈ s, (f y - g y) * K x y| ≤ E) :
    |form s K f f - gated s K g bad| ≤
      ((∑ x ∈ s, |f x|) + ∑ x ∈ s, |g x|) * E +
        ∑ x ∈ s, ((s.filter (bad x)).card:ℝ) * (2*B^2) := by
  rw [add_mul]
  refine (abs_sub_le _ (form s K g g) _).trans (add_le_add ?_ (dropCost s K g bad B hk hg))
  refine (abs_sub_le _ (form s K f g) _).trans
    (add_le_add (replaceRow s K f f g E err) ?_)
  rw [← switch s K f g sym]
  exact replaceRow s K g f g E err

def clean (U x y : ℕ) : Prop :=
  Nat.gcd x y ≤ U ∧ (∀ t > U, ¬ t^2 ∣ x) ∧ (∀ t > U, ¬ t^2 ∣ y)

theorem distinct (U a b c d : ℕ) (ha : U < a) (hb : U < b)
    (hc : U < c) (hd : U < d) (h : clean U (a*b) (c*d)) :
    a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  obtain ⟨hg,hx,hy⟩ := h
  have aux (t : ℕ) (ht : U < t) (p : t ∣ a*b) (q : t ∣ c*d) : False :=
    (not_lt_of_ge hg) (lt_of_lt_of_le ht (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by omega) (by omega))) (Nat.dvd_gcd p q)))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro rfl; exact hx a ha (by rw [sq])
  · rintro rfl; exact hy c hc (by rw [sq])
  · rintro rfl; exact aux a ha (by simp) (by simp)
  · rintro rfl; exact aux a ha (by simp) (by simp)
  · rintro rfl; exact aux b hb (by simp) (by simp)
  · rintro rfl; exact aux b hb (by simp) (by simp)

#print axioms distinct
#print axioms switch
#print axioms replaceRow
#print axioms dropCost
#print axioms combined
end RoughStrip
