import Mathlib
open Finset
namespace Shift
def flip (p : ℕ) (w : ℕ → ℤ) (a : ℕ) := if p ∣ a then -w a else w a
def corr (s : Finset ℕ) (t : ℕ) (w : ℕ → ℤ) := ∑ a ∈ s, w a * w (a+t)

theorem exposure (s : Finset ℕ) (k p A B : ℕ)
    (bounds : ∀ a ∈ s, A < a+k ∧ a+k ≤ B) :
    (s.filter fun a => p ∣ a+k).card ≤ B/p - A/p := by
  rw [← Nat.card_Ioc]
  apply card_le_card_of_injOn (fun a => (a+k)/p)
  · intro a ha
    obtain ⟨hs,hd⟩ := mem_filter.mp ha
    obtain ⟨lo,hi⟩ := bounds a hs
    have pos : 0 < p := Nat.pos_of_dvd_of_pos hd (by omega)
    apply mem_Ioc.mpr
    refine ⟨?_, Nat.div_le_div_right hi⟩
    by_contra! bad
    have h := Nat.mul_le_mul_right p bad
    rw [Nat.div_mul_cancel hd] at h
    have := Nat.div_mul_le_self A p
    omega
  · intro a ha b hb eq
    change (a+k)/p = (b+k)/p at eq
    have h := congrArg (fun x => x*p) eq
    rw [Nat.div_mul_cancel (mem_filter.mp ha).2, Nat.div_mul_cancel (mem_filter.mp hb).2] at h
    omega

theorem drift (s : Finset ℕ) (t p A B : ℕ) (w : ℕ → ℤ)
    (unit : ∀ a, |w a| ≤ 1)
    (bounds : ∀ a ∈ s, A < a ∧ a+t ≤ B) :
    |corr s t (flip p w) - corr s t w| ≤ 4 * ((B/p - A/p : ℕ) : ℤ) := by
  have l := exposure s 0 p A B (by intro a ha; have := bounds a ha; omega)
  have r := exposure s t p A B (by intro a ha; have := bounds a ha; omega)
  simp only [Nat.add_zero] at l
  unfold corr
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  let fee := fun a : ℕ => if p ∣ a then (2:ℤ) else 0
  apply le_trans (b := ∑ a ∈ s, (fee a + fee (a+t)))
  · apply sum_le_sum
    intro a _
    have h : |w a * w (a+t)| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (unit a) (unit (a+t)) (abs_nonneg _) (by decide)
    rw [abs_le] at h ⊢
    unfold flip fee
    split_ifs <;> try simp only [neg_mul, mul_neg, neg_neg]
    all_goals omega
  · unfold fee
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const]
    simp only [nsmul_eq_mul]
    omega
#print axioms drift
def cost (t A B : ℕ) (ps : List ℕ) : ℤ :=
  (ps.map (fun p => if p ∣ t then (0:ℤ) else 4 * ((B/p - A/p : ℕ) : ℤ))).sum

theorem successive (s : Finset ℕ) (t A B : ℕ) (ps : List ℕ) (w : ℕ → ℤ)
    (unit : ∀ a, |w a| ≤ 1)
    (bounds : ∀ a ∈ s, A < a ∧ a+t ≤ B) :
    corr s t (ps.foldl (fun f p => flip p f) w) ≤ corr s t w + cost t A B ps := by
  induction ps generalizing w with
  | nil => simp [cost]
  | cons p ps ih =>
    have u : ∀ a, |flip p w a| ≤ 1 := by
      intro a
      unfold flip
      split <;> simpa using unit a
    have st := ih (flip p w) u
    simp only [List.foldl_cons, cost, List.map_cons, List.sum_cons] at st ⊢
    split
    · rename_i hd
      have eq : corr s t (flip p w) = corr s t w := by
        apply sum_congr rfl
        intro a _
        have iff : p ∣ a+t ↔ p ∣ a := by
          simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
        simp only [flip, iff]
        split <;> simp
      omega
    · have := (abs_le.mp (drift s t p A B w unit bounds)).2
      omega

theorem exceptionCover (T : Finset ℕ) (s : ℕ → Finset ℕ) (A B : ℕ)
    (ps : List ℕ) (w : ℕ → ℤ) (unit : ∀ a, |w a| ≤ 1)
    (bounds : ∀ t ∈ T, ∀ a ∈ s t, A < a ∧ a+t ≤ B)
    (Y G g : ℕ) :
    (T.filter fun t => (Y:ℤ) < (G:ℤ)*g*corr (s t) t (ps.foldl (fun f p => flip p f) w)).card ≤
    (T.filter fun t => (Y:ℤ) < (G:ℤ)*g*(corr (s t) t w + cost t A B ps)).card := by
  apply card_le_card
  intro t ht
  obtain ⟨h, e⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨h, lt_of_lt_of_le e (mul_le_mul_of_nonneg_left
    (successive (s t) t A B ps w unit (bounds t h)) (by positivity))⟩
#print axioms exceptionCover
end Shift
