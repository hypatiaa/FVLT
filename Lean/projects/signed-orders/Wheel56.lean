import Scales56
open Finset D55Dynamics
namespace Wheel56
noncomputable section

def W (m x : ℕ) : ℤ :=
  ∑ k ∈ range (x+1) with k.Coprime m, V (x/k)

theorem base (x : ℕ) (hx : 0 < x) : W 3 x = 1 := by
  unfold W
  have cp (k : ℕ) : k.Coprime 3 ↔ ¬3 ∣ k := by rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
  simp_rw [cp]
  exact Scales56.scales x hx

theorem remove (m x p : ℕ) (hp : p.Prime) (hc : p.Coprime m) :
    W (m*p) x = W m x - W m (x/p) := by
  have e : W m (x/p) =
      ∑ k ∈ (range (x+1)).filter (fun k => k.Coprime m) with p ∣ k, V (x/k) := by
    unfold W
    apply sum_bij (fun k _ => k*p)
    · intro k hk
      obtain ⟨hk, h⟩ := mem_filter.mp hk
      have he := (Nat.le_div_iff_mul_le hp.pos).mp (Nat.le_of_lt_succ (mem_range.mp hk))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
        Nat.coprime_mul_iff_left.mpr ⟨h,hc⟩⟩, dvd_mul_left _ _⟩
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_right hp.pos h
    · intro b hb
      obtain ⟨hb, hd⟩ := mem_filter.mp hb
      obtain ⟨hb,hc'⟩ := mem_filter.mp hb
      rw [mem_range] at hb
      have he := Nat.div_mul_cancel hd
      have hle : b/p ≤ x/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      exact ⟨b/p, mem_filter.mpr ⟨mem_range.mpr (by omega),
        (Nat.coprime_mul_iff_left.mp (show (b/p*p).Coprime m by rwa [he])).1⟩, he⟩
    · intro a _
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm a p]
  rw [e]
  unfold W
  have h := sum_filter_add_sum_filter_not ((range (x+1)).filter (fun k => k.Coprime m))
    (fun k => p ∣ k) (fun k => V (x/k))
  rw [filter_filter, filter_filter] at h
  rw [filter_filter]
  have cp (k : ℕ) : k.Coprime p ↔ ¬p ∣ k := by rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  simp_rw [Nat.coprime_mul_iff_right, cp]
  omega

theorem wheel (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≠ 3) (hne : s.Nonempty)
    (x : ℕ) (hx : ∏ p ∈ s, p ≤ x) : W (3 * ∏ p ∈ s, p) x = 0 := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp at hne
  | @insert p s hps ih =>
    have hp := (hs p (mem_insert_self p s)).1
    have hn := (hs p (mem_insert_self p s)).2
    have hs' : ∀ q ∈ s, Nat.Prime q ∧ q ≠ 3 := fun q h => hs q (mem_insert_of_mem h)
    have hc : p.Coprime (3 * ∏ q ∈ s, q) := by
      rw [Nat.coprime_mul_iff_right]
      refine ⟨(Nat.coprime_primes hp Nat.prime_three).mpr hn, ?_⟩
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp (hs' q hq).1).mpr (by intro h; exact hps (h.symm ▸ hq))
    rw [prod_insert hps, Nat.mul_comm p] at hx ⊢
    rw [← Nat.mul_assoc, remove _ _ _ hp hc]
    have he := (Nat.le_div_iff_mul_le hp.pos).mpr hx
    have hl := he.trans (Nat.div_le_self x p)
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      simp only [prod_empty, Nat.mul_one] at *
      rw [base x hl, base (x/p) he, sub_self]
    · rw [ih hs' h x hl, ih hs' h (x/p) he, sub_self]
#print axioms wheel
end
end Wheel56
