import Cut
open Finset Shift
namespace Last
def support : Finset ℕ := (Ico 65536 131072).filter fun a =>
  a+8 < 131072 ∧ a/16 = (a+8)/16 ∧ Nat.Coprime a (a+8) ∧
  Nat.Coprime a 6 ∧ Nat.Coprime (a+8) 6 ∧ Squarefree a ∧ Squarefree (a+8)

def primes : Finset ℕ := (Ico 5 131071).filter Nat.Prime
def w (a : ℕ) : ℤ := ∏ r ∈ primes, if r ∣ a then (-1:ℤ) else 1

theorem lastPrime : Nat.Prime 131071 := by norm_num
theorem prior : Nat.Prime 131063 := by norm_num

theorem member : 131063 ∈ support := by
  unfold support
  rw [mem_filter]
  exact ⟨by rw [mem_Ico]; omega, by decide, by decide, by decide, by decide,
    by decide, prior.squarefree, lastPrime.squarefree⟩

theorem plus : w 131071 = 1 := by
  apply prod_eq_one
  intro r hr
  obtain ⟨h,hp⟩ := mem_filter.mp hr
  rw [mem_Ico] at h
  have hnd : ¬ r ∣ 131071 := by
    intro hd
    rcases (Nat.dvd_prime lastPrime).mp hd with h1|h2 <;> omega
  exact ite_eq_right hnd

theorem minus : w 131063 = -1 := by
  unfold w
  rw [prod_eq_single 131063]
  · exact ite_eq_left (dvd_refl _)
  · intro r hr hn
    obtain ⟨h,hp⟩ := mem_filter.mp hr
    rw [mem_Ico] at h
    apply ite_eq_right
    intro hd
    rcases (Nat.dvd_prime prior).mp hd with h1|h2 <;> omega
  · intro h
    exact False.elim (h (mem_filter.mpr ⟨mem_Ico.mpr (by omega), prior⟩))

open scoped Classical in
theorem lastRise : corr support 8 (flip 131071 w) = corr support 8 w + 2 := by
  have h : support.filter (crossing 131071 8) = {131063} := by
    ext a
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hs,hc⟩
      obtain ⟨h1,h2,_⟩ := mem_filter.mp hs
      rw [mem_Ico] at h1
      unfold crossing at hc
      omega
    · rintro rfl
      exact ⟨member, by unfold crossing; omega⟩
  rw [cut, h]
  have hu : corr {131063} 8 w = -1 := by
    unfold corr
    rw [sum_singleton]
    change w 131063 * w 131071 = -1
    rw [minus, plus, mul_one]
  rw [hu]
  omega
#print axioms lastRise
theorem small : support.card ≤ 10924 := by
  have h : support.card ≤ (Icc 10922 21845).card := by
    apply card_le_card_of_injOn (fun a : ℕ => a / 6)
    · intro a ha
      have h := mem_Ico.mp (mem_filter.mp ha).1
      apply mem_Icc.mpr
      change 10922 ≤ a / 6 ∧ a / 6 ≤ 21845
      omega
    · have res : ∀ n ∈ support, n % 6 = 5 := by
        intro n hn
        obtain ⟨_,_,_,_,h,h2,_⟩ := mem_filter.mp hn
        have f : ∀ m : ℕ, Nat.Coprime m 6 → m % 6 = 1 ∨ m % 6 = 5 := by
          intro m hm
          have hm6 : Nat.gcd (m%6) 6 = 1 := by rw [Nat.gcd_rec 6 m |>.symm, Nat.gcd_comm]; exact hm
          have p : m%6 < 6 := Nat.mod_lt _ (by decide)
          interval_cases m%6 <;> first | decide | contradiction
        have := f n h
        have := f (n+8) h2
        omega
      intro a ha b hb e
      change a / 6 = b / 6 at e
      have := res a ha
      have := res b hb
      omega
  rw [Nat.card_Icc] at h
  omega

theorem below (v : ℕ → ℤ) (hv : ∀ n, |v n| ≤ 1) :
    4 * corr support 8 v ≤ 65536 := by
  have h : corr support 8 v ≤ ∑ _a ∈ support, (1:ℤ) := by
    apply sum_le_sum
    intro a _
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    simpa using mul_le_mul (hv a) (hv (a+8)) (abs_nonneg _) (by decide)
  simp at h
  have := small
  omega
#print axioms below
theorem unitW (a : ℕ) : |w a| = 1 := by
  unfold w
  rw [Finset.abs_prod]
  apply prod_eq_one
  intro r _
  split <;> decide

theorem safeRise :
    corr support 8 (flip 131071 w) = corr support 8 w + 2 ∧
    4 * corr support 8 (flip 131071 w) ≤ 65536 := by
  refine ⟨lastRise, below _ ?_⟩
  intro n
  unfold Shift.flip
  split <;> simp [unitW]
#print axioms safeRise
end Last
