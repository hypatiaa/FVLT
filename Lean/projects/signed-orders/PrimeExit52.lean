import CommonFibre50
open Finset CommonFibre50
namespace PrimeExit52

theorem coprime_exit {X p n : ℕ} (hp : p.Prime) (h : X / 2 < p)
    (hn : n ∈ band X) (hne : n ≠ p) : p.Coprime n := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨k, hk⟩
  have : 2 ≤ k := by
    by_contra! hf
    rcases (show k = 0 ∨ k = 1 by omega) with hk0 | hk1
    · rw [hk0, Nat.mul_zero] at hk
      omega
    · rw [hk1, Nat.mul_one] at hk
      contradiction
  have hmul := Nat.mul_le_mul_left p this
  omega

/-- Any schedule, including several disjoint passes, must leave every
upper-band prime unmatched or spend a coprime exit on it. -/
theorem required_exits (X : ℕ) (left : Finset ℕ) (mate : ℕ → ℕ)
    (valid : ∀ p ∈ band X, p ∉ left → mate p ∈ band X ∧ mate p ≠ p) :
    ((band X).filter Nat.Prime).card ≤ left.card +
      ((band X).filter (fun p => p.Prime ∧ p ∉ left ∧ p.Coprime (mate p))).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p h
  obtain ⟨hb,hp⟩ := mem_filter.mp h
  by_cases hl : p ∈ left
  · exact mem_union_left _ hl
  obtain ⟨hm,he⟩ := valid p hb hl
  exact mem_union_right _ (mem_filter.mpr ⟨hb,hp,hl,
    coprime_exit hp (mem_Ioc.mp (mem_filter.mp hb).1).1 hm he⟩)

def adjacent (X m n : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ≤ X / 2 ∧ (n = q * m ∨ m = q * n)

theorem prime_isolated {X p n : ℕ} (hp : p.Prime) (h : X / 2 < p)
    (hn : n ≤ X) : ¬ adjacent X p n := by
  rintro ⟨q,hq,hsmall,hstep|hstep⟩
  · have := Nat.mul_le_mul_right p hq.two_le
    omega
  · have hdiv : q ∣ p := ⟨n,hstep⟩
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv
    omega

theorem survivor_floor (X : ℕ) (left : Finset ℕ)
    (coverage : ∀ p ∈ band X, p ∉ left → ∃ n ≤ X, adjacent X p n) :
    ((band X).filter Nat.Prime).card ≤ left.card := by
  apply card_le_card
  intro p h
  obtain ⟨hb,hp⟩ := mem_filter.mp h
  by_contra hl
  obtain ⟨n,hn,he⟩ := coverage p hb hl
  exact prime_isolated hp (mem_Ioc.mp (mem_filter.mp hb).1).1 hn he

open ArithmeticFunction
theorem rough_exact {X y : ℕ} (hX : 2 ≤ X) (hs : X.sqrt ≤ y) (hy : y ≤ X / 2) :
    (∑ n ∈ (band X).filter (fun n => n.Coprime y.factorial), moebius n) =
      -(((band X).filter Nat.Prime).card : ℤ) := by
  have he : (band X).filter (fun n => n.Coprime y.factorial) = (band X).filter Nat.Prime := by
    apply filter_congr
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    constructor
    · intro hc
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
      intro m hm hsm hd
      have hdiv := Nat.dvd_factorial (show 0 < m by omega)
        (hsm.trans ((Nat.sqrt_le_sqrt hi).trans hs))
      have h1 := Nat.dvd_gcd hd hdiv
      rw [hc.gcd_eq_one] at h1
      have := Nat.eq_one_of_dvd_one h1
      omega
    · intro hp
      rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
      omega
  rw [he]
  calc
    _ = ∑ _n ∈ (band X).filter Nat.Prime, (-1 : ℤ) :=
      sum_congr rfl fun _ h => moebius_apply_prime (mem_filter.mp h).2
    _ = _ := by simp

#print axioms rough_exact
#print axioms survivor_floor
#print axioms required_exits
end PrimeExit52
