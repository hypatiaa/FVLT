import PrimeExit52
open Finset CommonFibre50 ArithmeticFunction
namespace PrimeExit52

theorem unique_supply {q r a b : ℕ} (hq : q.Prime) (hr : r.Prime)
    (ha : a.Prime) (hb : b.Prime) (hqr : q < r) (hab : a < b)
    (he : q*r = a*b) : q = a ∧ r = b := by
  have h1 := hq.dvd_mul.mp (show q ∣ a*b from ⟨r,he.symm⟩)
  have h2 := ha.dvd_mul.mp (show a ∣ q*r from ⟨b,he⟩)
  rw [Nat.prime_dvd_prime_iff_eq hq ha, Nat.prime_dvd_prime_iff_eq hq hb] at h1
  rw [Nat.prime_dvd_prime_iff_eq ha hq, Nat.prime_dvd_prime_iff_eq ha hr] at h2
  have hqa : q = a := by omega
  subst a
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hq.pos he⟩

theorem cover_primes (X : ℕ) (S : Finset ℕ) (hs : S ⊆ band X)
    (hprod : ∀ n ∈ S, ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ n = q*r)
    (hcount : ((band X).filter Nat.Prime).card ≤ S.card) :
    ∃ f : ↥((band X).filter Nat.Prime) ↪ ↥S,
      ∀ p, p.val.Coprime (f p).val ∧ moebius p.val + moebius (f p).val = 0 := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥((band X).filter Nat.Prime) ≤ Fintype.card ↥S by simpa using hcount)
  refine ⟨f, fun p => ?_⟩
  obtain ⟨hp,hpr⟩ := mem_filter.mp p.property
  obtain ⟨q,r,hq,hr,hlt,he⟩ := hprod _ (f p).property
  have hm : moebius (f p).val = 1 := by
    rw [he,isMultiplicative_moebius.map_mul_of_coprime
      ((Nat.coprime_primes hq hr).mpr hlt.ne),moebius_apply_prime hq,moebius_apply_prime hr]
    decide
  have hn : (f p).val ≠ p.val := by
    intro h
    rw [h,moebius_apply_prime hpr] at hm
    contradiction
  exact ⟨coprime_exit hpr (mem_Ioc.mp (mem_filter.mp hp).1).1 (hs (f p).property) hn,
    by rw [hm,moebius_apply_prime hpr]; decide⟩
#print axioms unique_supply
#print axioms cover_primes
end PrimeExit52
