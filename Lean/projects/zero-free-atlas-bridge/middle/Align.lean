import Mathlib
import CrystalBridge

namespace PrimitiveAtlas
open DirichletCharacter Finset ArithmeticFunction Ratioque.CrystalBridge

theorem residue (p : ℕ) (hp : p.Prime) (ht : p ≠ 2) :
    ∃ a : ℕ, a.Coprime p ∧ ∀ q : ℕ, q ≡ a [MOD p] →
      ∀ [Fact p.Prime], legendreSym p q = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n])
  have nz : x ≠ 0 := by intro h; simp [h] at hx
  refine ⟨x.val, ?_, ?_⟩
  · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro h
    have he := (ZMod.natCast_eq_zero_iff x.val p).mpr h
    exact nz (by simpa using he)
  · intro q h _
    unfold legendreSym
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff q x.val p).mpr h, ZMod.natCast_zmod_val]
    exact hx

theorem prescribe (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    (ht : ∀ p ∈ s, p ≠ 2) (B : ℕ) :
    ∃ q > B, ∃ _ : Fact q.Prime, q % 4 = 1 ∧ ∀ p ∈ s, legendreSym q p = -1 := by
  classical
  choose! a ha hb using fun p h => residue p (hp p h) (ht p h)
  obtain ⟨b,hb'⟩ := Nat.chineseRemainderOfFinset a id s (fun p h => (hp p h).ne_zero)
    (fun p h q k ne => (Nat.coprime_primes (hp p h) (hp q k)).mpr ne)
  let N := ∏ p ∈ s, p
  have hn : N ≠ 0 := prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero
  have h4 : Nat.Coprime 4 N := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    exact (show Nat.Coprime 2 p from (Nat.coprime_primes Nat.prime_two (hp p h)).mpr (ht p h).symm).pow_left 2
  obtain ⟨c,hc,hc'⟩ := Nat.chineseRemainder h4 1 b
  have hcn : c.Coprime (4*N) := by
    rw [Nat.coprime_mul_iff_right]
    refine ⟨by rw [Nat.coprime_iff_gcd_eq_one,hc.gcd_eq];simp, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one,hc'.gcd_eq,← Nat.coprime_iff_gcd_eq_one]
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    have e : b ≡ a p [MOD p] := hb' p h
    rw [Nat.coprime_iff_gcd_eq_one,e.gcd_eq]
    exact ha p h
  obtain ⟨q,hq,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq B (by positivity) hcn
  have hq4 := (hmod.of_dvd (dvd_mul_right 4 N)).trans hc
  let : Fact q.Prime := ⟨hpr⟩
  refine ⟨q,hq,‹Fact q.Prime›,hq4,?_⟩
  intro p h
  let : Fact p.Prime := ⟨hp p h⟩
  have he : q ≡ b [MOD N] := (hmod.of_dvd (dvd_mul_left N 4)).trans hc'
  have eq : q ≡ a p [MOD p] := (he.of_dvd (dvd_prod_of_mem id h)).trans (hb' p h)
  exact (legendreSym.quadratic_reciprocity_one_mod_four (p := q) (q := p) hq4 (ht p h)).symm.trans (hb p h q eq)

end PrimitiveAtlas

