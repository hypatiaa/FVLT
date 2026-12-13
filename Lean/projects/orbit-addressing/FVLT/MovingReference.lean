import FVLT.ReferenceChoice
import Mathlib.Data.Nat.Squarefree

namespace FVLT.Address
variable {N : ℕ} [NeZero N]

/-- The vacancy condition with an explicit motion requirement. A nonzero
vacancy at one prime suffices. Repeated prime factors permit a nonzero
multiple of every prime factor even when only zero is vacant. -/
theorem moving_reference (K : Set (ZMod N)) :
    (∃ d, d ≠ 0 ∧ addresses d K) ↔
    (∀ p ∈ N.primeFactors, ∃ r : ℕ, r < p ∧ ∀ k ∈ K, ¬ r ≡ k.val [MOD p]) ∧
    (¬ N ∣ ∏ p ∈ N.primeFactors, p ∨
      ∃ p ∈ N.primeFactors, ∃ r : ℕ, 0 < r ∧ r < p ∧ ∀ k ∈ K, ¬ r ≡ k.val [MOD p]) := by
  constructor
  · rintro ⟨d,hd,h⟩
    refine ⟨(reference_exists K).mp ⟨d,h⟩, ?_⟩
    by_cases he : ∃ p ∈ N.primeFactors, ¬ p ∣ d.val
    · obtain ⟨p,hp,hne⟩ := he
      right
      refine ⟨p,hp,d.val % p,Nat.pos_of_ne_zero (fun e => hne (Nat.dvd_of_mod_eq_zero e)),
        Nat.mod_lt _ (Nat.prime_of_mem_primeFactors hp).pos,?_⟩
      intro k hk hh
      apply (reference_test d K).mp h p hp k hk
      simpa only [Nat.ModEq, Nat.mod_mod] using hh
    · left
      intro hn
      have hval : d.val ≠ 0 := fun e => hd (by rw [← ZMod.natCast_zmod_val d, e, Nat.cast_zero])
      have hdiv : N ∣ d.val := by
        apply hn.trans
        apply (Nat.prod_primeFactors_dvd_iff hval).mpr
        intro p hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          Classical.byContradiction fun hnot => he ⟨p,hp,hnot⟩,hval⟩
      exact hd (by rw [← ZMod.natCast_zmod_val d, ZMod.natCast_eq_zero_iff]; exact hdiv)
  · rintro ⟨vac,alt⟩
    obtain ⟨d,hd⟩ := (reference_exists K).mpr vac
    by_cases h : d = 0
    · subst d
      rcases alt with hn | ⟨p,hp,r,hr,hrp,free⟩
      · let R := ∏ p ∈ N.primeFactors, p
        refine ⟨R,fun eq => hn ((ZMod.natCast_eq_zero_iff _ _).mp eq),
          (reference_test _ _).mpr ?_⟩
        intro q hq k hk eq
        have e : (R : ZMod N).val ≡ R [MOD N] := by simp [Nat.ModEq,ZMod.val_natCast]
        have hqr : q ∣ R := Finset.dvd_prod_of_mem (fun i => i) hq
        have hz : R ≡ (0 : ZMod N).val [MOD q] := by
          simp [Nat.ModEq, Nat.mod_eq_zero_of_dvd hqr]
        exact (reference_test _ _).mp hd q hq k hk
          (((e.of_dvd (Nat.dvd_of_mem_primeFactors hq)).trans hz).symm.trans eq)
      · let f := fun q : ℕ => if q = p then r else 0
        obtain ⟨x,hx⟩ := prime_crt f N.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)
        have e : (x : ZMod N).val ≡ x [MOD N] := by simp [Nat.ModEq,ZMod.val_natCast]
        have lift (q : ℕ) (hq : q ∈ N.primeFactors) :
            (x : ZMod N).val ≡ f q [MOD q] :=
          (e.of_dvd (Nat.dvd_of_mem_primeFactors hq)).trans (hx q hq)
        refine ⟨x,?_,(reference_test _ _).mpr ?_⟩
        · intro eq
          have hh := lift p hp
          simp [eq, f, Nat.ModEq, Nat.mod_eq_of_lt hrp] at hh
          omega
        · intro q hq k hk eq
          have hh := (lift q hq).symm.trans eq
          by_cases hqp : q = p
          · subst q
            exact free k hk (by simpa [f] using hh)
          · exact (reference_test _ _).mp hd q hq k hk (by simpa [f,hqp] using hh)
    · exact ⟨d,h,hd⟩

end FVLT.Address
