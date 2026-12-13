import FVLT.Rendezvous

/-! One reference exists precisely when every prime reduction leaves a vacancy. -/
namespace FVLT.Address
variable {N : ℕ}

theorem prime_crt (r : ℕ → ℕ) (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) :
    ∃ d : ℕ, ∀ p ∈ S, d ≡ r p [MOD p] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p S hn ih =>
    have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    obtain ⟨d,hd⟩ := ih hS
    have co : Nat.Coprime p (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes (hp p (Finset.mem_insert_self _ _)) (hS q hq)).mpr
        (fun e => hn (e.symm ▸ hq))
    obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder co (r p) d
    refine ⟨x,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact hx
    · exact (hy.of_dvd (Finset.dvd_prod_of_mem (fun j => j) h)).trans (hd q h)

variable [NeZero N]

theorem residue_collision (d k : ZMod N) {p : ℕ} (hp : p ∣ N) :
    p ∣ (d-k).val ↔ d.val ≡ k.val [MOD p] := by
  let f := ZMod.castHom hp (ZMod p)
  have e (x : ZMod N) : (x.val : ZMod p) = f x := by
    rw [← map_natCast f, ZMod.natCast_zmod_val]
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, e, e, e, map_sub,
    sub_eq_zero]

theorem reference_test (d : ZMod N) (K : Set (ZMod N)) :
    addresses d K ↔ ∀ p ∈ N.primeFactors, ∀ k ∈ K, ¬ d.val ≡ k.val [MOD p] := by
  rw [family_gcd]
  constructor
  · intro h p hp k hk he
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have bad := Nat.dvd_gcd ((residue_collision d k hpd).mpr he) hpd
    rw [h k hk] at bad
    exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one bad
  · intro h k hk
    apply Nat.coprime_iff_gcd_eq_one.mp
    apply Nat.coprime_of_dvd'
    intro p hp h1 h2
    exact (h p (Nat.mem_primeFactors.mpr ⟨hp,h2,NeZero.ne N⟩) k hk
      ((residue_collision d k h2).mp h1)).elim

theorem reference_exists (K : Set (ZMod N)) :
    (∃ d, addresses d K) ↔
      ∀ p ∈ N.primeFactors, ∃ r : ℕ, r < p ∧ ∀ k ∈ K, ¬ r ≡ k.val [MOD p] := by
  constructor
  · rintro ⟨d,h⟩ p hp
    refine ⟨d.val % p, Nat.mod_lt _ (Nat.prime_of_mem_primeFactors hp).pos, ?_⟩
    intro k hk he
    apply (reference_test d K).mp h p hp k hk
    simpa only [Nat.ModEq, Nat.mod_mod] using he
  · intro h
    have allp : ∀ p : ℕ, ∃ r : ℕ, p ∈ N.primeFactors → ∀ k ∈ K, ¬ r ≡ k.val [MOD p] := by
      intro p
      by_cases hp : p ∈ N.primeFactors
      · obtain ⟨r,_,hr⟩ := h p hp
        exact ⟨r,fun _ => hr⟩
      · exact ⟨0,fun h' => (hp h').elim⟩
    choose r hr using allp
    obtain ⟨d,hd⟩ := prime_crt r N.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)
    refine ⟨d, (reference_test _ _).mpr ?_⟩
    intro p hp k hk he
    have e : (d : ZMod N).val ≡ d [MOD N] := by simp [ZMod.val_natCast, Nat.ModEq]
    exact hr p hp k hk (((e.of_dvd (Nat.dvd_of_mem_primeFactors hp)).trans (hd p hp)).symm.trans he)

theorem no_all_speeds (h : 1 < N) : ¬ ∃ d : ZMod N, addresses d Set.univ := by
  rintro ⟨d,hd⟩
  have e := (family_gcd _ _).mp hd d (Set.mem_univ _)
  simp at e
  omega

end FVLT.Address
