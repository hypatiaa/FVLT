import Align

namespace PrimitiveAtlas
open DirichletCharacter Finset ArithmeticFunction Ratioque.CrystalBridge

theorem primitive_at_prime {q : ℕ} (hq : q.Prime) (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) : χ.IsPrimitive := by
  rw [isPrimitive_def]
  rcases hq.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h|h
  · have e : χ.primitiveCharacter = 1 := by
      generalize χ.primitiveCharacter = ψ
      revert ψ
      rw [h]
      exact level_one
    have r := χ.changeLevel_primitiveCharacter
    rw [e, map_one] at r
    exact (hne r.symm).elim
  exact h

theorem align (X B : ℕ) :
    ∃ q > B, ∃ _ : NeZero q, ∃ χ : DirichletCharacter ℂ q,
      q.Prime ∧ χ.IsPrimitive ∧ χ ≠ 1 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ X → χ p = -1 := by
  let s := (range (X+1)).filter fun p => p.Prime ∧ p ≠ 2
  obtain ⟨q,hq,hf,_,he⟩ := prescribe s (fun p h => (mem_filter.mp h).2.1)
    (fun p h => (mem_filter.mp h).2.2) (max 2 B)
  have gt : 2 < q := lt_of_le_of_lt (le_max_left _ _) hq
  let χ : DirichletCharacter ℂ q := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom ℂ)
  have hne : χ ≠ 1 := by
    obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one (F := ZMod q)
      (by rw [ZMod.ringChar_zmod_n];omega)
    have nz : x ≠ 0 := by intro h; simp [h] at hx
    intro e
    have eq := DFunLike.congr_fun e x
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr nz)] at eq
    simp [χ,hx] at eq
    norm_num at eq
  refine ⟨q,lt_of_le_of_lt (le_max_right _ _) hq,⟨hf.out.ne_zero⟩,χ,hf.out,
    primitive_at_prime hf.out χ hne,hne,?_⟩
  intro p hp ht hx
  have hh := he p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,ht⟩)
  unfold legendreSym at hh
  rw [Int.cast_natCast] at hh
  simp [χ,hh]

theorem aligned_coeff {q X : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ X → χ p = -1)
    (n : ℕ) (hn : n ≤ X) (hc : n.Coprime 6) :
    twistedCoeff χ n = if Squarefree n then 1 else 0 := by
  classical
  unfold twistedCoeff
  split
  next h =>
    have hn0 : n ≠ 0 := by intro e; simp [e] at hc
    have eq : χ n = ∏ _p ∈ n.primeFactors, (-1 : ℂ) := by
      calc
        χ n = χ ((∏ p ∈ n.primeFactors, p : ℕ) : ZMod q) := by rw [Nat.prod_primeFactors_of_squarefree h]
        _ = _ := by
          rw [Nat.cast_prod,map_prod]
          apply prod_congr rfl
          intro p hp
          exact hχ p (Nat.prime_of_mem_primeFactors hp) (by
            intro e
            have hd := Nat.dvd_of_mem_primeFactors hp
            rw [e] at hd
            exact Nat.prime_two.coprime_iff_not_dvd.mp (hc.of_dvd_left hd) (by decide))
            ((Nat.le_of_mem_primeFactors hp).trans hn)
    rw [eq,prod_const,moebius_apply_of_squarefree h,cardFactors_apply,← Nat.toFinset_factors,
      List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList hn0).mp h)]
    push_cast
    rw [← mul_pow]
    simp
  next h => simp [moebius_eq_zero_of_not_squarefree h]

end PrimitiveAtlas
