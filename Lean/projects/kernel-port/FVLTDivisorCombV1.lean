import FVLTLocalCombV1

/-! Kernel Rmk9.7k: arithmetic local-comb size, uniform in the selected divisor. -/
namespace FVLT.DivisorCombV1
open DivisorAtlasV1 FinitePrimeProductV1 LocalCombV1 OmegaV1
noncomputable section

abbrev Caps (N : ℕ) := fun p : PrimeIndex N => N.factorization p.val

def InLocalComb {N : ℕ} (hN : N ≠ 0) (d e : Divisor N) : Prop :=
  InComb (Caps N) (divisorBoxIso hN d) (divisorBoxIso hN e)

abbrev LocalComb {N : ℕ} (hN : N ≠ 0) (d : Divisor N) :=
  {e : Divisor N // InLocalComb hN d e}

def localCombEquiv {N : ℕ} (hN : N ≠ 0) (d : Divisor N) :
    LocalComb hN d ≃ Comb (Caps N) (divisorBoxIso hN d) where
  toFun e := ⟨divisorBoxIso hN e.val,e.property⟩
  invFun y := ⟨(divisorBoxIso hN).symm y.val,by
    change InComb (Caps N) (divisorBoxIso hN d) (divisorBoxIso hN ((divisorBoxIso hN).symm y.val))
    rw [OrderIso.apply_symm_apply]
    exact y.property⟩
  left_inv e := by apply Subtype.ext; exact (divisorBoxIso hN).symm_apply_apply e.val
  right_inv y := by apply Subtype.ext; exact (divisorBoxIso hN).apply_symm_apply y.val

instance {N : ℕ} (hN : N ≠ 0) (d : Divisor N) : Fintype (LocalComb hN d) :=
  Fintype.ofEquiv (Comb (Caps N) (divisorBoxIso hN d)) (localCombEquiv hN d).symm

theorem sum_caps_eq_omega (N : ℕ) : (∑ p : PrimeIndex N, Caps N p) = omega N := by
  change (∑ p : PrimeIndex N, N.factorization p.val) = N.factorization.sum (fun _ e => e)
  rw [Finset.sum_coe_sort]
  rfl

theorem localComb_card {N : ℕ} (hN : N ≠ 0) (d : Divisor N) :
    Fintype.card (LocalComb hN d) = 1 + omega N := by
  rw [Fintype.card_congr (localCombEquiv hN d),card_comb,sum_caps_eq_omega]

theorem selection_independent {N : ℕ} (hN : N ≠ 0) (d e : Divisor N) :
    Fintype.card (LocalComb hN d) = Fintype.card (LocalComb hN e) := by
  rw [localComb_card,localComb_card]

theorem anchor_mem {N : ℕ} (hN : N ≠ 0) (d : Divisor N) : InLocalComb hN d d :=
  Or.inl rfl

theorem membership_iff_agree_off_prime {N : ℕ} (hN : N ≠ 0) (d e : Divisor N) :
    InLocalComb hN d e ↔ e=d ∨ ∃ p : PrimeIndex N,
      ∀ q : PrimeIndex N, q≠p → e.val.factorization q.val=d.val.factorization q.val := by
  unfold InLocalComb
  rw [inComb_iff_strands]
  simp only [(divisorBoxIso hN).injective.eq_iff,Fin.ext_iff,divisor_box_coordinate]

theorem unit_comb_card (d : Divisor 1) :
    Fintype.card (LocalComb (by decide : 1≠0) d) = 1 := by
  rw [localComb_card,omega_one]

end
end FVLT.DivisorCombV1
