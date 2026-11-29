import FVLTDivisorAtlasV1

/-! FVLT kernel I.1 and I.5: actual gcd/lcm bounded lattice interfaces.
Finite and distributive atom interfaces are installed only for positive N.
The generic raw divisor type at zero is not called a finite atlas atom. -/
namespace FVLT.AtomLatticeV1
open DivisorAtlasV1

instance (N : ℕ) : Lattice (Divisor N) where
  sup := lcmDivisor
  le_sup_left a b := Nat.dvd_lcm_left a.val b.val
  le_sup_right a b := Nat.dvd_lcm_right a.val b.val
  sup_le _ _ _ ha hb := Nat.lcm_dvd ha hb
  inf := gcdDivisor
  inf_le_left a b := Nat.gcd_dvd_left a.val b.val
  inf_le_right a b := Nat.gcd_dvd_right a.val b.val
  le_inf _ _ _ hab hac := Nat.dvd_gcd hab hac

instance (N : ℕ) : OrderBot (Divisor N) where
  bot := ⟨1, Nat.one_dvd N⟩
  bot_le a := Nat.one_dvd a.val

instance (N : ℕ) : OrderTop (Divisor N) where
  top := ⟨N,dvd_rfl⟩
  le_top a := a.dvd_atom

@[simp] theorem inf_val {N : ℕ} (a b : Divisor N) :
    (a ⊓ b).val = Nat.gcd a.val b.val := rfl

@[simp] theorem sup_val {N : ℕ} (a b : Divisor N) :
    (a ⊔ b).val = Nat.lcm a.val b.val := rfl

@[simp] theorem bot_val (N : ℕ) : (⊥ : Divisor N).val = 1 := rfl
@[simp] theorem top_val (N : ℕ) : (⊤ : Divisor N).val = N := rfl

instance (N : ℕ) [NeZero N] : DistribLattice (Divisor N) where
  le_sup_inf x y z := by
    have hN : N ≠ 0 := NeZero.ne N
    let a := gcdDivisor (lcmDivisor x y) (lcmDivisor x z)
    let b := lcmDivisor x (gcdDivisor y z)
    have hf : (encode hN a).val ≤ (encode hN b).val := by
      dsimp [a,b]
      rw [encode_gcd, encode_lcm, encode_lcm, encode_lcm, encode_gcd]
      intro p
      change min (max ((encode hN x).val p) ((encode hN y).val p))
        (max ((encode hN x).val p) ((encode hN z).val p)) ≤
        max ((encode hN x).val p) (min ((encode hN y).val p) ((encode hN z).val p))
      exact DistribLattice.le_sup_inf _ _ _
    exact (Nat.factorization_le_iff_dvd (divisor_ne_zero hN a)
      (divisor_ne_zero hN b)).mp hf

def divisorsEquiv {N : ℕ} (hN : N ≠ 0) : Divisor N ≃ ↥(Nat.divisors N) where
  toFun d := ⟨d.val, Nat.mem_divisors.mpr ⟨d.dvd_atom,hN⟩⟩
  invFun d := ⟨d.val, (Nat.mem_divisors.mp d.property).1⟩
  left_inv _ := Divisor.ext rfl
  right_inv _ := Subtype.ext rfl

noncomputable instance (N : ℕ) [NeZero N] : Fintype (Divisor N) :=
  Fintype.ofEquiv ↥(Nat.divisors N) (divisorsEquiv (NeZero.ne N)).symm

theorem card_divisor {N : ℕ} [NeZero N] :
    Fintype.card (Divisor N) = (Nat.divisors N).card := by
  simpa using Fintype.card_congr (divisorsEquiv (NeZero.ne N))

theorem encode_inf {N : ℕ} (hN : N ≠ 0) (a b : Divisor N) :
    (encode hN (a ⊓ b)).val = (encode hN a).val ⊓ (encode hN b).val :=
  encode_gcd hN a b

theorem encode_sup {N : ℕ} (hN : N ≠ 0) (a b : Divisor N) :
    (encode hN (a ⊔ b)).val = (encode hN a).val ⊔ (encode hN b).val :=
  encode_lcm hN a b

theorem atom_distributivity {N : ℕ} [NeZero N] (a b c : Divisor N) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := inf_sup_left a b c

/-- The N=1 edge case is a singleton atom. -/
theorem atom_one_unique (d : Divisor 1) : d = (⊥ : Divisor 1) := by
  apply Divisor.ext
  exact divisor_one_unique d

end FVLT.AtomLatticeV1
