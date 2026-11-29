import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Factorization.Basic

/-! General positive-atom divisor/exponent interface for FVLT v3.3.0.
Divisors carry divisibility order, not the ordinary numerical order. -/
namespace FVLT.DivisorAtlasV1

structure Divisor (N : ℕ) where
  val : ℕ
  dvd_atom : val ∣ N
  deriving DecidableEq

@[ext] theorem Divisor.ext {N : ℕ} {d e : Divisor N} (h : d.val = e.val) : d = e := by
  cases d
  cases e
  cases h
  rfl

instance (N : ℕ) : PartialOrder (Divisor N) where
  le d e := d.val ∣ e.val
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h₁ h₂ := Divisor.ext (Nat.dvd_antisymm h₁ h₂)

abbrev ExponentGrid (N : ℕ) := {f : ℕ →₀ ℕ // f ≤ N.factorization}

theorem divisor_ne_zero {N : ℕ} (hN : N ≠ 0) (d : Divisor N) : d.val ≠ 0 :=
  by
    intro hz
    have hzero : N = 0 := by simpa [hz] using d.dvd_atom
    exact hN hzero

def encode {N : ℕ} (hN : N ≠ 0) (d : Divisor N) : ExponentGrid N :=
  ⟨d.val.factorization,
   (Nat.factorization_le_iff_dvd (divisor_ne_zero hN d) hN).mpr d.dvd_atom⟩

def decode {N : ℕ} (f : ExponentGrid N) : Divisor N :=
  ⟨f.val.prod (· ^ ·), Nat.prod_pow_dvd_of_le_factorization f.property⟩

theorem decode_encode {N : ℕ} (hN : N ≠ 0) (d : Divisor N) :
    decode (encode hN d) = d := by
  apply Divisor.ext
  exact Nat.prod_factorization_pow_eq_self (divisor_ne_zero hN d)

theorem encode_decode {N : ℕ} (hN : N ≠ 0) (f : ExponentGrid N) :
    encode hN (decode f) = f := by
  apply Subtype.ext
  exact Nat.factorization_prod_pow_eq_self_of_le_factorization f.property

def divisorOrderIso {N : ℕ} (hN : N ≠ 0) : Divisor N ≃o ExponentGrid N where
  toFun := encode hN
  invFun := decode
  left_inv := decode_encode hN
  right_inv := encode_decode hN
  map_rel_iff' := by
    intro d e
    exact Nat.factorization_le_iff_dvd (divisor_ne_zero hN d) (divisor_ne_zero hN e)

def gcdDivisor {N : ℕ} (d e : Divisor N) : Divisor N :=
  ⟨Nat.gcd d.val e.val, dvd_trans (Nat.gcd_dvd_left _ _) d.dvd_atom⟩

def lcmDivisor {N : ℕ} (d e : Divisor N) : Divisor N :=
  ⟨Nat.lcm d.val e.val, Nat.lcm_dvd d.dvd_atom e.dvd_atom⟩

theorem encode_gcd {N : ℕ} (hN : N ≠ 0) (d e : Divisor N) :
    (encode hN (gcdDivisor d e)).val = (encode hN d).val ⊓ (encode hN e).val :=
  Nat.factorization_gcd (divisor_ne_zero hN d) (divisor_ne_zero hN e)

theorem encode_lcm {N : ℕ} (hN : N ≠ 0) (d e : Divisor N) :
    (encode hN (lcmDivisor d e)).val = (encode hN d).val ⊔ (encode hN e).val :=
  Nat.factorization_lcm (divisor_ne_zero hN d) (divisor_ne_zero hN e)

theorem coordinate_gcd {N : ℕ} (hN : N ≠ 0) (d e : Divisor N) (p : ℕ) :
    (encode hN (gcdDivisor d e)).val p = min ((encode hN d).val p) ((encode hN e).val p) := by
  rw [encode_gcd]
  rfl

theorem coordinate_lcm {N : ℕ} (hN : N ≠ 0) (d e : Divisor N) (p : ℕ) :
    (encode hN (lcmDivisor d e)).val p = max ((encode hN d).val p) ((encode hN e).val p) := by
  rw [encode_lcm]
  rfl

theorem divisor_one_unique (d : Divisor 1) : d.val = 1 := Nat.eq_one_of_dvd_one d.dvd_atom

theorem exponentGrid_one_zero (f : ExponentGrid 1) : f.val = 0 := by
  have h : f.val ≤ 0 := by simpa using f.property
  exact le_antisymm h zero_le

#print axioms divisorOrderIso
#print axioms encode_gcd
#print axioms encode_lcm
#print axioms exponentGrid_one_zero
end FVLT.DivisorAtlasV1
