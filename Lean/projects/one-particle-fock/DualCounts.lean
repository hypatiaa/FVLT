import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! Exact dimensions of the primitive Fourier sectors in the two-shell example.
The labels are units modulo the period. -/

namespace FVLT.DualCounts

set_option maxRecDepth 4096

theorem totient720 : Nat.totient 720 = 192 := by
  change Nat.totient (((2 : ℕ) ^ (3 + 1) * (3 : ℕ) ^ (1 + 1)) * 5) = 192
  rw [Nat.totient_mul (by decide), Nat.totient_mul (by decide),
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 2),
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 3),
    Nat.totient_prime (by decide : Nat.Prime 5)]
  decide

theorem totient1001 : Nat.totient 1001 = 720 := by
  change Nat.totient ((7 * 11) * 13) = 720
  rw [Nat.totient_mul (by decide), Nat.totient_mul (by decide),
    Nat.totient_prime (by decide : Nat.Prime 7),
    Nat.totient_prime (by decide : Nat.Prime 11),
    Nat.totient_prime (by decide : Nat.Prime 13)]

theorem dual_bin_count : Fintype.card (ZMod 720720)ˣ = 138240 := by
  rw [ZMod.card_units_eq_totient]
  change Nat.totient (720 * 1001) = 138240
  rw [Nat.totient_mul (by decide), totient720, totient1001]

/-- Opposite primitive frequencies are distinct on this shell. -/
theorem opposite_ne (u : (ZMod 720720)ˣ) : -u ≠ u := by
  intro h
  have hu : -(1 : (ZMod 720720)ˣ) = 1 := by
    simpa using congrArg (fun x : (ZMod 720720)ˣ => x * u⁻¹) h
  have hh : (-1 : ZMod 720720) = 1 := congrArg Units.val hu
  exact (by decide : (-1 : ZMod 720720) ≠ 1) hh

theorem half_dual_bin_count : Fintype.card (ZMod 720720)ˣ / 2 = 69120 := by
  rw [dual_bin_count]

end FVLT.DualCounts
