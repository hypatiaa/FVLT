import Verified

noncomputable section

namespace Ratioque.ConductorBridge

open RHConnections

/-- Additive order of the frequency `k` in `ℤ/Lℤ`: `L / gcd(k, L)` (so `k = 0` has order 1). -/
def ordZ (L k : ℕ) : ℕ := L / Nat.gcd k L

/-- Exact conductor of a frequency pair on `(ℤ/Lℤ)²`: the lcm of the two orders. -/
def ord2 (L k₁ k₂ : ℕ) : ℕ := Nat.lcm (ordZ L k₁) (ordZ L k₂)

/-- Unnormalized two-dimensional DFT on `(ℤ/Lℤ)²`, indices in `range L`. -/
def dft2 (L : ℕ) (Y : ℕ → ℕ → ℂ) (k₁ k₂ : ℕ) : ℂ :=
  ∑ s ∈ Finset.range L, ∑ t ∈ Finset.range L,
    Y s t * Complex.exp (-(2 * Real.pi * Complex.I) * ((k₁ * s + k₂ * t : ℕ) : ℂ) / (L : ℂ))

/-- Full exact-conductor energy on `(ℤ/Lℤ)²` (kernel sum scale `E_q^full = L^{-d} Σ_{ord k = q} |X(k)|²`, `d = 2`). -/
def Efull2 (L q : ℕ) (Y : ℕ → ℕ → ℂ) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ * ∑ k₁ ∈ Finset.range L, ∑ k₂ ∈ Finset.range L,
    if ord2 L k₁ k₂ = q then ‖dft2 L Y k₁ k₂‖ ^ 2 else 0

/-- The Mertens comb on `(ℤ/Lℤ)²`. -/
def mertensComb (B X L : ℕ) (s t : ℕ) : ℂ :=
  ((L : ℂ))⁻¹ * ∑ a ∈ (Finset.Icc 1 X).filter (fun a => Nat.Coprime a B),
    (a : ℂ) * ((ArithmeticFourierInversion.M (X / a) : ℝ) : ℂ) * (if a ∣ s ∧ a ∣ t then 1 else 0)

end Ratioque.ConductorBridge

end
