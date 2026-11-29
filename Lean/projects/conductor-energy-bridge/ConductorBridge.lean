import CombDFT
import OrderCount
import SpectrumAssembly

noncomputable section
namespace Ratioque.ConductorBridge
open RHConnections

/-- **B1.** The conductor spectrum of the Mertens comb. -/
theorem efull2_mertensComb (B X L q : ℕ) (hL : 0 < L) (hdiv : ∀ a ∈ Finset.Icc 1 X, a ∣ L)
    (hq : q ∣ L) :
    Efull2 L q (mertensComb B X L) =
      if q ≤ X ∧ Nat.Coprime q B then
        CoherentEnergyBounds.j q * (ArithmeticFourierInversion.S B (X / q)) ^ 2
      else 0 := by
  exact assemble_spectrum B X L q hL hq (fun i k => comb_dft B X L i k hL hdiv) (order_count L q hL hq)

/-- **B2.** Summing the spectrum over the conductors `q ∣ L` gives the coherent energy. -/
theorem sum_efull2_mertensComb (B X L : ℕ) (hL : 0 < L) (hdiv : ∀ a ∈ Finset.Icc 1 X, a ∣ L) :
    ∑ q ∈ L.divisors, Efull2 L q (mertensComb B X L) =
      CoherentEnergyBounds.energy (ArithmeticFourierInversion.S B) B X := by
  rw [Finset.sum_congr rfl
    (fun q hq => efull2_mertensComb B X L q hL hdiv (Nat.dvd_of_mem_divisors hq))]
  rw [← Finset.sum_filter]
  unfold CoherentEnergyBounds.energy CoherentEnergyBounds.indices
  apply Finset.sum_congr
  · ext q
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hqL, -⟩, hqX, hcop⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hqL hL, hqX⟩, hcop⟩
    · rintro ⟨⟨h1, hqX⟩, hcop⟩
      exact ⟨⟨hdiv q (Finset.mem_Icc.2 ⟨h1, hqX⟩), hL.ne'⟩, hqX, hcop⟩
  · intro q _
    rfl

/-- The canonical host `L = lcm(1, …, X)`. -/
def Lx (X : ℕ) : ℕ := (Finset.Icc 1 X).lcm id

theorem Lx_pos (X : ℕ) : 0 < Lx X := by
  apply Nat.pos_of_ne_zero
  rw [Lx, Ne, Finset.lcm_eq_zero_iff]
  simp

theorem dvd_Lx {X a : ℕ} (ha : a ∈ Finset.Icc 1 X) : a ∣ Lx X := Finset.dvd_lcm ha

/-- **B3.** The total conductor spectrum of the Mertens comb grows like `X^(1+δ)` for every `δ > 0` iff RH. -/
theorem conductor_spectrum_growth_iff_RH (B : ℕ) :
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ q ∈ (Lx X).divisors, Efull2 (Lx X) q (mertensComb B X (Lx X)) ≤ C * (X : ℝ) ^ (1 + δ)) ↔
    RiemannHypothesis := by
  simp_rw [sum_efull2_mertensComb B _ _ (Lx_pos _) (fun a ha => dvd_Lx ha)]
  exact ArithmeticFourierInversion.coherent_energy_growth_iff_RH B

end Ratioque.ConductorBridge

end

#print axioms Ratioque.ConductorBridge.efull2_mertensComb
#print axioms Ratioque.ConductorBridge.sum_efull2_mertensComb
#print axioms Ratioque.ConductorBridge.conductor_spectrum_growth_iff_RH
