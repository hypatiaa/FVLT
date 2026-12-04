import FockCheck

/-! Exact conductor readout on the degree-one part of an output polynomial. -/

set_option maxRecDepth 12000

namespace FVLT.VirasoroReadout

open Finset MvPolynomial FockCheck
noncomputable section

section Compression

variable {A : Type*} [Ring A]

/-- The bracket of two compressed operators contains two terms through the
complement. The formula uses only the projector identity. -/
theorem compression_bracket (P X Y : A) (hP : P * P = P) :
    (P * X * P) * (P * Y * P) - (P * Y * P) * (P * X * P) =
      P * (X * Y - Y * X) * P -
        P * X * (1 - P) * Y * P + P * Y * (1 - P) * X * P := by
  have collapse (X Y : A) :
      (P * X * P) * (P * Y * P) = P * X * P * Y * P := by
    calc
      _ = (P * X) * (P * P) * Y * P := by noncomm_ring
      _ = _ := by rw [hP]
  rw [collapse X Y, collapse Y X]
  noncomm_ring

/-- An ambient bracket restricts exactly when the two ordered passages
through the complementary sector agree. -/
theorem compression_bracket_eq_iff (P X Y : A) (hP : P * P = P) :
    (P * X * P) * (P * Y * P) - (P * Y * P) * (P * X * P) =
        P * (X * Y - Y * X) * P ↔
      P * X * (1 - P) * Y * P = P * Y * (1 - P) * X * P := by
  rw [compression_bracket P X Y hP]
  constructor
  · intro h
    have hh := congrArg
      (fun z : A => z + P * X * (1 - P) * Y * P - P * (X * Y - Y * X) * P) h
    convert hh.symm using 1 <;> abel
  · intro h
    rw [h, sub_add_cancel]

end Compression

section Virasoro

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The standard Virasoro central coefficient for the ordered pair of modes. -/
def centralCoefficient (m n : ℤ) (c : ℂ) : ℂ :=
  if m + n = 0 then c * ((m : ℂ) ^ 3 - m) / 12 else 0

/-- Compressing a pair from an ambient Virasoro action sends the central
identity to the projector and retains both complementary passages. -/
theorem compressed_virasoro_pair (P : A) (hP : P * P = P) (L : ℤ → A)
    (m n : ℤ) (c : ℂ)
    (hBracket : L m * L n - L n * L m =
      ((m - n : ℤ) : ℂ) • L (m + n) + centralCoefficient m n c • (1 : A)) :
    (P * L m * P) * (P * L n * P) - (P * L n * P) * (P * L m * P) =
      ((m - n : ℤ) : ℂ) • (P * L (m + n) * P) + centralCoefficient m n c • P
        - P * L m * (1 - P) * L n * P + P * L n * (1 - P) * L m * P := by
  rw [compression_bracket P (L m) (L n) hP, hBracket]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hP]

end Virasoro

section Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extract the degree-one coefficients at the selected labels. -/
def oneParticleMask (S : Finset ι) : Module.End ℂ (Poly ι) where
  toFun f := oneParticle (fun i => if i ∈ S then f.coeff (Finsupp.single i 1) else 0)
  map_add' f g := by
    unfold oneParticle
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi, AddMonoidAlgebra.coeff_add, add_mul]
  map_smul' c f := by
    unfold oneParticle
    simp only [RingHom.id_apply, Finset.smul_sum, coeff_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp [hi, smul_eq_mul, C_mul, MvPolynomial.smul_eq_C_mul, mul_assoc]
    · simp [hi]

theorem coeff_oneParticleMask (S : Finset ι) (f : Poly ι) (i : ι) :
    (oneParticleMask S f).coeff (Finsupp.single i 1) =
      if i ∈ S then f.coeff (Finsupp.single i 1) else 0 := by
  exact coeff_oneParticle _ _

theorem oneParticleMask_apply_twice (S : Finset ι) (f : Poly ι) :
    oneParticleMask S (oneParticleMask S f) = oneParticleMask S f := by
  change oneParticle _ = oneParticle _
  apply congrArg oneParticle
  funext i
  rw [coeff_oneParticleMask]
  by_cases hi : i ∈ S <;> simp [hi]

theorem oneParticleMask_idempotent (S : Finset ι) :
    oneParticleMask S * oneParticleMask S = oneParticleMask S := by
  apply LinearMap.ext
  intro f
  exact oneParticleMask_apply_twice S f

theorem oneParticleMask_on_oneParticle (S : Finset ι) (b : ι → ℂ) :
    oneParticleMask S (oneParticle b) =
      oneParticle (fun i => if i ∈ S then b i else 0) := by
  change oneParticle _ = oneParticle _
  apply congrArg oneParticle
  funext i
  rw [coeff_oneParticle]

theorem oneParticleMask_X (S : Finset ι) (k : ι) :
    oneParticleMask S (X k) = if k ∈ S then X k else 0 := by
  change oneParticle _ = _
  unfold oneParticle
  rw [Finset.sum_eq_single k]
  · by_cases hk : k ∈ S <;> simp [coeff_X, hk]
  · intro i _ hi
    simp [coeff_X, Finsupp.single_left_inj, Ne.symm hi]
  · simp

theorem oneParticleMask_square (S : Finset ι) (a : ℂ) (k : ι) :
    oneParticleMask S (C a * X k ^ 2) = 0 := by
  change oneParticle _ = 0
  unfold oneParticle
  apply Finset.sum_eq_zero
  intro i _
  simp [coeff_C_mul, coeff_single_X_pow]

/-- Squared coefficient norm on degree one, with the sum convention. -/
def oneParticlePower (f : Poly ι) : ℝ :=
  ∑ i : ι, ‖f.coeff (Finsupp.single i 1)‖ ^ 2

/-- Parseval for the two complementary sets of degree-one coordinates. -/
theorem oneParticlePower_split (S : Finset ι) (f : Poly ι) :
    oneParticlePower f = oneParticlePower (oneParticleMask S f) +
      oneParticlePower (f - oneParticleMask S f) := by
  simp only [oneParticlePower, ← Finset.sum_add_distrib, coeff_sub, coeff_oneParticleMask]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [hi]

end Polynomial

/-- All signed Fourier bins of exact conductor 720. -/
def topBins : Finset (ZMod 720) :=
  univ.filter (fun k : ZMod 720 => k.val.Coprime 720)

abbrev shellProjection := oneParticleMask topBins

/-- The abstract polynomial readout is precisely the existing FVLT Fourier
projector on encoded shell signals. -/
theorem shellProjection_intertwines (x : Signal) :
    shellProjection (oneParticle (amplitude x)) =
      oneParticle (amplitude (topProjection x)) := by
  rw [← conductor_number_intertwines, sector_oneParticle]
  exact oneParticleMask_on_oneParticle topBins (amplitude x)

/-- The retained one-particle weight has FVLT's existing finite normalization. -/
theorem shellProjection_power (x : Signal) :
    fullEnergy x = 720 * oneParticlePower (shellProjection (oneParticle (amplitude x))) := by
  rw [full_energy_all_bins, oneParticlePower, sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_oneParticleMask, coeff_oneParticle]
  simp only [topBins, mem_filter, mem_univ, true_and]
  split_ifs <;> simp

/-- Read an output with nonnegative integer oscillator labels by first reducing
its labels modulo 720. On degree one this adds the coefficients in each
residue class. The degree-one mask comes after the output is formed. -/
def periodizedReadout : Poly ℕ →ₗ[ℂ] Poly (ZMod 720) :=
  shellProjection.comp (MvPolynomial.rename (fun k : ℕ => (k : ZMod 720))).toLinearMap

theorem periodizedReadout_mode (k : ℕ) :
    periodizedReadout (X k) = if k.Coprime 720 then X (k : ZMod 720) else 0 := by
  have hval : ((k : ZMod 720).val).Coprime 720 ↔ k.Coprime 720 := by
    have h := (Nat.gcd_rec 720 k).symm.trans (Nat.gcd_comm 720 k)
    simp only [ZMod.val_natCast, Nat.coprime_iff_gcd_eq_one, h]
  change shellProjection (MvPolynomial.rename (fun k : ℕ => (k : ZMod 720)) (X k)) = _
  rw [MvPolynomial.rename_X, oneParticleMask_X]
  simp only [topBins, mem_filter, mem_univ, true_and, hval]

/-- The FVLT conductor energy only measures degree one, even if a
higher-degree output uses a coprime oscillator label. -/
theorem periodizedReadout_square (a : ℂ) (k : ℕ) :
    periodizedReadout (C a * X k ^ 2) = 0 := by
  change shellProjection (MvPolynomial.rename (fun j : ℕ => (j : ZMod 720))
    (C a * X k ^ 2)) = 0
  rw [map_mul, MvPolynomial.rename_C, map_pow, MvPolynomial.rename_X]
  exact oneParticleMask_square topBins a _

end
end FVLT.VirasoroReadout
