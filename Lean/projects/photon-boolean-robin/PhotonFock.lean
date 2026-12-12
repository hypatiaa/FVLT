import VernierPhoton
import FockCheck

namespace FVLT.VernierPhoton

open Finset FVLT.FockCheck
noncomputable section

abbrev Bin := ZMod 720720

section Generic
variable {N : ℕ} [NeZero N]

/-- Embed the two mode amplitudes in the actual signed Fourier bins. -/
def twoBins (a b : ZMod N) (ψ : Ket Qubit) (k : ZMod N) : ℂ :=
  if k = a then ψ.vec 0 else if k = b then ψ.vec 1 else 0

def photonPol (a b : ZMod N) (ψ : Ket Qubit) := oneParticle (twoBins a b ψ)

def primitiveBins : Finset (ZMod N) := univ.filter (fun k => k.val.Coprime N)

def conductor (f : Poly (ZMod N)) : Poly (ZMod N) := ∑ k ∈ primitiveBins, number k f

/-- Reading the two degree-one coefficients recovers the relative phase. -/
theorem photonPol_ratio {a b : ZMod N} (hab : a ≠ b) (ψ : Ket Qubit) :
    (photonPol a b ψ).coeff (Finsupp.single b 1) /
      (photonPol a b ψ).coeff (Finsupp.single a 1) = relativePhase ψ := by
  rw [photonPol, coeff_oneParticle, coeff_oneParticle]
  simp [twoBins, Ne.symm hab, relativePhase]

/-- A conductor readout preserves the entire two-bin state if both bins
are primitive. -/
theorem conductor_keeps_two_bins {a b : ZMod N}
    (ha : a ∈ primitiveBins) (hb : b ∈ primitiveBins) (ψ : Ket Qubit) :
    conductor (photonPol a b ψ) = photonPol a b ψ := by
  unfold conductor photonPol
  rw [sector_oneParticle]
  congr 1
  funext k
  by_cases hka : k = a
  · subst k
    simp [ha]
  by_cases hkb : k = b
  · subst k
    simp [hb]
  simp [twoBins, hka, hkb]

/-- With only the first bin primitive, the primitive projector retains its
amplitude and sends the second coefficient to zero. -/
theorem conductor_keeps_first_bin {a b : ZMod N}
    (ha : a ∈ primitiveBins) (hb : b ∉ primitiveBins) (ψ : Ket Qubit) :
    (conductor (photonPol a b ψ)).coeff (Finsupp.single a 1) = ψ.vec 0 ∧
      (conductor (photonPol a b ψ)).coeff (Finsupp.single b 1) = 0 := by
  unfold conductor photonPol
  rw [sector_oneParticle, coeff_oneParticle, coeff_oneParticle]
  simp [ha, hb, twoBins]

/-- If both bins pass the mask, the projected photon retains the Vernier beat. -/
theorem projected_photon_ratio {a b : ZMod N} (hab : a ≠ b)
    (ha : a ∈ primitiveBins) (hb : b ∈ primitiveBins)
    (carrier : ℝ) (q tooth : ℕ) (s : ℝ) :
    let p := conductor (photonPol a b (vernierKet carrier q tooth s))
    p.coeff (Finsupp.single b 1) / p.coeff (Finsupp.single a 1) = beat q tooth s := by
  dsimp only
  rw [conductor_keeps_two_bins ha hb, photonPol_ratio hab, relativePhase_vernierKet]

end Generic

/-- The mask on the combined shell is the conjunction of the two local masks. -/
theorem primitiveBins_split (k : Bin) :
    k ∈ primitiveBins ↔ k.val.Coprime 720 ∧ k.val.Coprime 1001 := by
  simp only [primitiveBins, mem_filter, mem_univ, true_and]
  change k.val.Coprime (720 * 1001) ↔ _
  exact Nat.coprime_mul_iff_right

/-- Two primitive bins preserve phase; bin 7 fails the 1001 mask.
The wheel parameter of the phase formula is independent of these bin labels. -/
theorem bins_720720 :
    (1 : Bin) ∈ primitiveBins ∧ (17 : Bin) ∈ primitiveBins ∧ (7 : Bin) ∉ primitiveBins ∧
      (1 : Bin) ≠ 17 := by
  simp only [primitiveBins_split]
  decide

#print axioms photonPol_ratio
#print axioms conductor_keeps_two_bins
#print axioms projected_photon_ratio
#print axioms conductor_keeps_first_bin
#print axioms bins_720720
#print axioms primitiveBins_split

end
end FVLT.VernierPhoton
