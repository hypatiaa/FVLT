import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-! Exact clipping of the divisor interval at the dyadic Möbius band. -/

namespace FVLT.SquarefreeBandClip

open Finset
open scoped ArithmeticFunction.Moebius

def band (X : ℕ) : Finset ℕ :=
  (range (X + 1)).filter fun q => X < 2 * q ∧ q.Coprime 6

theorem mem_band {X q : ℕ} :
    q ∈ band X ↔ X < 2 * q ∧ q ≤ X ∧ q.Coprime 6 := by
  simp only [band, mem_filter, mem_range, Nat.lt_succ_iff]
  tauto

theorem band_antichain {X q r : ℕ} (hq : q ∈ band X) (hr : r ∈ band X)
    (hqr : q ∣ r) : q = r := by
  obtain ⟨k, rfl⟩ := hqr
  have hlow := (mem_band.mp hq).1
  have hhigh := (mem_band.mp hr).2.1
  have hpos := (mem_band.mp hr).1
  by_cases hk : k = 1
  · simp [hk]
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hpos
  have h2 : 2 ≤ k := by omega
  have hmul := Nat.mul_le_mul_left q h2
  omega

/-- The multipliers still in the actual band after restriction to a core. -/
def clippedMultipliers (X B m : ℕ) : Finset ℕ :=
  B.divisors.filter fun d => m * d ∈ band X

theorem mem_clippedMultipliers {X B m d : ℕ} :
    d ∈ clippedMultipliers X B m ↔ d ∣ B ∧ B ≠ 0 ∧ m * d ∈ band X := by
  simp only [clippedMultipliers, mem_filter, Nat.mem_divisors]
  tauto

theorem clipped_antichain {X B m d e : ℕ}
    (hd : d ∈ clippedMultipliers X B m) (he : e ∈ clippedMultipliers X B m)
    (hde : d ∣ e) : d = e := by
  have hm : 0 < m := by
    by_contra! hz
    have hm0 : m = 0 := by omega
    have hh := (mem_band.mp (mem_clippedMultipliers.mp hd).2.2).1
    simp [hm0] at hh
  have hmul : m * d ∣ m * e := Nat.mul_dvd_mul_left m hde
  have heq := band_antichain (mem_clippedMultipliers.mp hd).2.2
    (mem_clippedMultipliers.mp he).2.2 hmul
  exact Nat.eq_of_mul_eq_mul_left hm heq

theorem clipped_eq_singleton {X B m : ℕ} (hB : B ≠ 0) (hm : m ∈ band X) :
    clippedMultipliers X B m = {1} := by
  have hOne : 1 ∈ clippedMultipliers X B m :=
    mem_clippedMultipliers.mpr ⟨one_dvd _, hB, by simpa using hm⟩
  ext d
  rw [mem_singleton]
  constructor
  · intro hd
    exact (clipped_antichain hOne hd (one_dvd d)).symm
  · rintro rfl
    exact hOne

def coreIndices (X B : ℕ) : Finset ℕ :=
  (range (X + 1)).filter fun m => 0 < m ∧ m.Coprime (6 * B)

private theorem mem_coreIndices {X B m : ℕ} :
    m ∈ coreIndices X B ↔ m ≤ X ∧ 0 < m ∧ m.Coprime (6 * B) := by
  simp [coreIndices]

/-- The signed sum of the actual band is the sum over its clipped wheel rows. -/
theorem band_core_partition {X B : ℕ} (hB : Squarefree B) :
    ∑ q ∈ band X, μ q =
      ∑ m ∈ coreIndices X B, μ m * ∑ d ∈ clippedMultipliers X B m, μ d := by
  classical
  let s := (band X).filter Squarefree
  let u := (coreIndices X B).filter Squarefree
  let t := u.sigma (clippedMultipliers X B)
  let split : ℕ → Sigma (fun _ : ℕ => ℕ) := fun q => ⟨q / q.gcd B, q.gcd B⟩
  let join : Sigma (fun _ : ℕ => ℕ) → ℕ := fun z => z.1 * z.2
  have hB0 : B ≠ 0 := by
    rintro rfl
    simp at hB
  have hs : (∑ q ∈ s, μ q) = ∑ q ∈ band X, μ q :=
    sum_filter_of_ne fun q _ hq => by
      by_contra hn
      exact hq (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn)
  have hu : (∑ m ∈ u, μ m * ∑ d ∈ clippedMultipliers X B m, μ d) =
      ∑ m ∈ coreIndices X B, μ m * ∑ d ∈ clippedMultipliers X B m, μ d :=
    sum_filter_of_ne fun m _ hm => by
      by_contra hn
      exact hm (by rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn, zero_mul])
  have bij : (∑ q ∈ s, μ q) = ∑ z ∈ t, μ z.1 * μ z.2 := by
    refine sum_bij' (fun q _ => split q) (fun z _ => join z) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hq, hsq⟩ := mem_filter.mp hq
      obtain ⟨hlow, hhigh, hq6⟩ := mem_band.mp hq
      let d := q.gcd B
      let m := q / d
      have hqpos : 0 < q := by omega
      have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hqpos
      have hmd : m * d = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q B)
      have hmc : m.Coprime d ∧ Squarefree m ∧ Squarefree d :=
        Nat.squarefree_mul_iff.mp (by simpa only [hmd] using hsq)
      have hmB : m.Coprime B := by
        have hcd : m.Coprime (B / d) := Nat.coprime_div_gcd_div_gcd hdpos
        rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right q B)]
        exact hcd.mul_right hmc.1
      have hm6 : m.Coprime 6 :=
        (Nat.coprime_mul_iff_left.mp (by simpa only [hmd] using hq6 : (m * d).Coprime 6)).1
      have hprodpos : 0 < m * d := by rwa [hmd]
      have hmpos : 0 < m := Nat.pos_of_mul_pos_right hprodpos
      have hmq : m ≤ q := Nat.div_le_self q d
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_coreIndices.mpr ⟨hmq.trans hhigh, hmpos,
        hm6.mul_right hmB⟩, hmc.2.1⟩, ?_⟩
      refine mem_clippedMultipliers.mpr ⟨Nat.gcd_dvd_right q B, hB0, ?_⟩
      change m * d ∈ band X
      rwa [hmd]
    · intro z hz
      obtain ⟨hm, hd⟩ := mem_sigma.mp hz
      obtain ⟨hm, hmsq⟩ := mem_filter.mp hm
      obtain ⟨hdB, _, hband⟩ := mem_clippedMultipliers.mp hd
      have hmB := (Nat.coprime_mul_iff_right.mp (mem_coreIndices.mp hm).2.2).2
      have hdsq : Squarefree z.2 := by
        have hdiv : B / z.2 * z.2 = B := Nat.div_mul_cancel hdB
        exact (Nat.squarefree_mul_iff.mp (by simpa only [hdiv] using hB :
          Squarefree (B / z.2 * z.2))).2.2
      exact mem_filter.mpr ⟨hband,
        Nat.squarefree_mul_iff.mpr ⟨Nat.Coprime.coprime_dvd_right hdB hmB, hmsq, hdsq⟩⟩
    · intro q _
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left q B)
    · intro z hz
      obtain ⟨hm, hd⟩ := mem_sigma.mp hz
      obtain ⟨hdB, _, hband⟩ := mem_clippedMultipliers.mp hd
      have hmB := (Nat.coprime_mul_iff_right.mp (mem_coreIndices.mp (mem_filter.mp hm).1).2.2).2
      have hdvd : B / z.2 ∣ B := Nat.div_dvd_of_dvd hdB
      have hg : (z.1 * z.2).gcd B = z.2 := by
        calc
          (z.1 * z.2).gcd B = (z.1 * z.2).gcd (B / z.2 * z.2) := by rw [Nat.div_mul_cancel hdB]
          _ = z.1.gcd (B / z.2) * z.2 := Nat.gcd_mul_right _ _ _
          _ = z.2 := by rw [(Nat.Coprime.coprime_dvd_right hdvd hmB).gcd_eq_one, one_mul]
      have hp : 0 < z.1 * z.2 := by have hh := (mem_band.mp hband).1; omega
      have hdpos : 0 < z.2 := Nat.pos_of_mul_pos_left hp
      change (⟨(z.1 * z.2) / (z.1 * z.2).gcd B, (z.1 * z.2).gcd B⟩ :
        Sigma (fun _ : ℕ => ℕ)) = z
      rw [hg, mul_comm z.1 z.2, Nat.mul_div_cancel_left _ hdpos]
    · intro q hq
      have hsquare := (mem_filter.mp hq).2
      have hfactor : q / q.gcd B * q.gcd B = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q B)
      have hc := (Nat.squarefree_mul_iff.mp (by simpa only [hfactor] using hsquare :
        Squarefree (q / q.gcd B * q.gcd B))).1
      change μ q = μ (q / q.gcd B) * μ (q.gcd B)
      rw [← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, hfactor]
  rw [← hs, bij]
  calc
    (∑ z ∈ t, μ z.1 * μ z.2) = ∑ m ∈ u, ∑ d ∈ clippedMultipliers X B m, μ m * μ d :=
      (Finset.sum_sigma' u (clippedMultipliers X B) (fun (m d : ℕ) => μ m * μ d)).symm
    _ = ∑ m ∈ u, μ m * ∑ d ∈ clippedMultipliers X B m, μ d := by simp_rw [mul_sum]
    _ = ∑ m ∈ coreIndices X B, μ m * ∑ d ∈ clippedMultipliers X B m, μ d := hu

#print axioms mem_band
#print axioms band_antichain
#print axioms mem_clippedMultipliers
#print axioms clipped_antichain
#print axioms clipped_eq_singleton
#print axioms band_core_partition

end FVLT.SquarefreeBandClip
