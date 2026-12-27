import Regime47

open Rect43 Finset Shift44 Cube45 FirstDiff46 Regime47 ArithmeticFunction
open scoped Classical

namespace Occ48

noncomputable section

def occCount (Q : Finset ℕ) (t u : ℕ) : ℕ :=
  (sig t u ∩ Q).card

def sumY (A P : Finset ℕ) (L t : ℕ) : ℤ :=
  ∑ u ∈ A.filter (fun u => occCount (P.filter (· ≤ L)) t u = 0), pairWeight t u

def sumZ1 (A P : Finset ℕ) (L t : ℕ) : ℤ :=
  ∑ u ∈ A.filter (fun u => occCount (P.filter (· ≤ L)) t u = 1), pairWeight t u

def sumZ2 (A P : Finset ℕ) (L t : ℕ) : ℤ :=
  ∑ u ∈ A.filter (fun u => 2 ≤ occCount (P.filter (· ≤ L)) t u), pairWeight t u

theorem small_occ_decomp (A P : Finset ℕ) (L t : ℕ) :
    sumY A P L t + sumZ1 A P L t + sumZ2 A P L t = ∑ u ∈ A, pairWeight t u := by
  unfold sumY sumZ1 sumZ2
  set Q := P.filter (· ≤ L)
  have h1 : Disjoint (A.filter (fun u => occCount Q t u = 0)) (A.filter (fun u => occCount Q t u = 1)) := by
    rw [Finset.disjoint_filter]; intro _ _ a b; omega
  have h2 : Disjoint (A.filter (fun u => occCount Q t u = 0) ∪ A.filter (fun u => occCount Q t u = 1))
      (A.filter (fun u => 2 ≤ occCount Q t u)) := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    simp only [mem_union, mem_filter] at hu1 hu2; omega
  rw [← Finset.sum_union h1, ← Finset.sum_union h2]
  congr 1; ext u; simp only [mem_union, mem_filter]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases h0 : occCount Q t u = 0
    · exact Or.inl (Or.inl ⟨h, h0⟩)
    · by_cases h1x : occCount Q t u = 1
      · exact Or.inl (Or.inr ⟨h, h1x⟩)
      · exact Or.inr ⟨h, by omega⟩

theorem add_z1_reduces_iff (y z1 : ℤ) :
    (y + z1)^2 < y^2 ↔ 2 * y * z1 + z1^2 < 0 := by
  constructor <;> intro h <;> nlinarith

theorem y_sq_le_smallClassEnergy (A P : Finset ℕ) (L t : ℕ) :
    (sumY A P L t)^2 ≤ classEnergy A (P.filter (· ≤ L)) t := by
  set Q := P.filter (· ≤ L)
  have heq : A.filter (fun u => occCount Q t u = 0) = A.filter (fun u => sig t u ∩ Q = ∅) := by
    ext u; simp [occCount]
  unfold sumY classEnergy
  rw [heq]
  exact Finset.single_le_sum (f := fun B => (∑ u ∈ A.filter (fun u => sig t u ∩ Q = B), pairWeight t u)^2) (fun _ _ => sq_nonneg _) (Finset.empty_mem_powerset Q)

theorem m0_monochromatic {L g t : ℕ} (hg : 0 < g) (A P B : Finset ℕ)
    (ha : A ⊆ band L g t) (hp : ∀ u ∈ A, sig t u ⊆ P) (hgl : g * L^2 < 8 * L^4) :
    let QS := P.filter (· ≤ L)
    let QM := P.filter (fun p => L < p ∧ g * p^2 < 8 * L^4)
    let A0 := A.filter (fun u => sig t u ∩ QS = B ∧ occCount QM t u = 0)
    (∑ u ∈ A0, pairWeight t u)^2 = (A0.card : ℤ)^2 := by
  intro QS QM A0
  set QSM := P.filter (fun p => g * p^2 < 8 * L^4)
  have hdown : ∀ p ∈ P, ∀ q ∈ QSM, p ≤ q → p ∈ QSM := by
    intro p hpP q hqQ hle
    have hqlt : g * q^2 < 8 * L^4 := (mem_filter.mp hqQ).2
    have : g * p^2 ≤ g * q^2 := Nat.mul_le_mul_left g (Nat.pow_le_pow_left hle 2)
    exact mem_filter.mpr ⟨hpP, lt_of_le_of_lt this hqlt⟩
  have hQSM_eq : ∀ u ∈ A0, sig t u ∩ QSM = B := by
    intro u hu
    have huB : sig t u ∩ QS = B := (mem_filter.mp hu).2.1
    have huM : sig t u ∩ QM = ∅ := Finset.card_eq_zero.mp (mem_filter.mp hu).2.2
    rw [← huB]; ext p; simp only [mem_inter, QSM, QS, mem_filter]
    constructor
    · rintro ⟨hpS, hpP, hlt⟩
      refine ⟨hpS, hpP, ?_⟩
      by_contra hgt
      have hmem : p ∈ sig t u ∩ QM := mem_inter.mpr ⟨hpS, mem_filter.mpr ⟨hpP, by omega, hlt⟩⟩
      rw [huM] at hmem; exact Finset.notMem_empty p hmem
    · rintro ⟨hpS, hpP, hle⟩
      have : g * p^2 ≤ g * L^2 := Nat.mul_le_mul_left g (Nat.pow_le_pow_left hle 2)
      exact ⟨hpS, hpP, lt_of_le_of_lt this hgl⟩
  rw [sq, sq, Finset.sum_mul]
  have hterm : ∀ u ∈ A0, pairWeight t u * ∑ v ∈ A0, pairWeight t v = (A0.card : ℤ) := by
    intro u hu
    rw [Finset.mul_sum]
    have hprod1 : ∀ v ∈ A0, pairWeight t u * pairWeight t v = 1 := by
      intro v hv
      have huA := (mem_filter.mp hu).1
      have hvA := (mem_filter.mp hv).1
      by_cases heq : u = v
      · subst heq
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (ha huA)
        have he := (mem_filter.mp hx).2.2.2.2
        rw [← sq]; simp only [pairWeight, mul_pow, moebius_sq, he.1, he.2.1, ↓reduceIte, one_mul]
      · have hinter : sig t u ∩ QSM = sig t v ∩ QSM := (hQSM_eq u hu).trans (hQSM_eq v hv).symm
        have hnotQ := (inter_eq_iff_firstDiff_not_mem P QSM (ha huA) (ha hvA) heq
          (hp u huA) (hp v hvA) (Finset.filter_subset _ _) hdown).mp hinter
        have hfdP : firstDiff t u v ∈ P := by
          rcases Finset.mem_symmDiff.mp (firstDiff_mem (ha huA) (ha hvA) heq) with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hp u huA h1
          · exact hp v hvA h2
        have hbig : 8 * L^4 ≤ g * (firstDiff t u v)^2 := by
          by_contra hlt; exact hnotQ (mem_filter.mpr ⟨hfdP, by omega⟩)
        exact large_firstDiff_positive hg (ha huA) (ha hvA) heq hbig
    rw [Finset.sum_congr rfl hprod1]; simp
  rw [Finset.sum_congr rfl hterm]; simp

theorem medium_parity_flip {L g t u v : ℕ} (P : Finset ℕ)
    (hu : u ∈ band L g t) (hv : v ∈ band L g t)
    (hPu : sig t u ⊆ P) (hPv : sig t v ⊆ P) (hgl : g * L^2 < 8 * L^4)
    (hsameS : sig t u ∩ P.filter (· ≤ L) = sig t v ∩ P.filter (· ≤ L))
    (huM : occCount (P.filter (fun p => L < p ∧ g * p^2 < 8 * L^4)) t u = 0)
    (hvM : occCount (P.filter (fun p => L < p ∧ g * p^2 < 8 * L^4)) t v = 1)
    (hsameT : occCount (P.filter (fun p => 8 * L^4 ≤ g * p^2)) t u =
              occCount (P.filter (fun p => 8 * L^4 ≤ g * p^2)) t v) :
    pairWeight t u * pairWeight t v = -1 := by
  set QS := P.filter (· ≤ L)
  set QM := P.filter (fun p => L < p ∧ g * p^2 < 8 * L^4)
  set QT := P.filter (fun p => 8 * L^4 ≤ g * p^2)
  have hpart : ∀ w, sig t w ⊆ P →
      (sig t w).card = occCount QS t w + occCount QM t w + occCount QT t w := by
    intro w hPw
    unfold occCount
    have hd1 : Disjoint (sig t w ∩ QS) (sig t w ∩ QM) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [mem_inter, QS, QM, mem_filter] at h1 h2; omega
    have hd2 : Disjoint ((sig t w ∩ QS) ∪ (sig t w ∩ QM)) (sig t w ∩ QT) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [mem_union, mem_inter, QS, QM, QT, mem_filter] at h1 h2
      rcases h1 with ⟨_, _, hle⟩ | ⟨_, _, _, hlt⟩
      · have : g * p^2 ≤ g * L^2 := Nat.mul_le_mul_left g (Nat.pow_le_pow_left hle 2); omega
      · omega
    have hun : (sig t w ∩ QS) ∪ (sig t w ∩ QM) ∪ (sig t w ∩ QT) = sig t w := by
      ext p; simp only [mem_union, mem_inter, QS, QM, QT, mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        have hpP := hPw h
        by_cases hle : p ≤ L
        · exact Or.inl (Or.inl ⟨h, hpP, hle⟩)
        · by_cases hlt : g * p^2 < 8 * L^4
          · exact Or.inl (Or.inr ⟨h, hpP, by omega, hlt⟩)
          · exact Or.inr ⟨h, hpP, by omega⟩
    calc (sig t w).card = ((sig t w ∩ QS) ∪ (sig t w ∩ QM) ∪ (sig t w ∩ QT)).card := congrArg Finset.card hun.symm
      _ = (sig t w ∩ QS).card + (sig t w ∩ QM).card + (sig t w ∩ QT).card := by rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hcu := hpart u hPu
  have hcv := hpart v hPv
  have hcard : (sig t v).card = (sig t u).card + 1 := by
    have hS : occCount QS t u = occCount QS t v := congrArg Finset.card hsameS
    omega
  have hpw : ∀ w ∈ band L g t, pairWeight t w = (-1 : ℤ) ^ (sig t w).card := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    have he := (mem_filter.mp hx).2.2.2.2
    have hsq : Squarefree (x / g * (x / g + t)) := horizontal hw
    have hmul : moebius (x / g * (x / g + t)) = moebius (x / g) * moebius (x / g + t) :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime he.2.2.2.2
    rw [pairWeight, ← hmul, ArithmeticFunction.moebius_apply_of_squarefree hsq]
    congr 1
    have hnd : (x / g * (x / g + t)).primeFactorsList.Nodup :=
      (Nat.squarefree_iff_nodup_primeFactorsList hsq.ne_zero).mp hsq
    change (x / g * (x / g + t)).primeFactorsList.length = (x / g * (x / g + t)).primeFactors.card
    rw [← List.toFinset_card_of_nodup hnd]; rfl
  rw [hpw u hu, hpw v hv, hcard, pow_succ, ← mul_assoc, ← mul_pow]
  norm_num

theorem medium_occ_cascade (m0 m1 m2 m3 : ℤ) :
    (m0 + m1 + m2 + m3)^2 =
      m0^2 + m1^2 + m2^2 + m3^2 +
      2*m0*m1 + 2*m0*m2 + 2*m0*m3 + 2*m1*m2 + 2*m1*m3 + 2*m2*m3 := by
  ring

end
end Occ48
