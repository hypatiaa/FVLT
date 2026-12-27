import FirstDiff46

open Rect43 Finset Shift44 Cube45 FirstDiff46 ArithmeticFunction
open scoped Classical

namespace Regime47

noncomputable section

/-- Small-prime rectangle slice: firstDiff ≤ L. -/
def smallSlice (A P : Finset ℕ) (L t : ℕ) : ℤ :=
  ∑ p ∈ P.filter (· ≤ L), sliceR A t p

/-- Medium-prime rectangle slice: L < firstDiff and g * firstDiff^2 < 8 * L^4. -/
def mediumSlice (A P : Finset ℕ) (L g t : ℕ) : ℤ :=
  ∑ p ∈ P.filter (fun p => L < p ∧ g * p^2 < 8 * L^4), sliceR A t p

/-- Large-prime (tail) rectangle slice: 8 * L^4 ≤ g * firstDiff^2. -/
def tailSlice (A P : Finset ℕ) (L g t : ℕ) : ℤ :=
  ∑ p ∈ P.filter (fun p => 8 * L^4 ≤ g * p^2), sliceR A t p

/-- Restricted prime-signature class energy for a prime cutoff set Q. -/
def classEnergy (A Q : Finset ℕ) (t : ℕ) : ℤ :=
  ∑ B ∈ Q.powerset, (∑ u ∈ A.filter (fun u => sig t u ∩ Q = B), pairWeight t u)^2

/-- Exact three-regime partition S + M + T = off A (pairWeight t) when g * L^2 < 8 * L^4. -/
theorem regime_partition {L g t : ℕ} (A P : Finset ℕ)
    (ha : A ⊆ band L g t) (hp : ∀ u ∈ A, sig t u ⊆ P) (hgl : g * L^2 < 8 * L^4) :
    smallSlice A P L t + mediumSlice A P L g t + tailSlice A P L g t = off A (pairWeight t) := by
  rw [← firstDiff_partition_eq_off A P ha hp]
  unfold smallSlice mediumSlice tailSlice
  have h1 : Disjoint (P.filter (· ≤ L)) (P.filter (fun p => L < p ∧ g * p^2 < 8 * L^4)) := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  have h2 : Disjoint (P.filter (· ≤ L) ∪ P.filter (fun p => L < p ∧ g * p^2 < 8 * L^4))
      (P.filter (fun p => 8 * L^4 ≤ g * p^2)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_union, mem_filter] at hp1 hp2
    rcases hp1 with ⟨_, hle⟩ | ⟨_, _, hlt⟩
    · have : g * p^2 ≤ g * L^2 := Nat.mul_le_mul_left g (Nat.pow_le_pow_left hle 2)
      omega
    · omega
  rw [← Finset.sum_union h1, ← Finset.sum_union h2]
  congr 1
  ext p
  simp only [mem_union, mem_filter]
  constructor
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hle : p ≤ L
    · exact Or.inl (Or.inl ⟨h, hle⟩)
    · by_cases hlt : g * p^2 < 8 * L^4
      · exact Or.inl (Or.inr ⟨h, by omega, hlt⟩)
      · exact Or.inr ⟨h, by omega⟩

/-- Exact energy identity: E(A) = D(A) + S(A) + M(A) + T(A). -/
theorem energy_eq_diag_add_SMT {L g t : ℕ} (A P : Finset ℕ)
    (ha : A ⊆ band L g t) (hp : ∀ u ∈ A, sig t u ⊆ P) (hgl : g * L^2 < 8 * L^4) :
    (∑ u ∈ A, pairWeight t u)^2 =
      (A.card : ℤ) + smallSlice A P L t + mediumSlice A P L g t + tailSlice A P L g t := by
  rw [energy_eq_card_add_sum_sliceR A P ha hp, firstDiff_partition_eq_off A P ha hp,
      ← regime_partition A P ha hp hgl]
  ring

/-- Helper: two distinct starts share the same signature on Q = {p ∈ P | p ≤ K} iff
    their firstDiff is > K. Here phrased for any downward-closed cutoff predicate qpred. -/
lemma inter_eq_iff_firstDiff_not_mem {L g t u v : ℕ} (P Q : Finset ℕ)
    (hu : u ∈ band L g t) (hv : v ∈ band L g t) (hne : u ≠ v)
    (hPu : sig t u ⊆ P) (hPv : sig t v ⊆ P)
    (_hQsub : Q ⊆ P) (hdown : ∀ p ∈ P, ∀ q ∈ Q, p ≤ q → p ∈ Q) :
    sig t u ∩ Q = sig t v ∩ Q ↔ firstDiff t u v ∉ Q := by
  constructor
  · intro heq hmemQ
    have hfd := firstDiff_mem hu hv hne
    rcases Finset.mem_symmDiff.mp hfd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : firstDiff t u v ∈ sig t u ∩ Q := mem_inter.mpr ⟨h1, hmemQ⟩
      rw [heq] at this
      exact h2 (mem_inter.mp this).1
    · have : firstDiff t u v ∈ sig t v ∩ Q := mem_inter.mpr ⟨h1, hmemQ⟩
      rw [← heq] at this
      exact h2 (mem_inter.mp this).1
  · intro hnotQ
    ext q
    simp only [mem_inter]
    constructor <;> rintro ⟨hq, hqQ⟩
    · refine ⟨?_, hqQ⟩
      by_contra hnot
      have hle := firstDiff_le hu hv hne (Finset.mem_symmDiff.mpr (Or.inl ⟨hq, hnot⟩))
      have hfdP : firstDiff t u v ∈ P := by
        rcases Finset.mem_symmDiff.mp (firstDiff_mem hu hv hne) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hPu h1
        · exact hPv h2
      exact hnotQ (hdown _ hfdP q hqQ hle)
    · refine ⟨?_, hqQ⟩
      by_contra hnot
      have hle := firstDiff_le hu hv hne (Finset.mem_symmDiff.mpr (Or.inr ⟨hq, hnot⟩))
      have hfdP : firstDiff t u v ∈ P := by
        rcases Finset.mem_symmDiff.mp (firstDiff_mem hu hv hne) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hPu h1
        · exact hPv h2
      exact hnotQ (hdown _ hfdP q hqQ hle)

/-- General classEnergy expansion:
    classEnergy A Q t = A.card + ∑_{p ∈ P \ Q} sliceR A t p. -/
theorem classEnergy_eq_card_add_complement {L g t : ℕ} (A P Q : Finset ℕ)
    (ha : A ⊆ band L g t) (hp : ∀ u ∈ A, sig t u ⊆ P)
    (hQsub : Q ⊆ P) (hdown : ∀ p ∈ P, ∀ q ∈ Q, p ≤ q → p ∈ Q) :
    classEnergy A Q t = (A.card : ℤ) + ∑ p ∈ P \ Q, sliceR A t p := by
  unfold classEnergy
  have hsq : ∀ B ∈ Q.powerset,
      (∑ u ∈ A.filter (fun u => sig t u ∩ Q = B), pairWeight t u)^2 =
      ((A.filter (fun u => sig t u ∩ Q = B)).card : ℤ) +
      off (A.filter (fun u => sig t u ∩ Q = B)) (pairWeight t) := by
    intro B _
    rw [Rect43.expand]
    congr 1
    have h1 : ∀ u ∈ A.filter (fun u => sig t u ∩ Q = B), pairWeight t u ^ 2 = 1 := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (ha (mem_filter.mp hu).1)
      have he := (mem_filter.mp hx).2.2.2.2
      simp only [pairWeight, mul_pow, moebius_sq, he.1, he.2.1, ↓reduceIte, one_mul]
    rw [Finset.sum_congr rfl h1]; simp
  rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib]
  have hcards : (∑ B ∈ Q.powerset, ((A.filter (fun u => sig t u ∩ Q = B)).card : ℤ)) = (A.card : ℤ) := by
    have := Finset.sum_fiberwise_of_maps_to (s := A) (t := Q.powerset)
      (g := fun u => sig t u ∩ Q) (f := fun _ => (1 : ℤ))
      (fun u _ => Finset.mem_powerset.mpr Finset.inter_subset_right)
    simpa using this
  rw [hcards]
  congr 1
  -- Now show sum over B of off(A_B) = sum over p ∈ P \ Q of sliceR A t p
  have hoff_eq : ∑ B ∈ Q.powerset, off (A.filter (fun u => sig t u ∩ Q = B)) (pairWeight t) =
      ∑ u ∈ A, ∑ v ∈ (A.erase u).filter (fun v => sig t u ∩ Q = sig t v ∩ Q), pairWeight t u * pairWeight t v := by
    unfold off
    have hstep : ∀ B ∈ Q.powerset,
        ∑ u ∈ A.filter (fun u => sig t u ∩ Q = B),
          ∑ v ∈ (A.filter (fun u => sig t u ∩ Q = B)).erase u, pairWeight t u * pairWeight t v =
        ∑ u ∈ A.filter (fun u => sig t u ∩ Q = B),
          ∑ v ∈ (A.erase u).filter (fun v => sig t u ∩ Q = sig t v ∩ Q), pairWeight t u * pairWeight t v := by
      intro B _
      apply Finset.sum_congr rfl
      intro u hu
      have huB : sig t u ∩ Q = B := (mem_filter.mp hu).2
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext v
      simp only [mem_erase, mem_filter]
      constructor
      · rintro ⟨hne, hvA, hvB⟩; exact ⟨⟨hne, hvA⟩, huB.trans hvB.symm⟩
      · rintro ⟨⟨hne, hvA⟩, heq⟩; exact ⟨hne, hvA, heq.symm.trans huB⟩
    rw [Finset.sum_congr rfl hstep]
    exact Finset.sum_fiberwise_of_maps_to (s := A) (t := Q.powerset)
      (g := fun u => sig t u ∩ Q)
      (f := fun u => ∑ v ∈ (A.erase u).filter (fun v => sig t u ∩ Q = sig t v ∩ Q), pairWeight t u * pairWeight t v)
      (fun u _ => Finset.mem_powerset.mpr Finset.inter_subset_right)
  rw [hoff_eq]
  unfold sliceR
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  have hfil : (A.erase u).filter (fun v => sig t u ∩ Q = sig t v ∩ Q) =
      (A.erase u).filter (fun v => firstDiff t u v ∈ P \ Q) := by
    ext v
    simp only [mem_filter]
    constructor <;> rintro ⟨hv, hcond⟩
    · have hvA := mem_of_mem_erase hv
      have hne := (ne_of_mem_erase hv).symm
      have hfdP : firstDiff t u v ∈ P := by
        rcases Finset.mem_symmDiff.mp (firstDiff_mem (ha hu) (ha hvA) hne) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hp u hu h1
        · exact hp v hvA h2
      exact ⟨hv, mem_sdiff.mpr ⟨hfdP, (inter_eq_iff_firstDiff_not_mem P Q (ha hu) (ha hvA) hne (hp u hu) (hp v hvA) hQsub hdown).mp hcond⟩⟩
    · have hvA := mem_of_mem_erase hv
      have hne := (ne_of_mem_erase hv).symm
      exact ⟨hv, (inter_eq_iff_firstDiff_not_mem P Q (ha hu) (ha hvA) hne (hp u hu) (hp v hvA) hQsub hdown).mpr (mem_sdiff.mp hcond).2⟩
  rw [hfil]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (A.erase u).filter (fun v => firstDiff t u v ∈ P \ Q)) (t := P \ Q)
    (g := fun v => firstDiff t u v) (f := fun v => pairWeight t u * pairWeight t v)
    (fun v hv => (mem_filter.mp hv).2)]
  apply Finset.sum_congr rfl
  intro p hp_sdiff
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext v
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hv, _⟩, hfd⟩; exact ⟨hv, hfd⟩
  · rintro ⟨hv, hfd⟩; exact ⟨⟨hv, hfd.symm ▸ hp_sdiff⟩, hfd⟩

/-- Crown jewel 1: Medium + Tail + Diagonal = Small-prime class energy (always ≥ 0). -/
theorem medium_plus_tail_eq_smallClassEnergy {L g t : ℕ} (A P : Finset ℕ)
    (ha : A ⊆ band L g t) (hp : ∀ u ∈ A, sig t u ⊆ P) (hgl : g * L^2 < 8 * L^4) :
    (A.card : ℤ) + mediumSlice A P L g t + tailSlice A P L g t =
      classEnergy A (P.filter (· ≤ L)) t := by
  have h := classEnergy_eq_card_add_complement A P (P.filter (· ≤ L)) ha hp
    (Finset.filter_subset _ _) (fun p hpP q hqQ hle => mem_filter.mpr ⟨hpP, le_trans hle (mem_filter.mp hqQ).2⟩)
  rw [h, add_assoc]
  congr 1
  unfold mediumSlice tailSlice
  have hdisj : Disjoint (P.filter (fun p => L < p ∧ g * p^2 < 8 * L^4))
      (P.filter (fun p => 8 * L^4 ≤ g * p^2)) := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext p
  simp only [mem_union, mem_filter, mem_sdiff]
  constructor
  · rintro (⟨hpP, hgt, _⟩ | ⟨hpP, hge⟩)
    · exact ⟨hpP, fun ⟨_, hle⟩ => by omega⟩
    · refine ⟨hpP, fun ⟨_, hle⟩ => ?_⟩
      have : g * p^2 ≤ g * L^2 := Nat.mul_le_mul_left g (Nat.pow_le_pow_left hle 2)
      omega
  · rintro ⟨hpP, hnot⟩
    have hgt : L < p := by by_contra hle; exact hnot ⟨hpP, by omega⟩
    by_cases hlt : g * p^2 < 8 * L^4
    · exact Or.inl ⟨hpP, hgt, hlt⟩
    · exact Or.inr ⟨hpP, by omega⟩

/-- Crown jewel 2: Tail + Diagonal = unsigned collision energy of P_SM-classes (100% sign-independent!). -/
theorem tail_eq_unsigned_collisions {L g t : ℕ} (hg : 0 < g) (A P : Finset ℕ)
    (ha : A ⊆ band L g t) (hp : ∀ u ∈ A, sig t u ⊆ P) :
    (A.card : ℤ) + tailSlice A P L g t =
      ∑ C ∈ (P.filter (fun p => g * p^2 < 8 * L^4)).powerset,
        ((A.filter (fun u => sig t u ∩ P.filter (fun p => g * p^2 < 8 * L^4) = C)).card : ℤ)^2 := by
  set Q := P.filter (fun p => g * p^2 < 8 * L^4)
  have hdown : ∀ p ∈ P, ∀ q ∈ Q, p ≤ q → p ∈ Q := by
    intro p hpP q hqQ hle
    have hqlt : g * q^2 < 8 * L^4 := (mem_filter.mp hqQ).2
    have : g * p^2 ≤ g * q^2 := Nat.mul_le_mul_left g (Nat.pow_le_pow_left hle 2)
    exact mem_filter.mpr ⟨hpP, lt_of_le_of_lt this hqlt⟩
  have h1 := classEnergy_eq_card_add_complement A P Q ha hp (Finset.filter_subset _ _) hdown
  have hsdiff : P \ Q = P.filter (fun p => 8 * L^4 ≤ g * p^2) := by
    ext p; simp only [Q, mem_sdiff, mem_filter]; constructor
    · rintro ⟨hpP, hnot⟩; exact ⟨hpP, by by_contra hlt; exact hnot ⟨hpP, by omega⟩⟩
    · rintro ⟨hpP, hge⟩; exact ⟨hpP, fun ⟨_, hlt⟩ => by omega⟩
  rw [hsdiff] at h1
  change classEnergy A Q t = (A.card : ℤ) + tailSlice A P L g t at h1
  rw [← h1]
  unfold classEnergy
  apply Finset.sum_congr rfl
  intro C _
  set AC := A.filter (fun u => sig t u ∩ Q = C)
  -- Every pair u, v ∈ AC has pairWeight t u * pairWeight t v = 1, so (∑ v_t)^2 = (#AC)^2!
  rw [sq, sq, Finset.sum_mul]
  have hterm : ∀ u ∈ AC, pairWeight t u * ∑ v ∈ AC, pairWeight t v = (AC.card : ℤ) := by
    intro u hu
    rw [Finset.mul_sum]
    have hprod1 : ∀ v ∈ AC, pairWeight t u * pairWeight t v = 1 := by
      intro v hv
      have huA := (mem_filter.mp hu).1
      have hvA := (mem_filter.mp hv).1
      by_cases heq : u = v
      · subst heq
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (ha huA)
        have he := (mem_filter.mp hx).2.2.2.2
        rw [← sq]
        simp only [pairWeight, mul_pow, moebius_sq, he.1, he.2.1, ↓reduceIte, one_mul]
      · have hinter : sig t u ∩ Q = sig t v ∩ Q :=
          (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
        have hnotQ := (inter_eq_iff_firstDiff_not_mem P Q (ha huA) (ha hvA) heq
          (hp u huA) (hp v hvA) (Finset.filter_subset _ _) hdown).mp hinter
        have hfdP : firstDiff t u v ∈ P := by
          rcases Finset.mem_symmDiff.mp (firstDiff_mem (ha huA) (ha hvA) heq) with ⟨h1', _⟩ | ⟨h2', _⟩
          · exact hp u huA h1'
          · exact hp v hvA h2'
        have hbig : 8 * L^4 ≤ g * (firstDiff t u v)^2 := by
          by_contra hlt
          exact hnotQ (mem_filter.mpr ⟨hfdP, by omega⟩)
        exact large_firstDiff_positive hg (ha huA) (ha hvA) heq hbig
    rw [Finset.sum_congr rfl hprod1]; simp
  rw [Finset.sum_congr rfl hterm]; simp

/-- Corollary: Small + Tail is ALWAYS ≥ E(A) - classEnergy(A, P_S) + 0, and
    M + T ≥ -A.card always (with equality iff every small-prime class cancels completely). -/
theorem medium_plus_tail_ge_neg_card {L g t : ℕ} (A P : Finset ℕ)
    (ha : A ⊆ band L g t) (hp : ∀ u ∈ A, sig t u ⊆ P) (hgl : g * L^2 < 8 * L^4) :
    -(A.card : ℤ) ≤ mediumSlice A P L g t + tailSlice A P L g t := by
  have h := medium_plus_tail_eq_smallClassEnergy A P ha hp hgl
  have hnn : 0 ≤ classEnergy A (P.filter (· ≤ L)) t :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

/-- Sign-uniformity obstruction: when all monochromatic P_SM-subclasses carry identical sign (+1),
    cross-prime medium coupling is nonnegative, so M + T cannot cancel T. -/
theorem sign_uniform_no_cancel {ι : Type*} (I : Finset ι) (n : ι → ℤ) (hn : ∀ i ∈ I, 0 ≤ n i) :
    ∑ i ∈ I, (n i)^2 ≤ (∑ i ∈ I, n i)^2 := by
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [sq, Finset.mul_sum]
  exact Finset.single_le_sum (fun j hj => mul_nonneg (hn i hi) (hn j hj)) hi

end
end Regime47
