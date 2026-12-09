/-
  VernierCouplingBridge.lean — Lean 4.35.0 formalization of the written
  analytic-combinatorial proofs in `evidence/vernier-coupling/REPORT.md`, wired
  into `Ratioque.CrystalBridge`, `ThreeToothVernierBridge`, and
  `VernierPairingDirac`:

  1. Left-flank Farey determinant `vernier_leftFlank_det` and the binomial
     Vernier kernel `vernierKernel H i j`.
  2. Monotone uncrossing (`exists_monotone_of_radiusMatching`), greedy optimality
     (`greedyMatch_eq_maxRadiusMatching`), constructive Hall deficiency witness
     (`exists_hall_witness`), and the exact surplus formula
     `U = |P - N| + 2 * max_{S ⊆ T} (|S| - |N_H(S)|)`.
  3. Total positivity of the 1-step bidiagonal matrix `stepMat` via a self-contained
     Cauchy-Binet identity (`cauchyBinet_int`) and exact minor positivity
     (`stepMat_pow_minor_pos_iff`, `vernierKernel_minor_pos_iff`), proving
     `(vernierIdxMatrix ℂ H I J).rank = maxRadiusMatching H I J` and linking
     `diracMatrix (vernierMatrix ...)` kernel dimension directly to `U` and Hall.
  4. Partition-and-offset-averaged short-interval block bound (`REPORT.md` Eq. 59)
     and conditional `RiemannHypothesis` wiring.

  All results are unconditional (zero RH, GRH, or ERH assumptions).
  Prepared for `saphir` (Vision seat).
-/

import VernierPairingDirac

noncomputable section

namespace Ratioque.VernierCoupling

open Complex Filter Asymptotics Finset Matrix

/-! ### 1. Left-Flank Farey Determinant & Binomial Vernier Kernel -/

/-- Left-flank numerator `a_q = (q - 1) / 2` for an odd denominator `q`. -/
def leftFlankNumerator (q : ℕ) : ℕ := (q - 1) / 2

theorem leftFlankNumerator_two_mul_add_one {q : ℕ} (hq : Odd q) :
    2 * leftFlankNumerator q + 1 = q := by
  rcases hq with ⟨k, rfl⟩
  simp [leftFlankNumerator]

/-- Exact Farey cross-determinant of the left-flank fractions `(a_q/q, a_r/r)`. -/
theorem vernier_leftFlank_det {q r : ℕ} (hq : Odd q) (hr : Odd r) :
    (leftFlankNumerator q : ℤ) * (r : ℤ) - (leftFlankNumerator r : ℤ) * (q : ℤ) =
      (leftFlankNumerator q : ℤ) - (leftFlankNumerator r : ℤ) := by
  have hq' := leftFlankNumerator_two_mul_add_one hq
  have hr' := leftFlankNumerator_two_mul_add_one hr
  have hqZ : (q : ℤ) = 2 * (leftFlankNumerator q : ℤ) + 1 := by exact_mod_cast hq'.symm
  have hrZ : (r : ℤ) = 2 * (leftFlankNumerator r : ℤ) + 1 := by exact_mod_cast hr'.symm
  rw [hqZ, hrZ]
  ring

theorem vernier_leftFlank_abs_det {q r : ℕ} (hq : Odd q) (hr : Odd r) :
    2 * Int.natAbs ((leftFlankNumerator q : ℤ) * (r : ℤ) - (leftFlankNumerator r : ℤ) * (q : ℤ)) =
      Int.natAbs ((q : ℤ) - (r : ℤ)) := by
  rw [vernier_leftFlank_det hq hr]
  have hq' := leftFlankNumerator_two_mul_add_one hq
  have hr' := leftFlankNumerator_two_mul_add_one hr
  have hqZ : (q : ℤ) = 2 * (leftFlankNumerator q : ℤ) + 1 := by exact_mod_cast hq'.symm
  have hrZ : (r : ℤ) = 2 * (leftFlankNumerator r : ℤ) + 1 := by exact_mod_cast hr'.symm
  rw [hqZ, hrZ]
  have hdiff :
      (2 * (leftFlankNumerator q : ℤ) + 1) - (2 * (leftFlankNumerator r : ℤ) + 1) =
        2 * ((leftFlankNumerator q : ℤ) - (leftFlankNumerator r : ℤ)) := by ring
  rw [hdiff, Int.natAbs_mul]
  simp

/-- Binomial Vernier path-counting kernel `K_H(i, j) = choose(2H, H + j - i)` when `|i - j| ≤ H`. -/
def vernierKernel (H i j : ℕ) : ℤ :=
  if Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ H then (Nat.choose (2 * H) (H + j - i) : ℤ) else 0

theorem vernierKernel_nonneg (H i j : ℕ) : 0 ≤ vernierKernel H i j := by
  unfold vernierKernel
  split_ifs <;> simp

theorem vernierKernel_pos_iff (H i j : ℕ) :
    0 < vernierKernel H i j ↔ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ H := by
  unfold vernierKernel
  split_ifs with h
  · have hle : H + j - i ≤ 2 * H := by omega
    simp only [h, iff_true]
    exact_mod_cast Nat.choose_pos hle
  · simp [h]

theorem vernierKernel_ne_zero_iff (H i j : ℕ) :
    vernierKernel H i j ≠ 0 ↔ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ H := by
  rw [← vernierKernel_pos_iff]
  have h0 := vernierKernel_nonneg H i j
  omega

/-- Index-level Vernier binomial matrix on finsets `I, J ⊆ ℕ`. -/
def vernierIdxMatrix (R : Type*) [Ring R] (H : ℕ) (I J : Finset ℕ) : Matrix I J R :=
  Matrix.of fun i j => (vernierKernel H i.1 j.1 : R)

/-- Band-level Vernier binomial matrix on denominator subsets `P, N` via `q ↦ q / 2`. -/
def vernierBandMatrix (H : ℕ) (P N : Finset ℕ) : Matrix P N ℂ :=
  Matrix.of fun p n => (vernierKernel H (p.1 / 2) (n.1 / 2) : ℂ)

/-! ### 2. 1D Radius-`H` Matchings, Monotone Uncrossing, Greedy Optimality & Hall Witness -/

/-- A bipartite matching `M ⊆ I × J` in which every edge `(i, j)` satisfies `|i - j| ≤ H`. -/
def IsRadiusMatching (H : ℕ) (I J : Finset ℕ) (M : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ M, e.1 ∈ I ∧ e.2 ∈ J ∧ Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) ≤ H) ∧
    (M : Set (ℕ × ℕ)).InjOn Prod.fst ∧ (M : Set (ℕ × ℕ)).InjOn Prod.snd

/-- Existence of a monotone (non-crossing) radius-`H` matching of cardinality `k` inside `I × J`. -/
def IsMonotoneRadiusMatching (H : ℕ) (I J : Finset ℕ) (k : ℕ) : Prop :=
  ∃ (p : Fin k ↪o ℕ) (n : Fin k ↪o ℕ),
    (∀ t, p t ∈ I) ∧ (∀ t, n t ∈ J) ∧ (∀ t, Int.natAbs ((p t : ℤ) - (n t : ℤ)) ≤ H)

theorem radiusMatching_card_le_left {H : ℕ} {I J : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsRadiusMatching H I J M) : M.card ≤ I.card := by
  calc
    M.card = (M.image Prod.fst).card := (Finset.card_image_of_injOn hM.2.1).symm
    _ ≤ I.card := Finset.card_le_card fun i hi => by
      rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩
      exact (hM.1 e he).1

theorem radiusMatching_card_le_right {H : ℕ} {I J : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsRadiusMatching H I J M) : M.card ≤ J.card := by
  calc
    M.card = (M.image Prod.snd).card := (Finset.card_image_of_injOn hM.2.2).symm
    _ ≤ J.card := Finset.card_le_card fun j hj => by
      rcases Finset.mem_image.mp hj with ⟨e, he, rfl⟩
      exact (hM.1 e he).2.1

/-- Maximum cardinality of a radius-`H` matching between `I` and `J`. -/
def maxRadiusMatching (H : ℕ) (I J : Finset ℕ) : ℕ :=
  sSup {k : ℕ | ∃ M : Finset (ℕ × ℕ), IsRadiusMatching H I J M ∧ M.card = k}

theorem le_maxRadiusMatching {H : ℕ} {I J : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsRadiusMatching H I J M) : M.card ≤ maxRadiusMatching H I J := by
  apply le_csSup
  · refine ⟨I.card, ?_⟩
    rintro k ⟨M', hM', rfl⟩
    exact radiusMatching_card_le_left hM'
  · exact ⟨M, hM, rfl⟩

theorem exists_maxRadiusMatching (H : ℕ) (I J : Finset ℕ) :
    ∃ M : Finset (ℕ × ℕ), IsRadiusMatching H I J M ∧ M.card = maxRadiusMatching H I J := by
  have hne : ({k : ℕ | ∃ M : Finset (ℕ × ℕ), IsRadiusMatching H I J M ∧ M.card = k}).Nonempty := by
    refine ⟨0, ∅, ?_, rfl⟩
    exact ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hbdd : BddAbove {k : ℕ | ∃ M : Finset (ℕ × ℕ), IsRadiusMatching H I J M ∧ M.card = k} := by
    refine ⟨I.card, ?_⟩
    rintro k ⟨M', hM', rfl⟩
    exact radiusMatching_card_le_left hM'
  exact Nat.sSup_mem hne hbdd

theorem isRadiusMatching_of_monotone {H : ℕ} {I J : Finset ℕ} {k : ℕ}
    (hm : IsMonotoneRadiusMatching H I J k) :
    ∃ M : Finset (ℕ × ℕ), IsRadiusMatching H I J M ∧ M.card = k := by
  rcases hm with ⟨p, n, hpI, hnJ, hdist⟩
  refine ⟨Finset.univ.image (fun t : Fin k => (p t, n t)), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
      exact ⟨hpI t, hnJ t, hdist t⟩
    · intro e₁ he₁ e₂ he₂ heq
      rcases Finset.mem_image.mp he₁ with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨t₂, _, rfl⟩
      have ht : t₁ = t₂ := p.injective heq
      subst ht; rfl
    · intro e₁ he₁ e₂ he₂ heq
      rcases Finset.mem_image.mp he₁ with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨t₂, _, rfl⟩
      have ht : t₁ = t₂ := n.injective heq
      subst ht; rfl
  · rw [Finset.card_image_of_injective _ (fun t₁ t₂ h => p.injective (congrArg Prod.fst h)),
      Finset.card_fin]

private lemma dist_swap_uncross {H a a' b b' : ℕ}
    (ha : a ≤ a') (hb : b' < b)
    (h1 : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ H)
    (h2 : Int.natAbs ((a' : ℤ) - (b' : ℤ)) ≤ H) :
    Int.natAbs ((a : ℤ) - (b' : ℤ)) ≤ H ∧ Int.natAbs ((a' : ℤ) - (b : ℤ)) ≤ H := by
  omega

/-- Inversion count of a function `f : Fin k → ℕ`. -/
private def invCount {k : ℕ} (f : Fin k → ℕ) : ℕ :=
  (Finset.univ.filter fun xy : Fin k × Fin k => xy.1 < xy.2 ∧ f xy.2 < f xy.1).card

private lemma exists_adj_inv_of_not_mono {k : ℕ} {f : Fin k → ℕ} (hf : Function.Injective f)
    (hnot : ¬ StrictMono f) :
    ∃ (i : Fin k) (hi : i.1 + 1 < k), f ⟨i.1 + 1, hi⟩ < f i := by
  by_contra hall
  push Not at hall
  have hmono : ∀ ⦃i j : Fin k⦄, i < j → f i < f j := by
    intro i j hij
    have hlt : ∀ m : ℕ, ∀ (hi : i.1 + m < k), 0 < m → f i < f ⟨i.1 + m, hi⟩ := by
      intro m
      induction m with
      | zero => intro _ hz; exact absurd hz (by omega)
      | succ d ih =>
        intro hi _
        rcases eq_or_ne d 0 with rfl | hd
        · have hle := hall i hi
          exact lt_of_le_of_ne hle fun heq => by
            have hval := congrArg Fin.val (hf heq.symm)
            dsimp at hval
            omega
        · have hi' : i.1 + d < k := by omega
          have h1 := ih hi' (by omega)
          have hle := hall ⟨i.1 + d, hi'⟩ (by dsimp; omega)
          have h2 : f ⟨i.1 + d, hi'⟩ < f ⟨i.1 + (d + 1), hi⟩ :=
            lt_of_le_of_ne hle fun heq => by
              have hval := congrArg Fin.val (hf heq.symm)
              dsimp at hval
              omega
          exact h1.trans h2
    have hm : 0 < j.1 - i.1 := by omega
    have hj : i.1 + (j.1 - i.1) < k := by omega
    have hres := hlt (j.1 - i.1) hj hm
    have hfin : (⟨i.1 + (j.1 - i.1), hj⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
    rwa [hfin] at hres
  exact hnot hmono

private lemma invCount_swap_adj_lt {k : ℕ} {f : Fin k → ℕ}
    (i : Fin k) (hi : i.1 + 1 < k) (hinv : f ⟨i.1 + 1, hi⟩ < f i) :
    invCount (f ∘ Equiv.swap i ⟨i.1 + 1, hi⟩) < invCount f := by
  let j : Fin k := ⟨i.1 + 1, hi⟩
  let s := Equiv.swap i j
  let A := Finset.univ.filter fun xy : Fin k × Fin k => xy.1 < xy.2 ∧ f (s xy.2) < f (s xy.1)
  let B := Finset.univ.filter fun xy : Fin k × Fin k => xy.1 < xy.2 ∧ f xy.2 < f xy.1
  have hij : i < j := Fin.mk_lt_mk.mpr (by omega)
  have map_lt : ∀ {u v : Fin k}, u < v → (u, v) ≠ (i, j) → s u < s v := by
    intro u v huv hne
    have hs_i : s i = j := Equiv.swap_apply_left i j
    have hs_j : s j = i := Equiv.swap_apply_right i j
    by_cases hu : u = i
    · subst u
      have hv_ne_j : v ≠ j := fun h => hne (Prod.ext rfl h)
      have hv_gt_j : j < v := Fin.lt_def.mpr (by
        have h1 : i.1 < v.1 := huv
        have h2 : v.1 ≠ j.1 := fun h => hv_ne_j (Fin.ext h)
        dsimp [j] at *; omega)
      rw [hs_i, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_gt huv) hv_ne_j]
      exact hv_gt_j
    · by_cases hv : v = j
      · subst v
        have hu_ne_i : u ≠ i := hu
        have hu_lt_i : u < i := Fin.lt_def.mpr (by
          have h1 : u.1 < j.1 := huv
          have h2 : u.1 ≠ i.1 := fun h => hu_ne_i (Fin.ext h)
          dsimp [j] at *; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hu_ne_i (Fin.ne_of_lt huv), hs_j]
        exact hu_lt_i
      · by_cases hu_j : u = j
        · subst u
          have hv_gt_j : j < v := huv
          rw [hs_j, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_gt (hij.trans hv_gt_j)) hv]
          exact hij.trans hv_gt_j
        · by_cases hv_i : v = i
          · subst v
            rw [Equiv.swap_apply_of_ne_of_ne hu hu_j, hs_i]
            exact huv.trans hij
          · rw [Equiv.swap_apply_of_ne_of_ne hu hu_j, Equiv.swap_apply_of_ne_of_ne hv_i hv]
            exact huv
  have hinj : (A.image (fun xy : Fin k × Fin k => (s xy.1, s xy.2))) ⊂ B := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hinv⟩, ?_⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨⟨u, v⟩, huvA, heq⟩
      have hu_lt : u < v := (Finset.mem_filter.mp huvA).2.1
      have hsv : s u = i := congrArg Prod.fst heq
      have hsu : s v = j := congrArg Prod.snd heq
      have hu_eq : u = j := s.injective (by simpa [s] using hsv.trans (Equiv.swap_apply_right i j).symm)
      have hv_eq : v = i := s.injective (by simpa [s] using hsu.trans (Equiv.swap_apply_left i j).symm)
      have hji : j < i := by rw [← hu_eq, ← hv_eq]; exact hu_lt
      exact (lt_asymm hij hji).elim
    · intro xy hxy
      rcases Finset.mem_image.mp hxy with ⟨⟨u, v⟩, huvA, rfl⟩
      obtain ⟨_, huv_lt, hf_lt⟩ := Finset.mem_filter.mp huvA
      have hne_ji : (u, v) ≠ (i, j) := by
        intro heq
        have heq1 : u = i := congrArg Prod.fst heq
        have heq2 : v = j := congrArg Prod.snd heq
        have hbad : f j < f i := hinv
        have hbad2 : f (s j) < f (s i) := by
          rw [← heq1, ← heq2]
          exact hf_lt
        simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right] at hbad2
        exact (lt_asymm hbad hbad2).elim
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_lt huv_lt hne_ji, hf_lt⟩
  have hcard_img : (A.image (fun xy : Fin k × Fin k => (s xy.1, s xy.2))).card = A.card := by
    refine Finset.card_image_of_injective _ fun x y heq => ?_
    exact Prod.ext (s.injective (congrArg Prod.fst heq)) (s.injective (congrArg Prod.snd heq))
  calc
    invCount (f ∘ s) = A.card := rfl
    _ = (A.image (fun xy : Fin k × Fin k => (s xy.1, s xy.2))).card := hcard_img.symm
    _ < B.card := Finset.card_lt_card hinj

/-- Any valid radius-`H` matching `M` uncrosses into a monotone matching of the same size. -/
theorem exists_monotone_of_radiusMatching {H : ℕ} {I J : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsRadiusMatching H I J M) :
    IsMonotoneRadiusMatching H I J M.card := by
  let S₁ := M.image Prod.fst
  have hS₁ : S₁.card = M.card := Finset.card_image_of_injOn hM.2.1
  let p : Fin M.card ↪o ℕ := S₁.orderEmbOfFin hS₁
  have hp_mem : ∀ t : Fin M.card, p t ∈ S₁ := fun t => S₁.orderEmbOfFin_mem hS₁ t
  have hex_e : ∀ t : Fin M.card, ∃ b : ℕ, (p t, b) ∈ M := fun t => by
    rcases Finset.mem_image.mp (hp_mem t) with ⟨e, he, hfst⟩
    exact ⟨e.2, by rcases e with ⟨a, b⟩; dsimp at hfst; subst hfst; exact he⟩
  choose n₀ hn₀ using hex_e
  have hn₀_inj : Function.Injective n₀ := by
    intro t₁ t₂ heq
    have h1 := hn₀ t₁
    have h2 := hn₀ t₂
    have he := hM.2.2 h1 h2 heq
    exact p.injective (congrArg Prod.fst he)
  let valid : Finset (Equiv.Perm (Fin M.card)) :=
    Finset.univ.filter fun σ => ∀ t : Fin M.card, Int.natAbs ((p t : ℤ) - (n₀ (σ t) : ℤ)) ≤ H
  have h1_mem : (1 : Equiv.Perm (Fin M.card)) ∈ valid := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun t => (hM.1 (p t, n₀ t) (hn₀ t)).2.2⟩
  obtain ⟨σ, hσ_mem, hσ_min⟩ := valid.exists_min_image (fun τ => invCount (n₀ ∘ τ)) ⟨1, h1_mem⟩
  have hσ_dist : ∀ t, Int.natAbs ((p t : ℤ) - (n₀ (σ t) : ℤ)) ≤ H :=
    (Finset.mem_filter.mp hσ_mem).2
  have hmono_n : StrictMono (n₀ ∘ σ) := by
    by_contra hnot
    obtain ⟨i, hi, hinv⟩ := exists_adj_inv_of_not_mono (hn₀_inj.comp σ.injective) hnot
    let j : Fin M.card := ⟨i.1 + 1, hi⟩
    let τ : Equiv.Perm (Fin M.card) := σ * Equiv.swap i j
    have hswap : ∀ t, (n₀ ∘ τ) t = (n₀ ∘ σ) (Equiv.swap i j t) := fun _ => rfl
    have hτ_dist : ∀ t, Int.natAbs ((p t : ℤ) - (n₀ (τ t) : ℤ)) ≤ H := by
      intro t
      have hij : p i ≤ p j := (p.strictMono (Fin.mk_lt_mk.mpr (by omega))).le
      obtain ⟨hA, hB⟩ := dist_swap_uncross hij hinv (hσ_dist i) (hσ_dist j)
      by_cases hti : t = i
      · subst hti; simpa [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left] using hA
      · by_cases htj : t = j
        · subst htj; simpa [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right] using hB
        · simpa [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hti htj] using hσ_dist t
    have hτ_mem : τ ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_dist⟩
    have hlt := invCount_swap_adj_lt (f := n₀ ∘ σ) i hi hinv
    have heq_f : n₀ ∘ τ = (n₀ ∘ σ) ∘ Equiv.swap i j := by
      ext t; exact hswap t
    rw [← heq_f] at hlt
    exact absurd hlt (not_lt_of_ge (hσ_min τ hτ_mem))
  refine ⟨p, ⟨⟨n₀ ∘ σ, hmono_n.injective⟩, hmono_n.le_iff_le⟩, ?_, ?_, hσ_dist⟩
  · intro t; exact (hM.1 (p t, n₀ t) (hn₀ t)).1
  · intro t; exact (hM.1 (p (σ t), n₀ (σ t)) (hn₀ (σ t))).2.1

/-- Radius-`H` neighborhood of a subset `S` inside `J`. -/
def radiusNbr (H : ℕ) (J S : Finset ℕ) : Finset ℕ :=
  J.filter fun j => ∃ i ∈ S, Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ H

/-- Weak duality: every matching leaves at least `|S| - |N_H(S)|` unmatched elements in `I`. -/
theorem radiusMatching_sub_card_le {H : ℕ} {I J S : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hS : S ⊆ I) (hM : IsRadiusMatching H I J M) :
    (S.card : ℤ) - ((radiusNbr H J S).card : ℤ) ≤ (I.card : ℤ) - (M.card : ℤ) := by
  let M_S := M.filter fun e => e.1 ∈ S
  let M_rem := M.filter fun e => e.1 ∉ S
  have hpart : M_S.card + M_rem.card = M.card :=
    Finset.card_filter_add_card_filter_not (fun e : ℕ × ℕ => e.1 ∈ S) (s := M)
  have h1 : M_S.card ≤ (radiusNbr H J S).card := by
    calc
      M_S.card = (M_S.image Prod.snd).card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro e₁ he₁ e₂ he₂ heq
        exact hM.2.2 (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 heq
      _ ≤ (radiusNbr H J S).card := Finset.card_le_card fun j hj => by
        rcases Finset.mem_image.mp hj with ⟨e, he, rfl⟩
        rw [Finset.mem_filter] at he
        exact Finset.mem_filter.mpr ⟨(hM.1 e he.1).2.1, e.1, he.2, (hM.1 e he.1).2.2⟩
  have h2 : M_rem.card ≤ (I \ S).card := by
    calc
      M_rem.card = (M_rem.image Prod.fst).card := by
        refine (Finset.card_image_of_injOn ?_).symm
        intro e₁ he₁ e₂ he₂ heq
        exact hM.2.1 (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1 heq
      _ ≤ (I \ S).card := Finset.card_le_card fun i hi => by
        rcases Finset.mem_image.mp hi with ⟨e, he, rfl⟩
        rw [Finset.mem_filter] at he
        exact Finset.mem_sdiff.mpr ⟨(hM.1 e he.1).1, he.2⟩
  have hIS : (I \ S).card + S.card = I.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS]
    have := Finset.card_le_card hS
    omega
  omega

/-- Chronological 1D two-pointer greedy matching on sorted lists. -/
def greedyMatch (H : ℕ) : List ℕ → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | _, [] => []
  | p :: ps, n :: ns =>
    if Int.natAbs ((p : ℤ) - (n : ℤ)) ≤ H then
      (p, n) :: greedyMatch H ps ns
    else if p < n then
      greedyMatch H ps (n :: ns)
    else
      greedyMatch H (p :: ps) ns
termination_by ps ns => ps.length + ns.length

private lemma greedyMatch_props (H : ℕ) (ps ns : List ℕ)
    (hps : ps.Pairwise (· < ·)) (hns : ns.Pairwise (· < ·)) :
    (∀ e ∈ greedyMatch H ps ns, e.1 ∈ ps ∧ e.2 ∈ ns ∧ Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) ≤ H) ∧
      (greedyMatch H ps ns).Nodup ∧ ((greedyMatch H ps ns).map Prod.fst).Nodup ∧
      ((greedyMatch H ps ns).map Prod.snd).Nodup ∧
      ∃ S : Finset ℕ, S ⊆ ps.toFinset ∧
        (S.card : ℤ) - ((radiusNbr H ns.toFinset S).card : ℤ) =
          (ps.length : ℤ) - ((greedyMatch H ps ns).length : ℤ) := by
  match ps, ns with
  | [], ns =>
    refine ⟨fun _ h => by simp [greedyMatch] at h, by simp [greedyMatch],
      by simp [greedyMatch], by simp [greedyMatch], ∅, by simp, by simp [greedyMatch, radiusNbr]⟩
  | p :: ps', [] =>
    refine ⟨fun _ h => by simp [greedyMatch] at h, by simp [greedyMatch],
      by simp [greedyMatch], by simp [greedyMatch], (p :: ps').toFinset, subset_rfl, ?_⟩
    have hnd : (p :: ps').Nodup := hps.imp (fun h => h.ne)
    rw [List.toFinset_card_of_nodup hnd]
    simp [greedyMatch, radiusNbr]
  | p :: ps', n :: ns' =>
    have hps' : ps'.Pairwise (· < ·) := (List.pairwise_cons.mp hps).2
    have hns' : ns'.Pairwise (· < ·) := (List.pairwise_cons.mp hns).2
    have hp_lt_all : ∀ x ∈ ps', p < x := (List.pairwise_cons.mp hps).1
    have hn_lt_all : ∀ y ∈ ns', n < y := (List.pairwise_cons.mp hns).1
    by_cases hdist : Int.natAbs ((p : ℤ) - (n : ℤ)) ≤ H
    · obtain ⟨hmem, hnd_sub, hnd1, hnd2, S', hS'sub, hS'eq⟩ := greedyMatch_props H ps' ns' hps' hns'
      have hL : greedyMatch H (p :: ps') (n :: ns') = (p, n) :: greedyMatch H ps' ns' := by
        simp [greedyMatch, hdist]
      rw [hL]
      have hp_not_mem_ps' : p ∉ ps' := fun h => (hp_lt_all p h).false
      have hn_not_mem_ns' : n ∉ ns' := fun h => (hn_lt_all n h).false
      have hp_not_fst : p ∉ (greedyMatch H ps' ns').map Prod.fst := by
        intro h
        rcases List.mem_map.mp h with ⟨e, he, rfl⟩
        exact hp_not_mem_ps' (hmem e he).1
      have hn_not_snd : n ∉ (greedyMatch H ps' ns').map Prod.snd := by
        intro h
        rcases List.mem_map.mp h with ⟨e, he, rfl⟩
        exact hn_not_mem_ns' (hmem e he).2.1
      have hnot_mem : (p, n) ∉ greedyMatch H ps' ns' := fun h => hp_not_mem_ps' (hmem _ h).1
      have hmem' : ∀ e ∈ (p, n) :: greedyMatch H ps' ns',
          e.1 ∈ p :: ps' ∧ e.2 ∈ n :: ns' ∧ Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) ≤ H := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨by simp, by simp, hdist⟩
        · obtain ⟨ha, hb, hc⟩ := hmem e he'
          exact ⟨List.mem_cons_of_mem p ha, List.mem_cons_of_mem n hb, hc⟩
      have hnd' : ((p, n) :: greedyMatch H ps' ns').Nodup :=
        List.nodup_cons.mpr ⟨hnot_mem, hnd_sub⟩
      have hnd1' : (((p, n) :: greedyMatch H ps' ns').map Prod.fst).Nodup := by
        simpa using List.nodup_cons.mpr ⟨hp_not_fst, hnd1⟩
      have hnd2' : (((p, n) :: greedyMatch H ps' ns').map Prod.snd).Nodup := by
        simpa using List.nodup_cons.mpr ⟨hn_not_snd, hnd2⟩
      refine ⟨hmem', hnd', hnd1', hnd2', ?_⟩
      by_cases hn_nbr : n ∈ radiusNbr H (n :: ns').toFinset S'
      · have hp_not_S' : p ∉ S' := fun h => hp_not_mem_ps' (List.mem_toFinset.mp (hS'sub h))
        have hnbr_eq : radiusNbr H (n :: ns').toFinset (insert p S') =
            insert n (radiusNbr H ns'.toFinset S') := by
          ext m
          simp only [radiusNbr, Finset.mem_filter, List.toFinset_cons, Finset.mem_insert]
          constructor
          · rintro ⟨hm | hm, x, hx | hx, hxm⟩
            · left; exact hm
            · left; exact hm
            · right
              refine ⟨hm, ?_⟩
              rw [radiusNbr, Finset.mem_filter] at hn_nbr
              rcases hn_nbr.2 with ⟨p', hp'S, hp'n⟩
              have hp'mem : p' ∈ ps' := List.mem_toFinset.mp (hS'sub hp'S)
              have hpp' : p < p' := hp_lt_all p' hp'mem
              have hnm : n < m := hn_lt_all m (List.mem_toFinset.mp hm)
              exact ⟨p', hp'S, by omega⟩
            · right; exact ⟨hm, x, hx, hxm⟩
          · rintro (rfl | ⟨hm, x, hx, hxm⟩)
            · exact ⟨Or.inl rfl, p, Or.inl rfl, hdist⟩
            · exact ⟨Or.inr hm, x, Or.inr hx, hxm⟩
        have hn_not_nbr' : n ∉ radiusNbr H ns'.toFinset S' := fun h =>
          hn_not_mem_ns' (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
        refine ⟨insert p S', ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp
          · exact List.mem_toFinset.mpr (List.mem_cons_of_mem p (List.mem_toFinset.mp (hS'sub hx')))
        · rw [hnbr_eq, Finset.card_insert_of_notMem hp_not_S',
            Finset.card_insert_of_notMem hn_not_nbr']
          simp only [Nat.cast_add, Nat.cast_one, List.length_cons]
          omega
      · have hnbr_eq : radiusNbr H (n :: ns').toFinset S' = radiusNbr H ns'.toFinset S' := by
          ext m
          simp only [radiusNbr, Finset.mem_filter, List.toFinset_cons]
          constructor
          · rintro ⟨hm, x, hx, hxm⟩
            rcases Finset.mem_insert.mp hm with rfl | hm'
            · exact absurd (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_self ..), x, hx, hxm⟩) hn_nbr
            · exact ⟨hm', x, hx, hxm⟩
          · rintro ⟨hm, x, hx, hxm⟩
            exact ⟨Finset.mem_insert_of_mem hm, x, hx, hxm⟩
        refine ⟨S', ?_, ?_⟩
        · intro x hx
          exact List.mem_toFinset.mpr (List.mem_cons_of_mem p (List.mem_toFinset.mp (hS'sub hx)))
        · rw [hnbr_eq]
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          omega
    · by_cases hlt : p < n
      · obtain ⟨hmem, hnd, hnd1, hnd2, S', hS'sub, hS'eq⟩ := greedyMatch_props H ps' (n :: ns') hps' hns
        have hL : greedyMatch H (p :: ps') (n :: ns') = greedyMatch H ps' (n :: ns') := by
          simp [greedyMatch, hdist, hlt]
        rw [hL]
        have hp_not_mem_ps' : p ∉ ps' := fun h => (hp_lt_all p h).false
        have hp_not_S' : p ∉ S' := fun h => hp_not_mem_ps' (List.mem_toFinset.mp (hS'sub h))
        have hmem' : ∀ e ∈ greedyMatch H ps' (n :: ns'),
            e.1 ∈ p :: ps' ∧ e.2 ∈ n :: ns' ∧ Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) ≤ H := by
          intro e he
          obtain ⟨ha, hb, hc⟩ := hmem e he
          exact ⟨List.mem_cons_of_mem p ha, hb, hc⟩
        have hp_no_nbr : ∀ m ∈ (n :: ns').toFinset, ¬ Int.natAbs ((p : ℤ) - (m : ℤ)) ≤ H := by
          intro m hm
          rcases List.mem_cons.mp (List.mem_toFinset.mp hm) with rfl | hm'
          · exact hdist
          · have hnm := hn_lt_all m hm'
            omega
        have hnbr_eq : radiusNbr H (n :: ns').toFinset (insert p S') =
            radiusNbr H (n :: ns').toFinset S' := by
          ext m
          simp only [radiusNbr, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hm, x, rfl | hx, hxm⟩
            · exact absurd hxm (hp_no_nbr m hm)
            · exact ⟨hm, x, hx, hxm⟩
          · rintro ⟨hm, x, hx, hxm⟩
            exact ⟨hm, x, Or.inr hx, hxm⟩
        refine ⟨hmem', hnd, hnd1, hnd2, insert p S', ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp
          · exact List.mem_toFinset.mpr (List.mem_cons_of_mem p (List.mem_toFinset.mp (hS'sub hx')))
        · rw [hnbr_eq, Finset.card_insert_of_notMem hp_not_S']
          simp only [Nat.cast_add, Nat.cast_one, List.length_cons]
          omega
      · obtain ⟨hmem, hnd, hnd1, hnd2, S', hS'sub, hS'eq⟩ := greedyMatch_props H (p :: ps') ns' hps hns'
        have hL : greedyMatch H (p :: ps') (n :: ns') = greedyMatch H (p :: ps') ns' := by
          simp [greedyMatch, hdist, hlt]
        rw [hL]
        have hmem' : ∀ e ∈ greedyMatch H (p :: ps') ns',
            e.1 ∈ p :: ps' ∧ e.2 ∈ n :: ns' ∧ Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) ≤ H := by
          intro e he
          obtain ⟨ha, hb, hc⟩ := hmem e he
          exact ⟨ha, List.mem_cons_of_mem n hb, hc⟩
        have hn_no_nbr : ∀ x ∈ S', ¬ Int.natAbs ((x : ℤ) - (n : ℤ)) ≤ H := by
          intro x hx
          rcases List.mem_cons.mp (List.mem_toFinset.mp (hS'sub hx)) with rfl | hx'
          · exact hdist
          · have hpx := hp_lt_all x hx'
            omega
        have hnbr_eq : radiusNbr H (n :: ns').toFinset S' = radiusNbr H ns'.toFinset S' := by
          ext m
          simp only [radiusNbr, Finset.mem_filter, List.toFinset_cons, Finset.mem_insert]
          constructor
          · rintro ⟨hm | hm, x, hx, hxm⟩
            · subst hm
              exact absurd hxm (hn_no_nbr x hx)
            · exact ⟨hm, x, hx, hxm⟩
          · rintro ⟨hm, x, hx, hxm⟩
            exact ⟨Or.inr hm, x, hx, hxm⟩
        refine ⟨hmem', hnd, hnd1, hnd2, S', hS'sub, ?_⟩
        rw [hnbr_eq]
        exact hS'eq
termination_by ps.length + ns.length

/-- Constructive Hall witness and greedy optimality for 1D radius-`H` matchings. -/
theorem exists_hall_witness (H : ℕ) (I J : Finset ℕ) :
    ∃ S : Finset ℕ, S ⊆ I ∧
      (S.card : ℤ) - ((radiusNbr H J S).card : ℤ) =
        (I.card : ℤ) - (maxRadiusMatching H I J : ℤ) := by
  let ps := I.sort (· ≤ ·)
  let ns := J.sort (· ≤ ·)
  obtain ⟨hmem, hnd, hnd1, hnd2, S, hSsub, hSeq⟩ := greedyMatch_props H ps ns
    (by
      have hs := I.pairwise_sort (· ≤ ·)
      have hnd_ps := I.sort_nodup (· ≤ ·)
      exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
        have hle := List.pairwise_iff_getElem.mp hs i j hi hj hij
        have hne : ps[i] ≠ ps[j] := hnd_ps.getElem_inj_iff.ne.mpr hij.ne
        exact lt_of_le_of_ne hle hne)
    (by
      have hs := J.pairwise_sort (· ≤ ·)
      have hnd_ns := J.sort_nodup (· ≤ ·)
      exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
        have hle := List.pairwise_iff_getElem.mp hs i j hi hj hij
        have hne : ns[i] ≠ ns[j] := hnd_ns.getElem_inj_iff.ne.mpr hij.ne
        exact lt_of_le_of_ne hle hne)
  let L := greedyMatch H ps ns
  let M : Finset (ℕ × ℕ) := L.toFinset
  have hM_card : M.card = L.length := List.toFinset_card_of_nodup hnd
  have hM : IsRadiusMatching H I J M := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨ha, hb, hc⟩ := hmem e (List.mem_toFinset.mp he)
      exact ⟨(I.mem_sort _).mp ha, (J.mem_sort _).mp hb, hc⟩
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := List.mem_toFinset.mp he₁
      have h2 := List.mem_toFinset.mp he₂
      -- Both map to the same first coordinate; by `hnd1 : (L.map Prod.fst).Nodup`, index must coincide.
      rcases List.mem_iff_getElem.mp h1 with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp h2 with ⟨j, hj, rfl⟩
      have heq_map : (L.map Prod.fst)[i]'(by simpa) = (L.map Prod.fst)[j]'(by simpa) := by
        simpa using heq
      have hij : i = j := hnd1.getElem_inj_iff.mp heq_map
      subst hij; rfl
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := List.mem_toFinset.mp he₁
      have h2 := List.mem_toFinset.mp he₂
      rcases List.mem_iff_getElem.mp h1 with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp h2 with ⟨j, hj, rfl⟩
      have heq_map : (L.map Prod.snd)[i]'(by simpa) = (L.map Prod.snd)[j]'(by simpa) := by
        simpa using heq
      have hij : i = j := hnd2.getElem_inj_iff.mp heq_map
      subst hij; rfl
  have hSsub_I : S ⊆ I := fun x hx => (I.mem_sort _).mp (List.mem_toFinset.mp (hSsub hx))
  have hJ_eq : ns.toFinset = J := by
    ext x; simp [ns]
  rw [hJ_eq, I.length_sort, ← hM_card] at hSeq
  have hle_max : M.card ≤ maxRadiusMatching H I J := le_maxRadiusMatching hM
  obtain ⟨Mmax, hMmax, hMmax_card⟩ := exists_maxRadiusMatching H I J
  have hdual := radiusMatching_sub_card_le hSsub_I hMmax
  rw [hMmax_card] at hdual
  have hM_eq : M.card = maxRadiusMatching H I J := by omega
  refine ⟨S, hSsub_I, ?_⟩
  omega

/-- Maximum Hall deficiency over subsets of `I` relative to `J` at radius `H`. -/
def maxHallDeficiency (H : ℕ) (I J : Finset ℕ) : ℕ :=
  (I.powerset.sup fun S => S.card - (radiusNbr H J S).card)

theorem maxHallDeficiency_eq_card_sub_matching (H : ℕ) (I J : Finset ℕ) :
    (maxHallDeficiency H I J : ℤ) = (I.card : ℤ) - (maxRadiusMatching H I J : ℤ) := by
  obtain ⟨S₀, hS₀sub, hS₀eq⟩ := exists_hall_witness H I J
  have hle : (I.card : ℤ) - (maxRadiusMatching H I J : ℤ) ≤ (maxHallDeficiency H I J : ℤ) := by
    have hmem : S₀ ∈ I.powerset := Finset.mem_powerset.mpr hS₀sub
    have hsup := Finset.le_sup (f := fun S : Finset ℕ => S.card - (radiusNbr H J S).card) hmem
    change S₀.card - (radiusNbr H J S₀).card ≤ maxHallDeficiency H I J at hsup
    omega
  have hge : (maxHallDeficiency H I J : ℤ) ≤ (I.card : ℤ) - (maxRadiusMatching H I J : ℤ) := by
    obtain ⟨Mmax, hMmax, hMmax_card⟩ := exists_maxRadiusMatching H I J
    have hall : ∀ S ∈ I.powerset, S.card - (radiusNbr H J S).card ≤ I.card - maxRadiusMatching H I J := by
      intro S hS
      have hSsub := Finset.mem_powerset.mp hS
      have hdual := radiusMatching_sub_card_le hSsub hMmax
      rw [hMmax_card] at hdual
      omega
    have hsup : maxHallDeficiency H I J ≤ I.card - maxRadiusMatching H I J :=
      Finset.sup_le hall
    have hle_left : maxRadiusMatching H I J ≤ I.card := hMmax_card ▸ radiusMatching_card_le_left hMmax
    omega
  exact le_antisymm hge hle

theorem maxRadiusMatching_symm (H : ℕ) (I J : Finset ℕ) :
    maxRadiusMatching H I J = maxRadiusMatching H J I := by
  have hsymm : ∀ A B : Finset ℕ, maxRadiusMatching H A B ≤ maxRadiusMatching H B A := by
    intro A B
    obtain ⟨M, hM, hMc⟩ := exists_maxRadiusMatching H A B
    let M' : Finset (ℕ × ℕ) := M.image Prod.swap
    have hM' : IsRadiusMatching H B A M' := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
        obtain ⟨ha, hb, hd⟩ := hM.1 e₀ he₀
        exact ⟨hb, ha, by dsimp [Prod.swap]; omega⟩
      · intro e₁ he₁ e₂ he₂ heq
        rcases Finset.mem_image.mp he₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨a₂, ha₂, rfl⟩
        exact congrArg Prod.swap (hM.2.2 ha₁ ha₂ heq)
      · intro e₁ he₁ e₂ he₂ heq
        rcases Finset.mem_image.mp he₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨a₂, ha₂, rfl⟩
        exact congrArg Prod.swap (hM.2.1 ha₁ ha₂ heq)
    have hcard : M'.card = M.card := Finset.card_image_of_injective _ Prod.swap_injective
    rw [← hMc, ← hcard]
    exact le_maxRadiusMatching hM'
  exact le_antisymm (hsymm I J) (hsymm J I)

/-- Exact matching-deficiency theorem (`REPORT.md` Eq. 65):
    if `T` is the smaller grade and `O` the larger grade, then
    `U = |P - N| + 2 * max_{S ⊆ T} (|S| - |N_H(S)|)`. -/
theorem unmatched_eq_abs_diff_add_two_max_deficiency (H : ℕ) (P N : Finset ℕ) :
    ((P.card + N.card - 2 * maxRadiusMatching H P N : ℕ) : ℤ) =
      |(P.card : ℤ) - (N.card : ℤ)| +
        2 * (if P.card ≤ N.card then (maxHallDeficiency H P N : ℤ)
             else (maxHallDeficiency H N P : ℤ)) := by
  by_cases hPN : P.card ≤ N.card
  · simp only [hPN, ↓reduceIte]
    have hhd := maxHallDeficiency_eq_card_sub_matching H P N
    obtain ⟨Mmax, hMmax, hMc⟩ := exists_maxRadiusMatching H P N
    have hm_le_L : maxRadiusMatching H P N ≤ P.card := hMc ▸ radiusMatching_card_le_left hMmax
    have hm_le_R : maxRadiusMatching H P N ≤ N.card := hMc ▸ radiusMatching_card_le_right hMmax
    have habs : |(P.card : ℤ) - (N.card : ℤ)| = (N.card : ℤ) - (P.card : ℤ) := by
      rw [abs_of_nonpos (by omega)]; ring
    have h2m : 2 * maxRadiusMatching H P N ≤ P.card + N.card := by omega
    rw [habs, hhd, Nat.cast_sub h2m]
    push_cast; ring
  · simp only [hPN, ↓reduceIte]
    have hhd := maxHallDeficiency_eq_card_sub_matching H N P
    rw [maxRadiusMatching_symm H N P] at hhd
    obtain ⟨Mmax, hMmax, hMc⟩ := exists_maxRadiusMatching H P N
    have hm_le_L : maxRadiusMatching H P N ≤ P.card := hMc ▸ radiusMatching_card_le_left hMmax
    have hm_le_R : maxRadiusMatching H P N ≤ N.card := hMc ▸ radiusMatching_card_le_right hMmax
    have habs : |(P.card : ℤ) - (N.card : ℤ)| = (P.card : ℤ) - (N.card : ℤ) :=
      abs_of_nonneg (by omega)
    have h2m : 2 * maxRadiusMatching H P N ≤ P.card + N.card := by omega
    rw [habs, hhd, Nat.cast_sub h2m]
    push_cast; ring

/-! ### 3. Total Positivity via Cauchy-Binet & Exact Binomial Rank = Matching -/

/-- Self-contained rectangular Cauchy-Binet identity over any `CommRing`. -/
theorem det_mul_eq_sum_orderEmb {k K : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin k) (Fin K) R) (B : Matrix (Fin K) (Fin k) R) :
    (A * B).det = ∑ f : Fin k ↪o Fin K, (A.submatrix id f).det * (B.submatrix f id).det := by
  classical
  have h0 : (A * B).det =
      ∑ p : Fin k → Fin K, ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : R) * ∏ i, A (σ i) (p i) * B (p i) i := by
    simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
      Fintype.piFinset_univ]
    exact Finset.sum_comm
  have h_noninj : ∀ p : Fin k → Fin K, ¬ Function.Injective p →
      (∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : R) * ∏ i, A (σ i) (p i) * B (p i) i) = 0 := by
    intro p H
    rw [Function.Injective] at H
    push Not at H
    obtain ⟨i, j, hpij, hij⟩ := H
    refine Finset.sum_involution (fun σ _ => σ * Equiv.swap i j) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
    · intro σ _
      have hprodA : (∏ x, A (σ x) (p x)) = ∏ x, A ((σ * Equiv.swap i j) x) (p x) := by
        refine (Fintype.prod_equiv (Equiv.swap i j) _ _ fun x => ?_).symm
        simp [Equiv.Perm.mul_apply, Equiv.apply_swap_eq_self hpij]
      have hsplit : (∏ x, A (σ x) (p x) * B (p x) x) =
          (∏ x, A (σ x) (p x)) * (∏ x, B (p x) x) := Finset.prod_mul_distrib
      have hsplit' : (∏ x, A ((σ * Equiv.swap i j) x) (p x) * B (p x) x) =
          (∏ x, A ((σ * Equiv.swap i j) x) (p x)) * (∏ x, B (p x) x) := Finset.prod_mul_distrib
      rw [hsplit, hsplit', hprodA, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
      simp only [Units.val_mul, Int.cast_mul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      ring
    · intro σ _ _ heq
      have hswap : Equiv.swap i j = 1 := by
        have := congrArg (fun τ : Equiv.Perm (Fin k) => σ⁻¹ * τ) heq
        simpa [mul_assoc] using this
      have hij_eq : j = i := by
        have := congrArg (fun τ : Equiv.Perm (Fin k) => τ i) hswap
        simpa [Equiv.swap_apply_left] using this
      exact hij hij_eq.symm
    · intro σ _
      simp [mul_assoc]
  rw [h0]
  have hfilt :
      (∑ p : Fin k → Fin K, ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : R) * ∏ i, A (σ i) (p i) * B (p i) i) =
      ∑ p ∈ (Finset.univ : Finset (Fin k → Fin K)).filter Function.Injective,
        ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : R) * ∏ i, A (σ i) (p i) * B (p i) i := by
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp =>
      h_noninj p (by simpa using hp)).symm
  rw [hfilt]
  -- Bijection `(f, τ) ↦ (f ∘ τ)` from `(Fin k ↪o Fin K) × Perm (Fin k)` onto `{p | Injective p}`
  let Φ : (Fin k ↪o Fin K) × Equiv.Perm (Fin k) → (Fin k → Fin K) := fun x => x.1 ∘ x.2
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨f₁, τ₁⟩ ⟨f₂, τ₂⟩ heq
    have hrange : Set.range f₁ = Set.range f₂ := by
      have hr1 : Set.range (f₁ ∘ τ₁) = Set.range f₁ := by
        rw [Set.range_comp, τ₁.range_eq_univ, Set.image_univ]
      have hr2 : Set.range (f₂ ∘ τ₂) = Set.range f₂ := by
        rw [Set.range_comp, τ₂.range_eq_univ, Set.image_univ]
      rw [← hr1, ← hr2, show f₁ ∘ τ₁ = f₂ ∘ τ₂ from heq]
    have hf : f₁ = f₂ := by
      have hcoe : (f₁ : Fin k → Fin K) = f₂ := f₁.strictMono.eq_of_range_eq f₂.strictMono hrange
      exact RelEmbedding.ext (congrFun hcoe)
    subst hf
    have hτ : τ₁ = τ₂ := Equiv.Perm.ext fun i => f₁.injective (congrFun heq i)
    subst hτ; rfl
  have hΦ_mem : ∀ x : (Fin k ↪o Fin K) × Equiv.Perm (Fin k),
      Φ x ∈ (Finset.univ : Finset (Fin k → Fin K)).filter Function.Injective := by
    intro ⟨f, τ⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective.comp τ.injective⟩
  have hΦ_surj : ∀ p ∈ (Finset.univ : Finset (Fin k → Fin K)).filter Function.Injective,
      ∃ x : (Fin k ↪o Fin K) × Equiv.Perm (Fin k), Φ x = p := by
    intro p hp
    have hinj : Function.Injective p := (Finset.mem_filter.mp hp).2
    let S := Finset.univ.image p
    have hS : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let f : Fin k ↪o Fin K := S.orderEmbOfFin hS
    have hrange : Set.range f = Set.range p := by
      rw [Finset.range_orderEmbOfFin]
      ext y; simp [S]
    have hex : ∀ i : Fin k, ∃ j : Fin k, f j = p i := fun i =>
      (Set.mem_range.mp (hrange ▸ Set.mem_range_self i))
    choose g hg using hex
    have hg_inj : Function.Injective g := fun i₁ i₂ h =>
      hinj (by rw [← hg i₁, ← hg i₂, h])
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨(f, τ), funext fun i => hg i⟩
  rw [← Finset.sum_bij (fun x _ => Φ x) (fun x _ => hΦ_mem x) (fun x _ y _ h => hΦ_inj h)
    (fun p hp => let ⟨x, hx⟩ := hΦ_surj p hp; ⟨x, Finset.mem_univ x, hx⟩) (fun _ _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  -- Evaluate the inner sum over `τ` and `σ` for fixed `f`:
  have hperm_step : ∀ τ : Equiv.Perm (Fin k),
      (∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : R) * ∏ i, A (σ i) (f (τ i)) * B (f (τ i)) i) =
      ((Equiv.Perm.sign τ : R) * ∏ i, B (f (τ i)) i) *
        (∑ μ : Equiv.Perm (Fin k), (Equiv.Perm.sign μ : R) * ∏ j, A (μ j) (f j)) := by
    intro τ
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
    have hprod : (∏ i, A (σ i) (f (τ i)) * B (f (τ i)) i) =
        (∏ j, A ((σ * τ⁻¹) j) (f j)) * (∏ i, B (f (τ i)) i) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      refine (Fintype.prod_equiv τ⁻¹ _ _ fun j => ?_).symm
      simp [Equiv.Perm.mul_apply]
    have hsign : (Equiv.Perm.sign σ : R) = (Equiv.Perm.sign τ : R) * (Equiv.Perm.sign (σ * τ⁻¹) : R) := by
      have h := Equiv.Perm.sign_mul (σ * τ⁻¹) τ
      simp only [mul_assoc, inv_mul_cancel, mul_one] at h
      rw [h, mul_comm (Equiv.Perm.sign (σ * τ⁻¹))]
      simp only [Units.val_mul, Int.cast_mul]
    rw [hprod, hsign]
    show (Equiv.Perm.sign τ : R) * (Equiv.Perm.sign (σ * τ⁻¹) : R) *
          ((∏ j, A ((σ * τ⁻¹) j) (f j)) * ∏ i, B (f (τ i)) i) =
        ((Equiv.Perm.sign τ : R) * ∏ i, B (f (τ i)) i) *
          ((Equiv.Perm.sign (σ * τ⁻¹) : R) * ∏ j, A ((σ * τ⁻¹) j) (f j))
    ring
  have hsum_τ :
      (∑ τ : Equiv.Perm (Fin k),
        ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : R) * ∏ i, A (σ i) (Φ (f, τ) i) * B (Φ (f, τ) i) i) =
      ∑ τ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign τ : R) * ∏ i, B (f (τ i)) i) *
          (∑ μ : Equiv.Perm (Fin k), (Equiv.Perm.sign μ : R) * ∏ j, A (μ j) (f j)) :=
    Finset.sum_congr rfl fun τ _ => by simpa [Φ] using hperm_step τ
  rw [hsum_τ, ← Finset.sum_mul]
  have hBdet : (B.submatrix f id).det =
      ∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : R) * ∏ i, B (f (τ i)) i := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun τ _ => ?_
    rfl
  have hAdet : (A.submatrix id f).det =
      ∑ μ : Equiv.Perm (Fin k), (Equiv.Perm.sign μ : R) * ∏ j, A (μ j) (f j) := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
  rw [← hBdet, ← hAdet, mul_comm]

/-- Unit-step bidiagonal matrix `T_{x, y} = 1` iff `y = x ∨ y = x + 1`. -/
def stepMat (K : ℕ) : Matrix (Fin K) (Fin K) ℤ :=
  Matrix.of fun x y => if y.1 = x.1 ∨ y.1 = x.1 + 1 then 1 else 0

theorem stepMat_pow_apply (K m : ℕ) (x z : Fin K) :
    (stepMat K ^ m) x z =
      if x.1 ≤ z.1 ∧ z.1 ≤ x.1 + m then (Nat.choose m (z.1 - x.1) : ℤ) else 0 := by
  induction m generalizing x z with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero]
    by_cases h : x = z
    · subst h; simp
    · have hne : x.1 ≠ z.1 := fun hval => h (Fin.ext hval)
      have hcond : ¬ (x.1 ≤ z.1 ∧ z.1 ≤ x.1) := by omega
      simp only [h, hcond, ↓reduceIte]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hterm : ∀ y : Fin K,
        (stepMat K ^ m) x y * stepMat K y z =
          (if x.1 ≤ y.1 ∧ y.1 ≤ x.1 + m then (Nat.choose m (y.1 - x.1) : ℤ) else 0) *
          (if z.1 = y.1 ∨ z.1 = y.1 + 1 then 1 else 0) := fun y => by
      rw [ih x y]; rfl
    simp_rw [hterm]
    by_cases hz : x.1 ≤ z.1 ∧ z.1 ≤ x.1 + (m + 1)
    · split_ifs
      rcases eq_or_lt_of_le hz.1 with hxz | hxz
      · rw [Finset.sum_eq_single x]
        · have hxcond : x.1 ≤ x.1 ∧ x.1 ≤ x.1 + m := ⟨le_rfl, by omega⟩
          have hzcond : z.1 = x.1 ∨ z.1 = x.1 + 1 := Or.inl hxz.symm
          split_ifs
          simp [← hxz]
        · intro y _ hyx
          by_cases hc : z.1 = y.1 ∨ z.1 = y.1 + 1
          · have hnot : ¬ (x.1 ≤ y.1 ∧ y.1 ≤ x.1 + m) := by omega
            simp only [hnot, ↓reduceIte, zero_mul]
          · simp only [hc, ↓reduceIte, mul_zero]
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      · let y₀ : Fin K := ⟨z.1 - 1, by omega⟩
        have hy₀_ne : y₀ ≠ z := fun h => by
          have := congrArg Fin.val h
          dsimp [y₀] at this
          omega
        have hsum_two :
            (∑ y : Fin K,
              (if x.1 ≤ y.1 ∧ y.1 ≤ x.1 + m then (Nat.choose m (y.1 - x.1) : ℤ) else 0) *
              (if z.1 = y.1 ∨ z.1 = y.1 + 1 then 1 else 0)) =
            (if x.1 ≤ y₀.1 ∧ y₀.1 ≤ x.1 + m then (Nat.choose m (y₀.1 - x.1) : ℤ) else 0) +
            (if x.1 ≤ z.1 ∧ z.1 ≤ x.1 + m then (Nat.choose m (z.1 - x.1) : ℤ) else 0) := by
          have hsub : {y₀, z} ⊆ (Finset.univ : Finset (Fin K)) := Finset.subset_univ _
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair hy₀_ne]
            have h1 : z.1 = y₀.1 ∨ z.1 = y₀.1 + 1 := Or.inr (by dsimp [y₀]; omega)
            have h2 : z.1 = z.1 ∨ z.1 = z.1 + 1 := Or.inl rfl
            split_ifs <;> simp
          · intro y _ hy
            have hy1 : y ≠ y₀ := fun h => hy (by simp [h])
            have hy2 : y ≠ z := fun h => hy (by simp [h])
            have hval1 : y.1 ≠ y₀.1 := fun h => hy1 (Fin.ext h)
            have hval2 : y.1 ≠ z.1 := fun h => hy2 (Fin.ext h)
            have hnot : ¬ (z.1 = y.1 ∨ z.1 = y.1 + 1) := by dsimp [y₀] at hval1; omega
            simp only [hnot, ↓reduceIte, mul_zero]
        rw [hsum_two]
        have hy₀_ge : x.1 ≤ y₀.1 := by dsimp [y₀]; omega
        rcases eq_or_lt_of_le hz.2 with htop | hmid
        · have hy₀_le : y₀.1 ≤ x.1 + m := by dsimp [y₀]; omega
          have hz_not : ¬ (x.1 ≤ z.1 ∧ z.1 ≤ x.1 + m) := by omega
          have hcond_y0 : x.1 ≤ y₀.1 ∧ y₀.1 ≤ x.1 + m := ⟨hy₀_ge, hy₀_le⟩
          split_ifs
          have heq1 : y₀.1 - x.1 = m := by dsimp [y₀]; omega
          have heq2 : z.1 - x.1 = m + 1 := by omega
          rw [heq1, heq2, Nat.choose_self, Nat.choose_self, add_zero]
        · have hy₀_le : y₀.1 ≤ x.1 + m := by dsimp [y₀]; omega
          have hz_le : z.1 ≤ x.1 + m := by omega
          have hcond_y0 : x.1 ≤ y₀.1 ∧ y₀.1 ≤ x.1 + m := ⟨hy₀_ge, hy₀_le⟩
          have hcond_z : x.1 ≤ z.1 ∧ z.1 ≤ x.1 + m := ⟨hz.1, hz_le⟩
          split_ifs
          have heq1 : z.1 - x.1 = (y₀.1 - x.1) + 1 := by dsimp [y₀]; omega
          rw [heq1, Nat.choose_succ_succ]
          push_cast; ring
    · simp only [hz, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : x.1 ≤ y.1 ∧ y.1 ≤ x.1 + m
      · have hnot : ¬ (z.1 = y.1 ∨ z.1 = y.1 + 1) := by omega
        simp only [hnot, ↓reduceIte, mul_zero]
      · simp only [hy, ↓reduceIte, zero_mul]

/-- Every minor of `stepMat K` on strictly increasing index maps equals `0` or `1`. -/
theorem stepMat_minor_eq {k K : ℕ} (x y : Fin k ↪o Fin K) :
    ((stepMat K).submatrix x y).det =
      if ∀ t : Fin k, (x t).1 ≤ (y t).1 ∧ (y t).1 ≤ (x t).1 + 1 then 1 else 0 := by
  rw [Matrix.det_apply']
  have hvanish : ∀ σ : Equiv.Perm (Fin k), σ ≠ 1 →
      (Equiv.Perm.sign σ : ℤ) * ∏ t, stepMat K (x (σ t)) (y t) = 0 := by
    intro σ hσ
    let S := Finset.univ.filter fun t : Fin k => σ t ≠ t
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hσ
      ext t
      by_contra hne
      have hne_fin : σ t ≠ t := fun h => hne (congrArg Fin.val h)
      have : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_fin⟩
      rw [h] at this
      simp at this
    let t₀ := S.min' hS
    have ht₀_ne : σ t₀ ≠ t₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hlt_fix : ∀ u : Fin k, u < t₀ → σ u = u := by
      intro u hu
      by_contra hne
      have hle := Finset.min'_le S u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact (not_le_of_gt hu) hle
    have ht₀_lt : t₀ < σ t₀ := by
      by_contra hnot
      have hle : σ t₀ ≤ t₀ := le_of_not_gt hnot
      have hlt : σ t₀ < t₀ := lt_of_le_of_ne hle ht₀_ne
      have hfix := hlt_fix (σ t₀) hlt
      exact ht₀_ne (σ.injective hfix)
    let u₀ := σ⁻¹ t₀
    have hu₀_ne : u₀ ≠ t₀ := fun heq => by
      have := congrArg σ heq
      simp [u₀] at this
      exact ht₀_ne this.symm
    have ht₀_lt_u₀ : t₀ < u₀ := by
      by_contra hnot
      have hlt : u₀ < t₀ := lt_of_le_of_ne (le_of_not_gt hnot) hu₀_ne
      have hfix := hlt_fix u₀ hlt
      have : t₀ = u₀ := by
        calc t₀ = σ u₀ := (Equiv.apply_symm_apply σ t₀).symm
        _ = u₀ := hfix
      exact hu₀_ne this.symm
    have hprod_zero : ∏ t : Fin k, stepMat K (x (σ t)) (y t) = 0 := by
      by_contra hne
      have ht0_nz : stepMat K (x (σ t₀)) (y t₀) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hne t₀ (Finset.mem_univ _)
      have hu0_nz : stepMat K (x (σ u₀)) (y u₀) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hne u₀ (Finset.mem_univ _)
      simp only [stepMat, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at ht0_nz hu0_nz
      have hx_lt : (x t₀).1 < (x (σ t₀)).1 := Fin.lt_def.mp (x.strictMono ht₀_lt)
      have hy_lt : (y t₀).1 < (y u₀).1 := Fin.lt_def.mp (y.strictMono ht₀_lt_u₀)
      have hσu₀ : σ u₀ = t₀ := Equiv.apply_symm_apply σ t₀
      rw [hσu₀] at hu0_nz
      omega
    rw [hprod_zero, mul_zero]
  rw [Finset.sum_eq_single 1]
  · simp only [map_one, Units.val_one, Int.cast_one, one_mul]
    by_cases hc : ∀ t : Fin k, (x t).1 ≤ (y t).1 ∧ (y t).1 ≤ (x t).1 + 1
    · split_ifs
      exact Finset.prod_eq_one fun t _ => by
        have h := hc t
        have hdisj : (y t).1 = (x t).1 ∨ (y t).1 = (x t).1 + 1 := by omega
        rw [Matrix.submatrix_apply, Equiv.Perm.one_apply]
        simp [stepMat, hdisj]
    · simp only [hc, ↓reduceIte]
      push Not at hc
      obtain ⟨t, ht⟩ := hc
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      have hnot : ¬ ((y t).1 = (x t).1 ∨ (y t).1 = (x t).1 + 1) := by
        by_cases hle : (x t).1 ≤ (y t).1
        · have := ht hle; omega
        · omega
      simp [stepMat, hnot]
  · intro σ _ hσ
    exact hvanish σ hσ
  · intro h1; exact (h1 (Finset.mem_univ 1)).elim

/-- Exact minor positivity and nonnegativity of every `m`-step power `(stepMat K ^ m)`. -/
theorem stepMat_pow_minor_pos_iff (K m k : ℕ) (x z : Fin k ↪o Fin K) :
    0 ≤ ((stepMat K ^ m).submatrix x z).det ∧
      (0 < ((stepMat K ^ m).submatrix x z).det ↔
        ∀ t : Fin k, (x t).1 ≤ (z t).1 ∧ (z t).1 ≤ (x t).1 + m) := by
  induction m generalizing x z with
  | zero =>
    by_cases hxz : x = z
    · subst hxz
      have hdet1 : ((stepMat K ^ 0).submatrix x x).det = 1 := by
        have hid : (stepMat K ^ 0).submatrix x x = 1 := by
          ext a b
          simp only [pow_zero, Matrix.submatrix_apply, Matrix.one_apply, x.injective.eq_iff]
        rw [hid, Matrix.det_one]
      rw [hdet1]
      exact ⟨by decide, by simp⟩
    · have hne_rng : ∃ a : Fin k, x a ∉ Set.range z := by
        by_contra hsub
        push Not at hsub
        have hcard : (Finset.univ.image x).card = (Finset.univ.image z).card := by
          rw [Finset.card_image_of_injective _ x.injective,
            Finset.card_image_of_injective _ z.injective]
        have hfin_sub : Finset.univ.image x ⊆ Finset.univ.image z := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
          obtain ⟨b, hb⟩ := hsub a
          exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩
        have hfin_eq := Finset.eq_of_subset_of_card_le hfin_sub hcard.ge
        have hrange : Set.range x = Set.range z := by
          ext v
          simpa using congrArg (v ∈ ·) hfin_eq
        exact hxz (RelEmbedding.ext (congrFun (x.strictMono.eq_of_range_eq z.strictMono hrange)))
      obtain ⟨a, ha⟩ := hne_rng
      have hrow0 : ∀ b : Fin k, ((stepMat K ^ 0).submatrix x z) a b = 0 := fun b => by
        have hne : x a ≠ z b := fun h => ha ⟨b, h.symm⟩
        simp [pow_zero, hne]
      have hdet0 : ((stepMat K ^ 0).submatrix x z).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero a hrow0
      rw [hdet0]
      refine ⟨le_rfl, ?_⟩
      simp only [lt_self_iff_false, false_iff, not_forall, not_and]
      by_contra hall
      push Not at hall
      have heq : x = z := RelEmbedding.ext fun t => Fin.ext (by have := hall t; omega)
      exact hxz heq
  | succ m ih =>
    have hmul : (stepMat K ^ (m + 1)).submatrix x z =
        ((stepMat K ^ m).submatrix x id) * ((stepMat K).submatrix id z) := by
      ext a b
      rw [Matrix.submatrix_apply, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      rfl
    rw [hmul, det_mul_eq_sum_orderEmb]
    have hterm : ∀ y : Fin k ↪o Fin K,
        0 ≤ (((stepMat K ^ m).submatrix x id).submatrix id y).det *
            (((stepMat K).submatrix id z).submatrix y id).det ∧
        (0 < (((stepMat K ^ m).submatrix x id).submatrix id y).det *
            (((stepMat K).submatrix id z).submatrix y id).det ↔
          (∀ t, (x t).1 ≤ (y t).1 ∧ (y t).1 ≤ (x t).1 + m) ∧
          (∀ t, (y t).1 ≤ (z t).1 ∧ (z t).1 ≤ (y t).1 + 1)) := by
      intro y
      have heq1 : ((stepMat K ^ m).submatrix x id).submatrix id y = (stepMat K ^ m).submatrix x y := rfl
      have heq2 : ((stepMat K).submatrix id z).submatrix y id = (stepMat K).submatrix y z := rfl
      rw [heq1, heq2, stepMat_minor_eq y z]
      obtain ⟨hnonneg, hpos⟩ := ih x y
      by_cases hyz : ∀ t : Fin k, (y t).1 ≤ (z t).1 ∧ (z t).1 ≤ (y t).1 + 1
      · split_ifs
        rw [mul_one]
        exact ⟨hnonneg, ⟨fun h => ⟨hpos.mp h, hyz⟩, fun ⟨h1, _⟩ => hpos.mpr h1⟩⟩
      · split_ifs
        rw [mul_zero]
        exact ⟨le_rfl, ⟨fun h => absurd h (by decide), fun ⟨_, h2⟩ => absurd h2 hyz⟩⟩
    refine ⟨Finset.sum_nonneg fun y _ => (hterm y).1, ?_⟩
    constructor
    · intro hsum_pos
      by_contra hnot
      have hall0 : ∀ y ∈ (Finset.univ : Finset (Fin k ↪o Fin K)),
          (((stepMat K ^ m).submatrix x id).submatrix id y).det *
            (((stepMat K).submatrix id z).submatrix y id).det = 0 := by
        intro y _
        obtain ⟨hn, hp⟩ := hterm y
        have hnotpos : ¬ (0 < (((stepMat K ^ m).submatrix x id).submatrix id y).det *
            (((stepMat K).submatrix id z).submatrix y id).det) := by
          intro hpos_y
          obtain ⟨hxy, hyz⟩ := hp.mp hpos_y
          exact hnot fun t => ⟨(hxy t).1.trans (hyz t).1, by have := (hxy t).2; have := (hyz t).2; omega⟩
        omega
      rw [Finset.sum_eq_zero hall0] at hsum_pos
      exact lt_irrefl _ hsum_pos
    · intro hcond
      let yfun : Fin k → Fin K := fun t =>
        ⟨min (z t).1 ((x t).1 + m), lt_of_le_of_lt (min_le_left _ _) (z t).2⟩
      have hy_mono : StrictMono yfun := by
        intro a b hab
        have hza : (z a).1 < (z b).1 := Fin.lt_def.mp (z.strictMono hab)
        have hxa : (x a).1 < (x b).1 := Fin.lt_def.mp (x.strictMono hab)
        exact Fin.mk_lt_mk.mpr (lt_min (lt_of_le_of_lt (min_le_left _ _) hza)
          (lt_of_le_of_lt (min_le_right _ _) (by omega)))
      let y : Fin k ↪o Fin K := ⟨⟨yfun, hy_mono.injective⟩, hy_mono.le_iff_le⟩
      have hy_pos : 0 < (((stepMat K ^ m).submatrix x id).submatrix id y).det *
          (((stepMat K).submatrix id z).submatrix y id).det := by
        refine (hterm y).2.mpr ⟨fun t => ?_, fun t => ?_⟩
        · have h := hcond t
          dsimp [y, yfun]
          exact ⟨le_min h.1 (by omega), min_le_right _ _⟩
        · have h := hcond t
          dsimp [y, yfun]
          exact ⟨min_le_left _ _, by omega⟩
      exact Finset.sum_pos' (fun u _ => (hterm u).1) ⟨y, Finset.mem_univ _, hy_pos⟩

/-- Every `k × k` minor of `vernierKernel H` on strictly increasing integer tuples is `> 0`
    iff all aligned pairs satisfy `|x t - y t| ≤ H`, and `≥ 0` unconditionally. -/
theorem vernierKernel_minor_pos_iff (H k : ℕ) (x y : Fin k ↪o ℕ) :
    0 ≤ (Matrix.of fun a b => vernierKernel H (x a) (y b)).det ∧
      (0 < (Matrix.of fun a b => vernierKernel H (x a) (y b)).det ↔
        ∀ t : Fin k, Int.natAbs (((x t : ℕ) : ℤ) - ((y t : ℕ) : ℤ)) ≤ H) := by
  let K : ℕ := (Finset.univ.sup x) + (Finset.univ.sup y) + H + 1
  let xFin : Fin k ↪o Fin K :=
    ⟨⟨fun t => ⟨x t, lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ t)) (by omega)⟩,
      fun a b h => x.injective (congrArg Fin.val h)⟩,
      fun {a b} => x.le_iff_le⟩
  let zFin : Fin k ↪o Fin K :=
    ⟨⟨fun t => ⟨y t + H, lt_of_le_of_lt (Nat.add_le_add_right (Finset.le_sup (Finset.mem_univ t)) H) (by omega)⟩,
      fun a b h => y.injective (by have := congrArg Fin.val h; dsimp at this; omega)⟩,
      fun {a b} => by change y a + H ≤ y b + H ↔ a ≤ b; simp [y.le_iff_le]⟩
  have hsub : (Matrix.of fun a b => vernierKernel H (x a) (y b)) =
      (stepMat K ^ (2 * H)).submatrix xFin zFin := by
    ext a b
    rw [Matrix.of_apply, Matrix.submatrix_apply, stepMat_pow_apply]
    change vernierKernel H (x a) (y b) =
      if x a ≤ y b + H ∧ y b + H ≤ x a + 2 * H then ↑((2 * H).choose ((y b + H) - x a)) else 0
    unfold vernierKernel
    by_cases h : Int.natAbs ((x a : ℤ) - (y b : ℤ)) ≤ H
    · have h2 : (x a ≤ y b + H ∧ y b + H ≤ x a + 2 * H) := by omega
      simp only [h, h2, ↓reduceIte]
      congr 2
      omega
    · have h2 : ¬ (x a ≤ y b + H ∧ y b + H ≤ x a + 2 * H) := by omega
      simp only [h, h2, ↓reduceIte]
  rw [hsub]
  obtain ⟨hnn, hpos⟩ := stepMat_pow_minor_pos_iff K (2 * H) k xFin zFin
  refine ⟨hnn, hpos.trans ?_⟩
  constructor
  · intro h t
    have ht1 := (h t).1
    have ht2 := (h t).2
    change x t ≤ y t + H at ht1
    change y t + H ≤ x t + 2 * H at ht2
    omega
  · intro h t
    have ht := h t
    change x t ≤ y t + H ∧ y t + H ≤ x t + 2 * H
    omega

/-- **Exact Matrix Rank Theorem (`REPORT.md`):**
    The `ℂ`-rank of `vernierIdxMatrix ℂ H I J` equals the maximum size of a radius-`H` matching! -/
theorem vernierIdxMatrix_rank_eq_maxRadiusMatching (H : ℕ) (I J : Finset ℕ) :
    (vernierIdxMatrix ℂ H I J).rank = maxRadiusMatching H I J := by
  classical
  refine le_antisymm ?_ ?_
  · -- Upper bound: rank ≤ maxRadiusMatching via Hall witness `S ⊆ I`.
    obtain ⟨S, hS_sub, hS_eq⟩ := exists_hall_witness H I J
    let A := vernierIdxMatrix ℂ H I J
    let W₁ : Submodule ℂ (J → ℂ) := Submodule.span ℂ (A.row '' {i : I | i.1 ∉ S})
    let W₂ : Submodule ℂ (J → ℂ) := Submodule.span ℂ (A.row '' {i : I | i.1 ∈ S})
    have hspan_le : Submodule.span ℂ (Set.range A.row) ≤ W₁ ⊔ W₂ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.1 ∈ S
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩)
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hrank_le : A.rank ≤ Module.finrank ℂ W₁ + Module.finrank ℂ W₂ := by
      rw [Matrix.rank_eq_finrank_span_row A]
      exact (Submodule.finrank_mono hspan_le).trans (Submodule.finrank_add_le_finrank_add_finrank W₁ W₂)
    have hW₁ : Module.finrank ℂ W₁ ≤ (I \ S).card := by
      let f : {i : I // i.1 ∉ S} → (J → ℂ) := fun i => A.row i.1
      have hset : A.row '' {i : I | i.1 ∉ S} = Set.range f := by
        ext v; simp [f]
      have hle_card : Module.finrank ℂ (Submodule.span ℂ (Set.range f)) ≤
          Fintype.card {i : I // i.1 ∉ S} := by
        simpa [Set.finrank] using finrank_range_le_card (R := ℂ) f
      have hcard_eq : Fintype.card {i : I // i.1 ∉ S} = (I \ S).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_of_bijective
          (f := fun i : {i : I // i.1 ∉ S} =>
            (⟨i.1.1, Finset.mem_sdiff.mpr ⟨i.1.2, i.2⟩⟩ : ↥(I \ S))) ?_
        constructor
        · rintro ⟨⟨a, ha⟩, hna⟩ ⟨⟨b, hb⟩, hnb⟩ heq
          have : a = b := congrArg Subtype.val heq
          subst this; rfl
        · rintro ⟨a, ha⟩
          rw [Finset.mem_sdiff] at ha
          exact ⟨⟨⟨a, ha.1⟩, ha.2⟩, rfl⟩
      rw [show W₁ = Submodule.span ℂ (Set.range f) by rw [← hset]]
      exact hle_card.trans hcard_eq.le
    have hW₂ : Module.finrank ℂ W₂ ≤ (radiusNbr H J S).card := by
      let N := radiusNbr H J S
      let e : {j : J // j.1 ∈ N} → (J → ℂ) := fun j => Pi.single j.1 1
      have hsub_span : W₂ ≤ Submodule.span ℂ (Set.range e) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        have hdecomp : A.row i = ∑ j : {j : J // j.1 ∈ N}, A i j.1 • e j := by
          ext k
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply,
            Matrix.row_apply]
          by_cases hk : k.1 ∈ N
          · rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp
            · intro j _ hj
              have hne : k ≠ j.1 := fun h => hj (Subtype.ext h.symm)
              simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hzero : A i k = 0 := by
              have hnot : ¬ Int.natAbs ((i.1 : ℤ) - (k.1 : ℤ)) ≤ H := fun h =>
                hk (Finset.mem_filter.mpr ⟨k.2, i.1, hi, h⟩)
              have hk0 : vernierKernel H i.1 k.1 = 0 := by
                rw [← not_ne_iff]
                exact (vernierKernel_ne_zero_iff H i.1 k.1).not.mpr hnot
              change (vernierKernel H i.1 k.1 : ℂ) = 0
              rw [hk0, Int.cast_zero]
            rw [hzero]
            symm
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : k ≠ j.1 := fun h => hk (h.symm ▸ j.2)
            simp [hne]
        rw [hdecomp]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hle_card : Module.finrank ℂ (Submodule.span ℂ (Set.range e)) ≤
          Fintype.card {j : J // j.1 ∈ N} := by
        simpa [Set.finrank] using finrank_range_le_card (R := ℂ) e
      have hcard_eq : Fintype.card {j : J // j.1 ∈ N} = N.card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_of_bijective
          (f := fun j : {j : J // j.1 ∈ N} => (⟨j.1.1, j.2⟩ : ↥N)) ?_
        constructor
        · rintro ⟨⟨a, ha⟩, hna⟩ ⟨⟨b, hb⟩, hnb⟩ heq
          have : a = b := congrArg Subtype.val heq
          subst this; rfl
        · rintro ⟨a, ha⟩
          exact ⟨⟨⟨a, (Finset.mem_filter.mp ha).1⟩, ha⟩, rfl⟩
      exact (Submodule.finrank_mono hsub_span).trans (hle_card.trans hcard_eq.le)
    have hIS : (I \ S).card + S.card = I.card := by
      have := Finset.card_sdiff_add_card_eq_card hS_sub
      exact this
    change A.rank ≤ maxRadiusMatching H I J
    omega
  · -- Lower bound: maxRadiusMatching ≤ rank via positive minor + `Matrix.rank_of_det_ne_zero`.
    obtain ⟨Mmax, hMmax, hMc⟩ := exists_maxRadiusMatching H I J
    rw [← hMc]
    obtain ⟨p, n, hpI, hnJ, hdist⟩ := exists_monotone_of_radiusMatching hMmax
    let A := vernierIdxMatrix ℂ H I J
    let pI : Fin Mmax.card → I := fun t => ⟨p t, hpI t⟩
    let nJ : Fin Mmax.card → J := fun t => ⟨n t, hnJ t⟩
    let E₁ : Matrix (Fin Mmax.card) I ℂ := Matrix.of fun t i => if i = pI t then 1 else 0
    let E₂ : Matrix J (Fin Mmax.card) ℂ := Matrix.of fun j t => if j = nJ t then 1 else 0
    have hsub_mul : A.submatrix pI nJ = E₁ * A * E₂ := by
      ext a b
      rw [Matrix.submatrix_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (nJ b)]
      · simp only [E₂, Matrix.of_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
        rw [Finset.sum_eq_single (pI a)]
        · simp [E₁]
        · intro i _ hi; simp [E₁, hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j _ hj; simp [E₂, hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hdet_int : 0 < (Matrix.of fun a b => vernierKernel H (p a) (n b)).det :=
      ((vernierKernel_minor_pos_iff H Mmax.card p n).2).mpr hdist
    have hdet_C : (A.submatrix pI nJ).det ≠ 0 := by
      have hcast : (A.submatrix pI nJ) =
          (Int.castRingHom ℂ).mapMatrix (Matrix.of fun a b => vernierKernel H (p a) (n b)) := by
        ext a b; rfl
      rw [hcast, ← RingHom.map_det (Int.castRingHom ℂ)]
      exact Int.cast_ne_zero.mpr hdet_int.ne'
    have hrank_sub : (A.submatrix pI nJ).rank = Mmax.card := by
      rw [Matrix.rank_of_det_ne_zero hdet_C, Fintype.card_fin]
    calc
      Mmax.card = (A.submatrix pI nJ).rank := hrank_sub.symm
      _ = (E₁ * A * E₂).rank := by rw [hsub_mul]
      _ ≤ (E₁ * A).rank := Matrix.rank_mul_le_left _ _
      _ ≤ A.rank := Matrix.rank_mul_le_right _ _

/-- Equal-rank transfer for `vernierBandMatrix` on odd denominator sets (`q ↦ q / 2` is injective). -/
theorem vernierBandMatrix_rank_eq_maxRadiusMatching (H : ℕ) (P N : Finset ℕ)
    (hPodd : ∀ q ∈ P, Odd q) (hNodd : ∀ r ∈ N, Odd r) :
    (vernierBandMatrix H P N).rank = maxRadiusMatching H (P.image (· / 2)) (N.image (· / 2)) := by
  have hinjP : ∀ a ∈ P, ∀ b ∈ P, a / 2 = b / 2 → a = b := fun a ha b hb heq => by
    rcases hPodd a ha with ⟨u, rfl⟩
    rcases hPodd b hb with ⟨v, rfl⟩
    have : u = v := by omega
    subst this; rfl
  have hinjN : ∀ a ∈ N, ∀ b ∈ N, a / 2 = b / 2 → a = b := fun a ha b hb heq => by
    rcases hNodd a ha with ⟨u, rfl⟩
    rcases hNodd b hb with ⟨v, rfl⟩
    have : u = v := by omega
    subst this; rfl
  let I := P.image (· / 2)
  let J := N.image (· / 2)
  let A := vernierBandMatrix H P N
  let B := vernierIdxMatrix ℂ H I J
  -- Rank equivalence via invertible permutation matrices on finite row/col bijections.
  have eP_bij : Function.Bijective (fun p : P => (⟨p.1 / 2, Finset.mem_image_of_mem _ p.2⟩ : I)) :=
    ⟨fun a b h => Subtype.ext (hinjP a.1 a.2 b.1 b.2 (congrArg Subtype.val h)),
     fun ⟨i, hi⟩ => by rcases Finset.mem_image.mp hi with ⟨q, hq, rfl⟩; exact ⟨⟨q, hq⟩, rfl⟩⟩
  have eN_bij : Function.Bijective (fun n : N => (⟨n.1 / 2, Finset.mem_image_of_mem _ n.2⟩ : J)) :=
    ⟨fun a b h => Subtype.ext (hinjN a.1 a.2 b.1 b.2 (congrArg Subtype.val h)),
     fun ⟨j, hj⟩ => by rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩⟩
  let eP : P ≃ I := Equiv.ofBijective _ eP_bij
  let eN : N ≃ J := Equiv.ofBijective _ eN_bij
  have hsub : A = B.submatrix eP eN := by
    ext p n; rfl
  -- Two-sided rank bounds via permutation matrices `E₁ * B * E₂ = A` and `E₁⁻¹ * A * E₂⁻¹ = B`:
  let L₁ : Matrix P I ℂ := Matrix.of fun p i => if i = eP p then 1 else 0
  let R₁ : Matrix J N ℂ := Matrix.of fun j n => if j = eN n then 1 else 0
  let L₂ : Matrix I P ℂ := Matrix.of fun i p => if i = eP p then 1 else 0
  let R₂ : Matrix N J ℂ := Matrix.of fun n j => if j = eN n then 1 else 0
  have hA_eq : A = L₁ * B * R₁ := by
    ext p n
    rw [hsub, Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_eq_single (eN n)]
    · simp only [R₁, Matrix.of_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single (eP p)]
      · simp [L₁]
      · intro i _ hi; simp [L₁, hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hj; simp [R₁, hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hB_eq : B = L₂ * A * R₂ := by
    ext i j
    rw [hsub, Matrix.mul_apply, Finset.sum_eq_single (eN.symm j)]
    · simp only [R₂, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single (eP.symm i)]
      · simp [L₂]
      · intro p _ hp
        have hne : i ≠ eP p := fun h => hp (eP.symm_apply_eq.mpr h).symm
        simp [L₂, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro n _ hn
      have hne : j ≠ eN n := fun h => hn (eN.symm_apply_eq.mpr h).symm
      simp [R₂, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrank : A.rank = B.rank := by
    refine le_antisymm ?_ ?_
    · rw [hA_eq]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · rw [hB_eq]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [hrank]
  exact vernierIdxMatrix_rank_eq_maxRadiusMatching H I J

private lemma activeBand_odd {x : ℝ} {q : ℕ}
    (hq : q ∈ Ratioque.VernierPairingDirac.activeBand x) : Odd q := by
  rw [Ratioque.VernierPairingDirac.activeBand, Finset.mem_filter,
    Ratioque.VernierBridge.bandSet, Finset.mem_filter] at hq
  have hcop2 : Nat.Coprime q 2 := Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hq.1.2
  rw [Nat.odd_iff]
  by_contra hne
  have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
  have hd : 2 ∣ Nat.gcd q 2 := Nat.dvd_gcd h2 (dvd_refl 2)
  rw [hcop2.gcd_eq_one] at hd
  omega

/-- Direct Dirac-Fock nullity = unmatched count for `vernierBandMatrix` on `(posBand x, negBand x)`. -/
theorem diracKer_vernierBand_eq_unmatched (H : ℕ) {x : ℝ} (_hx : 2 ≤ x) :
    let P := Ratioque.VernierPairingDirac.posBand x
    let N := Ratioque.VernierPairingDirac.negBand x
    Module.finrank ℂ (LinearMap.ker (Ratioque.VernierPairingDirac.diracMatrix
      (vernierBandMatrix H P N)).mulVecLin) =
      P.card + N.card - 2 * maxRadiusMatching H (P.image (· / 2)) (N.image (· / 2)) := by
  intro P N
  rw [Ratioque.VernierPairingDirac.diracMatrix_finrank_ker,
    Fintype.card_coe, Fintype.card_coe,
    vernierBandMatrix_rank_eq_maxRadiusMatching H P N
      (fun q hq => activeBand_odd (Finset.mem_filter.mp hq).1)
      (fun r hr => activeBand_odd (Finset.mem_filter.mp hr).1)]

/-! ### 4. Offset-Averaged Block Inequality (`REPORT.md` Eq. 59) & RH Wiring -/

private lemma injOn_of_nodup_map {α β : Type*} [DecidableEq α] :
    ∀ (L : List α) (f : α → β), (L.map f).Nodup → (L.toFinset : Set α).InjOn f
  | [], _, _ => by simp
  | a :: t, f, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    intro x hx y hy hxy
    simp only [List.toFinset_cons, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      List.mem_toFinset] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exfalso; exact hnd.1 (List.mem_map.mpr ⟨y, hy, hxy.symm⟩)
    · exfalso; exact hnd.1 (List.mem_map.mpr ⟨x, hx, hxy⟩)
    · exact injOn_of_nodup_map t f hnd.2
        (Finset.mem_coe.mpr (List.mem_toFinset.mpr hx))
        (Finset.mem_coe.mpr (List.mem_toFinset.mpr hy)) hxy

private lemma list_map_fst_zip_eq {α β : Type*} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length → (l₁.zip l₂).map Prod.fst = l₁
  | [], [], _ => rfl
  | _ :: t₁, _ :: t₂, h => by simp [List.zip_cons_cons, list_map_fst_zip_eq t₁ t₂ (by simpa using h)]

private lemma list_map_snd_zip_eq {α β : Type*} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length → (l₁.zip l₂).map Prod.snd = l₂
  | [], [], _ => rfl
  | _ :: t₁, _ :: t₂, h => by simp [List.zip_cons_cons, list_map_snd_zip_eq t₁ t₂ (by simpa using h)]

/-- Exact signed block sum `S_f(t, h) = ∑_{q ∈ (Ioc t (t + h)) ∩ activeBand x} f q`. -/
def blockSignedSum (x : ℝ) (f : ℕ → ℤ) (t h : ℕ) : ℤ :=
  ∑ q ∈ (Finset.Ioc t (t + h)).filter (fun q => q ∈ Ratioque.VernierPairingDirac.activeBand x), f q

/-- Partitioning `[⌊x/2⌋, ⌊x⌋]` into width-`h` blocks at any phase offset `r < h` pairs all but
    at most `2*h` end elements + block sums `∑ |S_f(L + r + m*h, h)|` within radius `H` (`h ≤ H`). -/
theorem unmatched_le_phase_block_sum {x : ℝ} (_hx : 2 ≤ x) (f : ℕ → ℤ)
    (hf : ∀ q ∈ Ratioque.VernierPairingDirac.activeBand x, f q = 1 ∨ f q = -1)
    {h H : ℕ} (hh : 0 < h) (hhH : h ≤ H) (r : ℕ) (hr : r < h) :
    let band := Ratioque.VernierPairingDirac.activeBand x
    let P := band.filter fun q => f q = 1
    let N := band.filter fun q => f q = -1
    let L := ⌊x / 2⌋₊
    let U := ⌊x⌋₊
    let Mmax := maxRadiusMatching H (P.image (· / 2)) (N.image (· / 2))
    let numFull := (U - (L + r)) / h
    ((P.card + N.card - 2 * Mmax : ℕ) : ℤ) ≤
      2 * (h : ℤ) + ∑ m ∈ Finset.range numFull, |blockSignedSum x f (L + r + m * h) h| := by
  intro band P N L U Mmax numFull
  have hsub_band : band ⊆ Finset.Ioc L U := fun q hq => by
    dsimp [band] at hq
    rw [Ratioque.VernierPairingDirac.activeBand, Finset.mem_filter,
      Ratioque.VernierBridge.bandSet, Finset.mem_filter] at hq
    exact hq.1.1
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro q hp hn
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hn).2
    omega
  have hunion : P ∪ N = band := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, P, N]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hq
      rcases hf q hq with h1 | h2
      · exact Or.inl ⟨hq, h1⟩
      · exact Or.inr ⟨hq, h2⟩
  have hcard_band : P.card + N.card = band.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Define full blocks `B m = (Ioc (L + r + m * h) (L + r + (m + 1) * h)) ∩ band`
  let B : ℕ → Finset ℕ := fun m =>
    (Finset.Ioc (L + r + m * h) (L + r + (m + 1) * h)).filter (fun q => q ∈ band)
  -- Helper: within any `B m`, match `min ((P ∩ B m).card) ((N ∩ B m).card)` pairs cleanly.
  have hB_pair : ∀ m : ℕ, ∃ Mm : Finset (ℕ × ℕ),
      IsRadiusMatching H ((P ∩ B m).image (· / 2)) ((N ∩ B m).image (· / 2)) Mm ∧
      Mm.card = min (P ∩ B m).card (N ∩ B m).card := by
    intro m
    let Pm := P ∩ B m
    let Nm := N ∩ B m
    let k := min Pm.card Nm.card
    let ps := (Pm.sort (· ≤ ·)).take k
    let ns := (Nm.sort (· ≤ ·)).take k
    have hps_len : ps.length = k := by
      dsimp [ps]
      rw [List.length_take, Pm.length_sort]
      exact min_eq_left (Nat.min_le_left _ _)
    have hns_len : ns.length = k := by
      dsimp [ns]
      rw [List.length_take, Nm.length_sort]
      exact min_eq_left (Nat.min_le_right _ _)
    let rawMm : List (ℕ × ℕ) := (ps.zip ns).map (fun e => (e.1 / 2, e.2 / 2))
    let Mm : Finset (ℕ × ℕ) := rawMm.toFinset
    have hinjP : ∀ a ∈ Pm, ∀ b ∈ Pm, a / 2 = b / 2 → a = b := fun a ha b hb heq => by
      have ha' := activeBand_odd (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).1
      have hb' := activeBand_odd (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).1
      rcases ha' with ⟨u, rfl⟩; rcases hb' with ⟨v, rfl⟩
      have : u = v := by omega
      subst this; rfl
    have hinjN : ∀ a ∈ Nm, ∀ b ∈ Nm, a / 2 = b / 2 → a = b := fun a ha b hb heq => by
      have ha' := activeBand_odd (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).1
      have hb' := activeBand_odd (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).1
      rcases ha' with ⟨u, rfl⟩; rcases hb' with ⟨v, rfl⟩
      have : u = v := by omega
      subst this; rfl
    have hps_nd : ps.Nodup := List.Pairwise.sublist (List.take_sublist _ _) (Pm.sort_nodup (· ≤ ·))
    have hns_nd : ns.Nodup := List.Pairwise.sublist (List.take_sublist _ _) (Nm.sort_nodup (· ≤ ·))
    have hzip_len : (ps.zip ns).length = k := by simp [hps_len, hns_len]
    have hfst_nd : (rawMm.map Prod.fst).Nodup := by
      have hmap : rawMm.map Prod.fst = ps.map (· / 2) := by
        calc rawMm.map Prod.fst
            = ((ps.zip ns).map Prod.fst).map (· / 2) := by
                simp only [rawMm, List.map_map]; rfl
          _ = ps.map (· / 2) := by
                rw [list_map_fst_zip_eq ps ns (hps_len.trans hns_len.symm)]
      rw [hmap]
      exact hps_nd.map_on fun a ha b hb =>
        hinjP a ((Pm.mem_sort _).mp (List.mem_of_mem_take ha))
              b ((Pm.mem_sort _).mp (List.mem_of_mem_take hb))
    have hsnd_nd : (rawMm.map Prod.snd).Nodup := by
      have hmap : rawMm.map Prod.snd = ns.map (· / 2) := by
        calc rawMm.map Prod.snd
            = ((ps.zip ns).map Prod.snd).map (· / 2) := by
                simp only [rawMm, List.map_map]; rfl
          _ = ns.map (· / 2) := by
                rw [list_map_snd_zip_eq ps ns (hps_len.trans hns_len.symm)]
      rw [hmap]
      exact hns_nd.map_on fun a ha b hb =>
        hinjN a ((Nm.mem_sort _).mp (List.mem_of_mem_take ha))
              b ((Nm.mem_sort _).mp (List.mem_of_mem_take hb))
    have hnd_Mm : rawMm.Nodup := List.Nodup.of_map Prod.fst hfst_nd
    refine ⟨Mm, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨⟨a, b⟩, hab, rfl⟩
        have ha_ps : a ∈ ps := (List.of_mem_zip hab).1
        have hb_ns : b ∈ ns := (List.of_mem_zip hab).2
        have ha_Pm : a ∈ Pm := (Pm.mem_sort _).mp (List.mem_of_mem_take ha_ps)
        have hb_Nm : b ∈ Nm := (Nm.mem_sort _).mp (List.mem_of_mem_take hb_ns)
        have ha_Bm := (Finset.mem_filter.mp (Finset.mem_inter.mp ha_Pm).2).1
        have hb_Bm := (Finset.mem_filter.mp (Finset.mem_inter.mp hb_Nm).2).1
        rw [Finset.mem_Ioc] at ha_Bm hb_Bm
        have hdist : Int.natAbs ((a / 2 : ℤ) - (b / 2 : ℤ)) ≤ H := by
          have ha_half : (a / 2 : ℕ) * 2 ≤ a ∧ a ≤ (a / 2 : ℕ) * 2 + 1 := ⟨Nat.div_mul_le_self _ 2, by omega⟩
          have hb_half : (b / 2 : ℕ) * 2 ≤ b ∧ b ≤ (b / 2 : ℕ) * 2 + 1 := ⟨Nat.div_mul_le_self _ 2, by omega⟩
          have heq_ring : (L + r + (m + 1) * h) = (L + r + m * h) + h := by ring
          omega
        exact ⟨Finset.mem_image_of_mem _ ha_Pm, Finset.mem_image_of_mem _ hb_Nm, hdist⟩
      · exact injOn_of_nodup_map rawMm Prod.fst hfst_nd
      · exact injOn_of_nodup_map rawMm Prod.snd hsnd_nd
    · rw [List.toFinset_card_of_nodup hnd_Mm]
      simp [rawMm, hzip_len, k, Pm, Nm]
  choose Mblk hMblk hMblk_card using hB_pair
  let Mtot : Finset (ℕ × ℕ) := (Finset.range numFull).biUnion Mblk
  have hB_disj : ∀ m₁ m₂, m₁ ≠ m₂ → Disjoint (B m₁) (B m₂) := by
    intro m₁ m₂ hne
    rw [Finset.disjoint_left]
    intro q h1 h2
    have h1' := Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1
    have h2' := Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : m₁ + 1 ≤ m₂ := hlt
      have : (m₁ + 1) * h ≤ m₂ * h := Nat.mul_le_mul_right h this
      omega
    · have : m₂ + 1 ≤ m₁ := hgt
      have : (m₂ + 1) * h ≤ m₁ * h := Nat.mul_le_mul_right h this
      omega
  have hMblk_disj : ∀ m₁ ∈ Finset.range numFull, ∀ m₂ ∈ Finset.range numFull,
      m₁ ≠ m₂ → Disjoint ((Mblk m₁).image Prod.fst) ((Mblk m₂).image Prod.fst) ∧
                 Disjoint ((Mblk m₁).image Prod.snd) ((Mblk m₂).image Prod.snd) := by
    intro m₁ _ m₂ _ hne
    have hBd := hB_disj m₁ m₂ hne
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨e₂, he₂, heq⟩
      have h1_img := (hMblk m₁).1 e₁ he₁
      have h2_img := (hMblk m₂).1 e₂ he₂
      rcases Finset.mem_image.mp h1_img.1 with ⟨q₁, hq₁, hq1eq⟩
      rcases Finset.mem_image.mp h2_img.1 with ⟨q₂, hq₂, hq2eq⟩
      have hq₁_odd := activeBand_odd (Finset.mem_filter.mp (Finset.mem_inter.mp hq₁).1).1
      have hq₂_odd := activeBand_odd (Finset.mem_filter.mp (Finset.mem_inter.mp hq₂).1).1
      rcases hq₁_odd with ⟨u₁, rfl⟩
      rcases hq₂_odd with ⟨u₂, rfl⟩
      have hq_eq : 2 * u₁ + 1 = 2 * u₂ + 1 := by omega
      rw [hq_eq] at hq₁
      exact Finset.disjoint_left.mp hBd (Finset.mem_inter.mp hq₁).2 (Finset.mem_inter.mp hq₂).2
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨e₂, he₂, heq⟩
      have h1_img := (hMblk m₁).1 e₁ he₁
      have h2_img := (hMblk m₂).1 e₂ he₂
      rcases Finset.mem_image.mp h1_img.2.1 with ⟨q₁, hq₁, hq1eq⟩
      rcases Finset.mem_image.mp h2_img.2.1 with ⟨q₂, hq₂, hq2eq⟩
      have hq₁_odd := activeBand_odd (Finset.mem_filter.mp (Finset.mem_inter.mp hq₁).1).1
      have hq₂_odd := activeBand_odd (Finset.mem_filter.mp (Finset.mem_inter.mp hq₂).1).1
      rcases hq₁_odd with ⟨u₁, rfl⟩
      rcases hq₂_odd with ⟨u₂, rfl⟩
      have hq_eq : 2 * u₁ + 1 = 2 * u₂ + 1 := by omega
      rw [hq_eq] at hq₁
      exact Finset.disjoint_left.mp hBd (Finset.mem_inter.mp hq₁).2 (Finset.mem_inter.mp hq₂).2
  have hMtot_valid : IsRadiusMatching H (P.image (· / 2)) (N.image (· / 2)) Mtot := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_biUnion.mp he with ⟨m, _, hm⟩
      obtain ⟨ha, hb, hc⟩ := (hMblk m).1 e hm
      rcases Finset.mem_image.mp ha with ⟨q₁, hq₁, hq1⟩
      rcases Finset.mem_image.mp hb with ⟨q₂, hq₂, hq2⟩
      exact ⟨hq1 ▸ Finset.mem_image_of_mem _ (Finset.mem_inter.mp hq₁).1,
        hq2 ▸ Finset.mem_image_of_mem _ (Finset.mem_inter.mp hq₂).1, hc⟩
    · intro e₁ he₁ e₂ he₂ heq
      rcases Finset.mem_biUnion.mp he₁ with ⟨m₁, hm₁, h1⟩
      rcases Finset.mem_biUnion.mp he₂ with ⟨m₂, hm₂, h2⟩
      by_cases hm : m₁ = m₂
      · subst hm; exact (hMblk m₁).2.1 h1 h2 heq
      · have hdisj_fst := (hMblk_disj m₁ hm₁ m₂ hm₂ hm).1
        have ha : e₁.1 ∈ (Mblk m₁).image Prod.fst := Finset.mem_image_of_mem _ h1
        have hb : e₂.1 ∈ (Mblk m₂).image Prod.fst := Finset.mem_image_of_mem _ h2
        rw [← heq] at hb
        exact False.elim (Finset.disjoint_left.mp hdisj_fst ha hb)
    · intro e₁ he₁ e₂ he₂ heq
      rcases Finset.mem_biUnion.mp he₁ with ⟨m₁, hm₁, h1⟩
      rcases Finset.mem_biUnion.mp he₂ with ⟨m₂, hm₂, h2⟩
      by_cases hm : m₁ = m₂
      · subst hm; exact (hMblk m₁).2.2 h1 h2 heq
      · have hdisj_snd := (hMblk_disj m₁ hm₁ m₂ hm₂ hm).2
        have ha : e₁.2 ∈ (Mblk m₁).image Prod.snd := Finset.mem_image_of_mem _ h1
        have hb : e₂.2 ∈ (Mblk m₂).image Prod.snd := Finset.mem_image_of_mem _ h2
        rw [← heq] at hb
        exact False.elim (Finset.disjoint_left.mp hdisj_snd ha hb)
  have hMblk_pair_disj : ∀ m₁ ∈ Finset.range numFull, ∀ m₂ ∈ Finset.range numFull,
      m₁ ≠ m₂ → Disjoint (Mblk m₁) (Mblk m₂) := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact Finset.disjoint_left.mp (hMblk_disj m₁ hm₁ m₂ hm₂ hne).1
      (Finset.mem_image_of_mem _ h1) (Finset.mem_image_of_mem _ h2)
  have hMtot_card : Mtot.card = ∑ m ∈ Finset.range numFull, min (P ∩ B m).card (N ∩ B m).card := by
    rw [Finset.card_biUnion hMblk_pair_disj]
    exact Finset.sum_congr rfl fun m _ => hMblk_card m
  have hMtot_le : Mtot.card ≤ Mmax := le_maxRadiusMatching hMtot_valid
  -- Accounting on `band`: union of `B m` plus at most `2 * h` edge points
  let Bunion := (Finset.range numFull).biUnion B
  have hBunion_sub : Bunion ⊆ band := by
    refine Finset.biUnion_subset.mpr fun m _ q hq => (Finset.mem_filter.mp hq).2
  have hBunion_card : Bunion.card = ∑ m ∈ Finset.range numFull, (B m).card :=
    Finset.card_biUnion fun m₁ _ m₂ _ hne => hB_disj m₁ m₂ hne
  have hrem_sub : band \ Bunion ⊆ Finset.Ioc L (L + r) ∪ Finset.Ioc (L + r + numFull * h) U := by
    intro q hq
    rw [Finset.mem_sdiff] at hq
    have hq_lu := Finset.mem_Ioc.mp (hsub_band hq.1)
    by_cases h1 : q ≤ L + r
    · exact Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hq_lu.1, h1⟩)
    · refine Finset.mem_union_right _ ?_
      rw [Finset.mem_Ioc]
      refine ⟨?_, hq_lu.2⟩
      by_contra hlt
      have hlt' : q ≤ L + r + numFull * h := not_lt.mp hlt
      let m := (q - (L + r) - 1) / h
      have hm_lt : m < numFull := by
        have hq_diff : q - (L + r) ≤ numFull * h := by omega
        have hpos : 1 ≤ q - (L + r) := by omega
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hdiv_rem : m * h + (q - (L + r) - 1) % h = q - (L + r) - 1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      have hmod_lt : (q - (L + r) - 1) % h < h := Nat.mod_lt _ hh
      have hmul_m : (m + 1) * h = m * h + h := by ring
      have hq_in_Bm : q ∈ B m := by
        rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨by omega, by omega⟩, hq.1⟩
      exact hq.2 (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt, hq_in_Bm⟩)
  have hrem_card : (band \ Bunion).card ≤ 2 * h := by
    have hU_sub : U - (L + r) < numFull * h + h := by
      have := Nat.lt_div_mul_add hh (a := U - (L + r))
      simpa [numFull] using this
    calc
      (band \ Bunion).card ≤ (Finset.Ioc L (L + r) ∪ Finset.Ioc (L + r + numFull * h) U).card :=
        Finset.card_le_card hrem_sub
      _ ≤ (Finset.Ioc L (L + r)).card + (Finset.Ioc (L + r + numFull * h) U).card :=
        Finset.card_union_le _ _
      _ ≤ r + (U - (L + r + numFull * h)) := by
        simp [Nat.card_Ioc]
      _ ≤ 2 * h := by omega
  have hband_split : band.card = Bunion.card + (band \ Bunion).card := by
    have := Finset.card_sdiff_add_card_eq_card hBunion_sub
    omega
  have hBm_eq : ∀ m : ℕ,
      ((B m).card : ℤ) - 2 * (min (P ∩ B m).card (N ∩ B m).card : ℤ) =
        |blockSignedSum x f (L + r + m * h) h| := by
    intro m
    have hdisj_m : Disjoint (P ∩ B m) (N ∩ B m) := hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hunion_m : (P ∩ B m) ∪ (N ∩ B m) = B m := by
      rw [← Finset.union_inter_distrib_right, hunion]
      exact Finset.inter_eq_right.mpr (fun q hq => (Finset.mem_filter.mp hq).2)
    have hcard_m : (B m).card = (P ∩ B m).card + (N ∩ B m).card := by
      conv_lhs => rw [← hunion_m]
      exact Finset.card_union_of_disjoint hdisj_m
    have hsum_m : blockSignedSum x f (L + r + m * h) h =
        ((P ∩ B m).card : ℤ) - ((N ∩ B m).card : ℤ) := by
      have hBm_def : blockSignedSum x f (L + r + m * h) h = ∑ q ∈ B m, f q := by
        simp only [blockSignedSum, B, band]
        congr 2
        ring
      rw [hBm_def]
      conv_lhs => rw [← hunion_m]
      rw [Finset.sum_union hdisj_m]
      have hp_sum : ∑ q ∈ P ∩ B m, f q = ((P ∩ B m).card : ℤ) := by
        have : ∀ q ∈ P ∩ B m, f q = 1 := fun q hq => (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).2
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hn_sum : ∑ q ∈ N ∩ B m, f q = -((N ∩ B m).card : ℤ) := by
        have : ∀ q ∈ N ∩ B m, f q = -1 := fun q hq => (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).2
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
      rw [hp_sum, hn_sum]
      ring
    rw [hsum_m, hcard_m]
    rcases le_total (P ∩ B m).card (N ∩ B m).card with hle | hge
    · have hleZ : ((P ∩ B m).card : ℤ) ≤ ((N ∩ B m).card : ℤ) := by exact_mod_cast hle
      rw [min_eq_left hleZ, abs_of_nonpos (by omega)]
      omega
    · have hgeZ : ((N ∩ B m).card : ℤ) ≤ ((P ∩ B m).card : ℤ) := by exact_mod_cast hge
      rw [min_eq_right hgeZ, abs_of_nonneg (by omega)]
      omega
  have hsum_eq : (Bunion.card : ℤ) - 2 * (Mtot.card : ℤ) =
      ∑ m ∈ Finset.range numFull, |blockSignedSum x f (L + r + m * h) h| := by
    rw [hBunion_card, hMtot_card]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => hBm_eq m
  have hle_unmatched : (P.card + N.card - 2 * Mmax : ℕ) ≤ band.card - 2 * Mtot.card := by
    rw [hcard_band]
    omega
  calc
    ((P.card + N.card - 2 * Mmax : ℕ) : ℤ) ≤ ((band.card - 2 * Mtot.card : ℕ) : ℤ) := by
      exact_mod_cast hle_unmatched
    _ ≤ (band.card : ℤ) - 2 * (Mtot.card : ℤ) := by
      rcases le_or_gt (2 * Mtot.card) band.card with hok | hbad
      · omega
      · have h0 : band.card - 2 * Mtot.card = 0 := Nat.sub_eq_zero_of_le hbad.le
        -- Actually `2 * Mtot.card ≤ band.card` since `Mtot` is a valid matching inside `band`!
        have hl : Mtot.card ≤ P.card :=
          (radiusMatching_card_le_left hMtot_valid).trans Finset.card_image_le
        have hr' : Mtot.card ≤ N.card :=
          (radiusMatching_card_le_right hMtot_valid).trans Finset.card_image_le
        have : 2 * Mtot.card ≤ band.card := by omega
        omega
    _ = ((band \ Bunion).card : ℤ) + ((Bunion.card : ℤ) - 2 * (Mtot.card : ℤ)) := by
      rw [hband_split]; push_cast; ring
    _ ≤ 2 * (h : ℤ) + ∑ m ∈ Finset.range numFull, |blockSignedSum x f (L + r + m * h) h| := by
      rw [hsum_eq]
      have : ((band \ Bunion).card : ℤ) ≤ 2 * (h : ℤ) := by exact_mod_cast hrem_card
      omega

/-- **Offset-averaged short-interval block inequality (`REPORT.md` Eq. 59):**
    `U_f(x) ≤ 2*h + (1/h) * ∑_{t ∈ Icc ⌊x/2⌋₊ (⌊x⌋₊ - h)} |S_f(t, h)|`. -/
theorem unmatched_le_offset_average {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℤ)
    (hf : ∀ q ∈ Ratioque.VernierPairingDirac.activeBand x, f q = 1 ∨ f q = -1)
    {h H : ℕ} (hh : 0 < h) (hhH : h ≤ H) :
    let band := Ratioque.VernierPairingDirac.activeBand x
    let P := band.filter fun q => f q = 1
    let N := band.filter fun q => f q = -1
    let L := ⌊x / 2⌋₊
    let U := ⌊x⌋₊
    let Mmax := maxRadiusMatching H (P.image (· / 2)) (N.image (· / 2))
    ((P.card + N.card - 2 * Mmax : ℕ) : ℝ) ≤
      2 * (h : ℝ) + (1 / (h : ℝ)) * ∑ t ∈ Finset.Icc L (U - h), (|blockSignedSum x f t h| : ℝ) := by
  intro band P N L U Mmax
  let U_sur : ℤ := ((P.card + N.card - 2 * Mmax : ℕ) : ℤ)
  have hsum_phases :
      (h : ℤ) * U_sur ≤
        (h : ℤ) * (2 * (h : ℤ)) +
        ∑ r ∈ Finset.range h,
          ∑ m ∈ Finset.range ((U - (L + r)) / h), |blockSignedSum x f (L + r + m * h) h| := by
    have hstep : ∀ r ∈ Finset.range h,
        U_sur ≤ 2 * (h : ℤ) + ∑ m ∈ Finset.range ((U - (L + r)) / h), |blockSignedSum x f (L + r + m * h) h| :=
      fun r hr => unmatched_le_phase_block_sum hx f hf hh hhH r (Finset.mem_range.mp hr)
    have hsum := Finset.sum_le_sum hstep
    simpa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using hsum
  -- Embed `(r, m)` injectively into `Finset.Icc L (U - h)` via `t = L + r + m * h`.
  let rowSet : ℕ → Finset (ℕ × ℕ) := fun r =>
    (Finset.range ((U - (L + r)) / h)).image fun m => (r, m)
  let idxSet : Finset (ℕ × ℕ) := (Finset.range h).biUnion rowSet
  let τ : ℕ × ℕ → ℕ := fun rm => L + rm.1 + rm.2 * h
  have hmem_idx : ∀ rm ∈ idxSet,
      rm.1 < h ∧ rm.2 < (U - (L + rm.1)) / h := by
    intro rm hrm
    rcases Finset.mem_biUnion.mp hrm with ⟨r, hr, hrm'⟩
    rcases Finset.mem_image.mp hrm' with ⟨m, hm, rfl⟩
    exact ⟨Finset.mem_range.mp hr, Finset.mem_range.mp hm⟩
  have hτ_inj : Set.InjOn τ (idxSet : Set (ℕ × ℕ)) := by
    rintro ⟨r₁, m₁⟩ h1 ⟨r₂, m₂⟩ h2 heq
    have hr1' : r₁ < h := (hmem_idx (r₁, m₁) h1).1
    have hr2' : r₂ < h := (hmem_idx (r₂, m₂) h2).1
    have hdiff : r₁ + m₁ * h = r₂ + m₂ * h := by
      change L + r₁ + m₁ * h = L + r₂ + m₂ * h at heq
      omega
    have hmod : r₁ = r₂ := by
      have := congrArg (· % h) hdiff
      simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1', Nat.mod_eq_of_lt hr2'] using this
    subst hmod
    have hm : m₁ = m₂ := Nat.eq_of_mul_eq_mul_right hh (by omega)
    subst hm; rfl
  have hτ_maps : ∀ rm ∈ idxSet, τ rm ∈ Finset.Icc L (U - h) := by
    intro ⟨r, m⟩ hrm
    have hm_lt : m < (U - (L + r)) / h := (hmem_idx (r, m) hrm).2
    have hmul : (m + 1) * h ≤ U - (L + r) := by
      have h1 : m + 1 ≤ (U - (L + r)) / h := hm_lt
      calc (m + 1) * h ≤ ((U - (L + r)) / h) * h := Nat.mul_le_mul_right h h1
        _ ≤ U - (L + r) := Nat.div_mul_le_self _ _
    rw [Finset.mem_Icc]
    have : (m + 1) * h = m * h + h := by ring
    dsimp [τ]
    omega
  have hsum_idx :
      (∑ r ∈ Finset.range h,
        ∑ m ∈ Finset.range ((U - (L + r)) / h), |blockSignedSum x f (L + r + m * h) h|) =
      ∑ rm ∈ idxSet, |blockSignedSum x f (τ rm) h| := by
    have hrow_disj : (Finset.range h : Set ℕ).PairwiseDisjoint rowSet := by
      intro r₁ _ r₂ _ hne
      change Disjoint (rowSet r₁) (rowSet r₂)
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rcases Finset.mem_image.mp hy₁ with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨m₂, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
    symm
    rw [Finset.sum_biUnion hrow_disj]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_image (fun m₁ _ m₂ _ heq => congrArg Prod.snd heq)]
  have hsum_le_Icc :
      ∑ rm ∈ idxSet, |blockSignedSum x f (τ rm) h| ≤
        ∑ t ∈ Finset.Icc L (U - h), |blockSignedSum x f t h| := by
    let g : ℕ → ℤ := fun t => |blockSignedSum x f t h|
    calc
      ∑ rm ∈ idxSet, g (τ rm)
          = ∑ t ∈ idxSet.image τ, g t :=
        (Finset.sum_image (f := g) (g := τ) (fun a ha b hb heq => hτ_inj ha hb heq)).symm
      _ ≤ ∑ t ∈ Finset.Icc L (U - h), g t := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨rm, hrm, rfl⟩
        exact hτ_maps rm hrm
  have htot_Z : (h : ℤ) * U_sur ≤
      (h : ℤ) * (2 * (h : ℤ)) + ∑ t ∈ Finset.Icc L (U - h), |blockSignedSum x f t h| := by
    rw [hsum_idx] at hsum_phases
    linarith [hsum_le_Icc]
  have htot_R : (h : ℝ) * (U_sur : ℝ) ≤
      (h : ℝ) * (2 * (h : ℝ)) + ∑ t ∈ Finset.Icc L (U - h), (|blockSignedSum x f t h| : ℝ) := by
    exact_mod_cast htot_Z
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  calc
    (U_sur : ℝ) = ((h : ℝ) * (U_sur : ℝ)) / (h : ℝ) := by field_simp [hh_pos.ne']
    _ ≤ ((h : ℝ) * (2 * (h : ℝ)) + ∑ t ∈ Finset.Icc L (U - h), (|blockSignedSum x f t h| : ℝ)) / (h : ℝ) :=
      div_le_div_of_nonneg_right htot_R hh_pos.le
    _ = 2 * (h : ℝ) + (1 / (h : ℝ)) * ∑ t ∈ Finset.Icc L (U - h), (|blockSignedSum x f t h| : ℝ) := by
      field_simp [hh_pos.ne']

/-- Conditional wiring to `RiemannHypothesis` from the Binomial Vernier matching surplus `U(x)`. -/
theorem riemannHypothesis_of_vernier_surplus_bound
    (H : ℝ → ℕ)
    (hU : ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ =>
        ((Ratioque.VernierPairingDirac.posBand x).card +
          (Ratioque.VernierPairingDirac.negBand x).card -
          2 * maxRadiusMatching (H x)
            ((Ratioque.VernierPairingDirac.posBand x).image (· / 2))
            ((Ratioque.VernierPairingDirac.negBand x).image (· / 2)) : ℕ) : ℝ → ℝ) =O[atTop]
      (fun x : ℝ => x ^ ((1 / 2 : ℝ) + ε))) :
    RiemannHypothesis := by
  refine Ratioque.VernierPairingDirac.riemannHypothesis_of_dirac_rank_bound
    (fun x => vernierBandMatrix (H x)
      (Ratioque.VernierPairingDirac.posBand x) (Ratioque.VernierPairingDirac.negBand x)) ?_
  intro ε hε
  obtain ⟨c, hc⟩ := (hU ε hε).bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨c, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hdisj : Disjoint (Ratioque.VernierPairingDirac.posBand x)
      (Ratioque.VernierPairingDirac.negBand x) := by
    rw [Finset.disjoint_left]
    intro q hp hn
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hn).2
    omega
  have hunion : Ratioque.VernierPairingDirac.posBand x ∪
      Ratioque.VernierPairingDirac.negBand x = Ratioque.VernierPairingDirac.activeBand x := by
    ext q
    simp only [Finset.mem_union, Ratioque.VernierPairingDirac.posBand,
      Ratioque.VernierPairingDirac.negBand, Finset.mem_filter,
      Ratioque.VernierPairingDirac.activeBand]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      have hmu := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr h.2
      rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp hmu with hm | hm
      · exact Or.inl ⟨h, hm⟩
      · exact Or.inr ⟨h, hm⟩
  have hcard : (Ratioque.VernierPairingDirac.posBand x).card +
      (Ratioque.VernierPairingDirac.negBand x).card =
      (Ratioque.VernierPairingDirac.activeBand x).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [vernierBandMatrix_rank_eq_maxRadiusMatching (H x)
    (Ratioque.VernierPairingDirac.posBand x) (Ratioque.VernierPairingDirac.negBand x)
    (fun q hq => activeBand_odd (Finset.mem_filter.mp hq).1)
    (fun r hr => activeBand_odd (Finset.mem_filter.mp hr).1)]
  rw [← hcard]
  exact hx

/-- Conditional wiring to `RiemannHypothesis` from the offset-averaged short-interval Möbius bound. -/
theorem riemannHypothesis_of_vernier_short_interval_average
    (h H : ℝ → ℕ) (hh : ∀ x : ℝ, 2 ≤ x → 0 < h x) (hhH : ∀ x : ℝ, 2 ≤ x → h x ≤ H x)
    (havg : ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ =>
        2 * (h x : ℝ) +
          (1 / (h x : ℝ)) *
            ∑ t ∈ Finset.Icc ⌊x / 2⌋₊ (⌊x⌋₊ - h x),
              (|blockSignedSum x (fun q => ArithmeticFunction.moebius q) t (h x)| : ℝ)) =O[atTop]
      (fun x : ℝ => x ^ ((1 / 2 : ℝ) + ε))) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_vernier_surplus_bound H ?_
  intro ε hε
  obtain ⟨c, hc⟩ := (havg ε hε).bound
  rw [Asymptotics.isBigO_iff]
  refine ⟨c, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hf : ∀ q ∈ Ratioque.VernierPairingDirac.activeBand x,
      ArithmeticFunction.moebius q = 1 ∨ ArithmeticFunction.moebius q = -1 := by
    intro q hq
    rw [Ratioque.VernierPairingDirac.activeBand, Finset.mem_filter] at hq
    exact ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hq.2)
  have hle := unmatched_le_offset_average hx2 (fun q => ArithmeticFunction.moebius q) hf
    (hh x hx2) (hhH x hx2)
  have hnorm_rhs : ‖2 * (h x : ℝ) + (1 / (h x : ℝ)) *
      ∑ t ∈ Finset.Icc ⌊x / 2⌋₊ (⌊x⌋₊ - h x),
        (|blockSignedSum x (fun q => ArithmeticFunction.moebius q) t (h x)| : ℝ)‖ =
      2 * (h x : ℝ) + (1 / (h x : ℝ)) *
        ∑ t ∈ Finset.Icc ⌊x / 2⌋₊ (⌊x⌋₊ - h x),
          (|blockSignedSum x (fun q => ArithmeticFunction.moebius q) t (h x)| : ℝ) := by
    apply Real.norm_of_nonneg
    have : 0 ≤ ∑ t ∈ Finset.Icc ⌊x / 2⌋₊ (⌊x⌋₊ - h x),
        (|blockSignedSum x (fun q => ArithmeticFunction.moebius q) t (h x)| : ℝ) :=
      Finset.sum_nonneg fun _ _ => by exact_mod_cast abs_nonneg _
    positivity
  rw [hnorm_rhs] at hx
  have hnorm_lhs : ‖(((Ratioque.VernierPairingDirac.posBand x).card +
      (Ratioque.VernierPairingDirac.negBand x).card -
      2 * maxRadiusMatching (H x)
        ((Ratioque.VernierPairingDirac.posBand x).image (· / 2))
        ((Ratioque.VernierPairingDirac.negBand x).image (· / 2)) : ℕ) : ℝ)‖ =
      (((Ratioque.VernierPairingDirac.posBand x).card +
        (Ratioque.VernierPairingDirac.negBand x).card -
        2 * maxRadiusMatching (H x)
          ((Ratioque.VernierPairingDirac.posBand x).image (· / 2))
          ((Ratioque.VernierPairingDirac.negBand x).image (· / 2)) : ℕ) : ℝ) :=
    Real.norm_of_nonneg (Nat.cast_nonneg _)
  -- Note: `posBand` and `negBand` filter `f q = 1` / `f q = -1` identically with `f = moebius`.
  rw [hnorm_lhs]
  simpa only [Ratioque.VernierPairingDirac.posBand, Ratioque.VernierPairingDirac.negBand] using le_trans hle hx

end Ratioque.VernierCoupling

#print axioms Ratioque.VernierCoupling.vernier_leftFlank_det
#print axioms Ratioque.VernierCoupling.vernier_leftFlank_abs_det
#print axioms Ratioque.VernierCoupling.exists_monotone_of_radiusMatching
#print axioms Ratioque.VernierCoupling.exists_hall_witness
#print axioms Ratioque.VernierCoupling.unmatched_eq_abs_diff_add_two_max_deficiency
#print axioms Ratioque.VernierCoupling.det_mul_eq_sum_orderEmb
#print axioms Ratioque.VernierCoupling.stepMat_pow_minor_pos_iff
#print axioms Ratioque.VernierCoupling.vernierKernel_minor_pos_iff
#print axioms Ratioque.VernierCoupling.vernierIdxMatrix_rank_eq_maxRadiusMatching
#print axioms Ratioque.VernierCoupling.vernierBandMatrix_rank_eq_maxRadiusMatching
#print axioms Ratioque.VernierCoupling.diracKer_vernierBand_eq_unmatched
#print axioms Ratioque.VernierCoupling.unmatched_le_offset_average
#print axioms Ratioque.VernierCoupling.riemannHypothesis_of_vernier_surplus_bound
#print axioms Ratioque.VernierCoupling.riemannHypothesis_of_vernier_short_interval_average
