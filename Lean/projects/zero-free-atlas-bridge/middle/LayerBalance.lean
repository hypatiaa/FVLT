import PrimePairSwap

open Finset PrimePairSwap

namespace LayerBalance

noncomputable section

/-- Number of prime factors (with multiplicity; equals ω(n) on squarefree n). -/
def layerOf (n : ℕ) : ℕ := ArithmeticFunction.cardFactors n

/-- Live elements in band (X/2, X] occupying layer k. -/
def layerSet (χ : QuadChar) (X k : ℕ) : Finset ℕ :=
  (liveSet χ X).filter fun n => layerOf n = k

/-- Signed layer total T_k(X) = ∑_{n ∈ S_k(X)} μ(n) χ(n). -/
def Tlayer (χ : QuadChar) (X k : ℕ) : ℝ :=
  ∑ n ∈ layerSet χ X k, term χ n

/-- Pure character layer sum C_k(X) = ∑_{n ∈ S_k(X)} χ(n). -/
def Clayer (χ : QuadChar) (X k : ℕ) : ℝ :=
  ∑ n ∈ layerSet χ X k, (χ.val n : ℝ)

/-- Layer-triangle bound B_χ(X) = ∑_{k ≤ X} |T_k(X)|. -/
def Bchi (χ : QuadChar) (X : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (X + 1), |Tlayer χ X k|

/-- Live cardinality D_χ(X) as a real number. -/
def Dchi (χ : QuadChar) (X : ℕ) : ℝ :=
  ((liveSet χ X).card : ℝ)

/-- Within-layer loss L_in(X) = D_χ(X) - B_χ(X). -/
def withinLoss (χ : QuadChar) (X : ℕ) : ℝ :=
  Dchi χ X - Bchi χ X

/-- Between-layer compensation L_btw(X) = B_χ(X) - |V_χ(X)|. -/
def betweenComp (χ : QuadChar) (X : ℕ) : ℝ :=
  Bchi χ X - |Vchi χ X|

/-- Bound cardFactors n ≤ n for all n (so all occupied layers lie in range (X + 1)). -/
lemma layerOf_le_self (n : ℕ) : layerOf n ≤ n := by
  unfold layerOf
  by_cases h0 : n = 0
  · subst h0; simp
  · have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList h0
    have hge2 : ∀ p ∈ n.primeFactorsList, 2 ≤ p := fun p hp =>
      (Nat.prime_of_mem_primeFactorsList hp).two_le
    have hpow_aux : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro hge
        simp only [List.length_cons, List.prod_cons, pow_succ]
        have ha : 2 ≤ a := hge a List.mem_cons_self
        have hl : 2 ^ l.length ≤ l.prod := ih fun p hp => hge p (List.mem_cons_of_mem a hp)
        calc 2 ^ l.length * 2 ≤ l.prod * 2 := Nat.mul_le_mul_right 2 hl
          _ ≤ l.prod * a := Nat.mul_le_mul_left l.prod ha
          _ = a * l.prod := Nat.mul_comm _ _
    have hpow : 2 ^ n.primeFactorsList.length ≤ n.primeFactorsList.prod := hpow_aux _ hge2
    have hlt : n.primeFactorsList.length < 2 ^ n.primeFactorsList.length :=
      Nat.lt_two_pow_self
    have hcf : ArithmeticFunction.cardFactors n = n.primeFactorsList.length :=
      ArithmeticFunction.cardFactors_apply
    omega

/-- 1. Exact layer sign identity: on layer k, μ(n) χ(n) = (-1)^k χ(n) and T_k = (-1)^k C_k. -/
theorem layer_term_eq_signed_chi (χ : QuadChar) (X k n : ℕ) (hn : n ∈ layerSet χ X k) :
    term χ n = (-1 : ℝ) ^ k * (χ.val n : ℝ) := by
  simp only [layerSet, liveSet, Finset.mem_filter, Finset.mem_Ioc] at hn
  obtain ⟨⟨_, hsq, hcop, _⟩, hlay⟩ := hn
  unfold term
  rw [ite_eq_left hcop, ArithmeticFunction.moebius_apply_of_squarefree hsq]
  unfold layerOf at hlay
  rw [hlay]
  push_cast
  rfl

theorem Tlayer_eq_signed_Clayer (χ : QuadChar) (X k : ℕ) :
    Tlayer χ X k = (-1 : ℝ) ^ k * Clayer χ X k := by
  unfold Tlayer Clayer
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn => layer_term_eq_signed_chi χ X k n hn

/-- Helper: liveSet partitions cleanly across layers k ∈ range (X + 1). -/
lemma sum_liveSet_eq_sum_layers (χ : QuadChar) (X : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ liveSet χ X, f n = ∑ k ∈ Finset.range (X + 1), ∑ n ∈ layerSet χ X k, f n := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := layerOf) (t := Finset.range (X + 1))]
  · rfl
  · intro n hn
    simp only [liveSet, Finset.mem_filter, Finset.mem_Ioc] at hn
    simp only [Finset.mem_range]
    have hle := layerOf_le_self n
    omega

lemma Vchi_eq_sum_liveSet (χ : QuadChar) (X : ℕ) :
    Vchi χ X = ∑ n ∈ liveSet χ X, term χ n := by
  unfold Vchi liveSet
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs with hl
  · rfl
  · unfold term isLive at *
    by_cases hcop : Nat.Coprime n 6
    · rw [ite_eq_left hcop]
      by_cases hsq : Squarefree n
      · have hx0 : χ.val n = 0 := by by_contra hc; exact hl ⟨hsq, hcop, hc⟩
        simp [hx0]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    · simp [hcop]

/-- 2. Exact sum identities for V_χ and D_χ across prime-occupation layers. -/
theorem Vchi_eq_sum_layers (χ : QuadChar) (X : ℕ) :
    Vchi χ X = ∑ k ∈ Finset.range (X + 1), Tlayer χ X k := by
  rw [Vchi_eq_sum_liveSet]
  exact sum_liveSet_eq_sum_layers χ X (term χ)

theorem Dchi_eq_sum_layers (χ : QuadChar) (X : ℕ) :
    Dchi χ X = ∑ k ∈ Finset.range (X + 1), ((layerSet χ X k).card : ℝ) := by
  unfold Dchi
  have h1 : ((liveSet χ X).card : ℝ) = ∑ _n ∈ liveSet χ X, (1 : ℝ) := by simp
  rw [h1, sum_liveSet_eq_sum_layers χ X (fun _ => (1 : ℝ))]
  apply Finset.sum_congr rfl
  intro k _
  simp

lemma term_abs_le_one (χ : QuadChar) (n : ℕ) : |term χ n| ≤ 1 := by
  unfold term
  split_ifs with hcop
  · rw [abs_mul]
    have hm : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      have hz : |ArithmeticFunction.moebius n| ≤ 1 := by
        by_cases hsq : Squarefree n
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
          rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk]; simp
          · rw [hk]; simp [pow_succ]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
      exact_mod_cast hz
    have hx : |(χ.val n : ℝ)| ≤ 1 := by
      rcases χ.val_cases n with h | h | h <;> simp [h]
    nlinarith [abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (χ.val n : ℝ)]
  · norm_num

lemma abs_Tlayer_le_card (χ : QuadChar) (X k : ℕ) :
    |Tlayer χ X k| ≤ ((layerSet χ X k).card : ℝ) := by
  unfold Tlayer
  calc |∑ n ∈ layerSet χ X k, term χ n|
      ≤ ∑ n ∈ layerSet χ X k, |term χ n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ layerSet χ X k, (1 : ℝ) := Finset.sum_le_sum fun n _ => term_abs_le_one χ n
    _ = ((layerSet χ X k).card : ℝ) := by simp

/-- 3. Exact two-step cancellation decomposition:
    D_χ - |V_χ| = L_in (within-layer loss) + L_btw (between-layer compensation), both ≥ 0. -/
theorem exact_layer_decomposition (χ : QuadChar) (X : ℕ) :
    Dchi χ X - |Vchi χ X| = withinLoss χ X + betweenComp χ X ∧
    0 ≤ withinLoss χ X ∧
    0 ≤ betweenComp χ X ∧
    |Vchi χ X| ≤ Bchi χ X ∧
    Bchi χ X ≤ Dchi χ X ∧
    withinLoss χ X = ∑ k ∈ Finset.range (X + 1), (((layerSet χ X k).card : ℝ) - |Tlayer χ X k|) := by
  have hV_le_B : |Vchi χ X| ≤ Bchi χ X := by
    rw [Vchi_eq_sum_layers]
    exact Finset.abs_sum_le_sum_abs _ _
  have hB_le_D : Bchi χ X ≤ Dchi χ X := by
    rw [Dchi_eq_sum_layers]
    exact Finset.sum_le_sum fun k _ => abs_Tlayer_le_card χ X k
  have hwin_eq : withinLoss χ X =
      ∑ k ∈ Finset.range (X + 1), (((layerSet χ X k).card : ℝ) - |Tlayer χ X k|) := by
    unfold withinLoss Bchi
    rw [Dchi_eq_sum_layers, Finset.sum_sub_distrib]
  refine ⟨by unfold withinLoss betweenComp; ring, by unfold withinLoss; linarith,
    by unfold betweenComp; linarith, hV_le_B, hB_le_D, hwin_eq⟩

/-- 4. Between-layer compensation vanishes whenever all layer totals are nonnegative (e.g. X ≤ H). -/
theorem between_layer_zero_of_nonneg (χ : QuadChar) (X : ℕ)
    (hnn : ∀ k ∈ Finset.range (X + 1), 0 ≤ Tlayer χ X k) :
    betweenComp χ X = 0 := by
  unfold betweenComp Bchi
  rw [Vchi_eq_sum_layers]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (X + 1), Tlayer χ X k := Finset.sum_nonneg hnn
  rw [abs_of_nonneg hsum_nn]
  have hcongr : ∑ k ∈ Finset.range (X + 1), |Tlayer χ X k| =
      ∑ k ∈ Finset.range (X + 1), Tlayer χ X k :=
    Finset.sum_congr rfl fun k hk => abs_of_nonneg (hnn k hk)
  linarith

/-- 5. Prime-pair swaps preserve layer k (cardFactors), so prime swaps bound B_χ (within-layer loss ONLY)! -/
lemma prime_swap_preserves_layer {p q n : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hd : p ∣ n) (hn0 : n ≠ 0) :
    layerOf ((n / p) * q) = layerOf n := by
  unfold layerOf
  have hdiv0 : n / p ≠ 0 := by
    intro hz
    have hm := Nat.div_mul_cancel hd
    rw [hz, zero_mul] at hm
    exact hn0 hm.symm
  have h1 : ArithmeticFunction.cardFactors ((n / p) * q) =
      ArithmeticFunction.cardFactors (n / p) + ArithmeticFunction.cardFactors q :=
    ArithmeticFunction.cardFactors_mul hdiv0 hq.ne_zero
  have h2 : ArithmeticFunction.cardFactors n =
      ArithmeticFunction.cardFactors (n / p) + ArithmeticFunction.cardFactors p := by
    conv_lhs => rw [← Nat.div_mul_cancel hd]
    exact ArithmeticFunction.cardFactors_mul hdiv0 hp.ne_zero
  rw [h1, h2, ArithmeticFunction.cardFactors_apply_prime hq,
    ArithmeticFunction.cardFactors_apply_prime hp]

lemma firstHit_swap_preserves_layer {χ : QuadChar} {P : List (ℕ × ℕ)} (hv : ValidPairs χ P)
    {n : ℕ} (hl : isLive χ n) {ab : ℕ × ℕ} (hh : firstHit P n = some ab) :
    layerOf (swapPair ab n) = layerOf n := by
  obtain ⟨hab_mem, hab_xor⟩ := firstHit_mem hh
  have hp1 : Nat.Prime ab.1 := (hv.primes ab.1 (List.mem_flatMap.mpr ⟨ab, hab_mem, by simp⟩)).1
  have hp2 : Nat.Prime ab.2 := (hv.primes ab.2 (List.mem_flatMap.mpr ⟨ab, hab_mem, by simp⟩)).1
  have hn0 : n ≠ 0 := hl.1.ne_zero
  unfold swapPair
  split_ifs with h1
  · exact prime_swap_preserves_layer hp1 hp2 h1 hn0
  · have h2 : ab.2 ∣ n := by
      by_contra hnb
      exact hab_xor (propext ⟨fun h => absurd h h1, fun h => absurd h hnb⟩)
    exact prime_swap_preserves_layer hp2 hp1 h2 hn0

def unhitLayer (χ : QuadChar) (P : List (ℕ × ℕ)) (X k : ℕ) : Finset ℕ :=
  (unhitSet χ P X).filter fun n => layerOf n = k

def exitLayer (χ : QuadChar) (P : List (ℕ × ℕ)) (X k : ℕ) : Finset ℕ :=
  (exitSet χ P X).filter fun n => layerOf n = k

def matchedLayer (χ : QuadChar) (P : List (ℕ × ℕ)) (X k : ℕ) : Finset ℕ :=
  (matchedSet χ P X).filter fun n => layerOf n = k

theorem layer_swap_exact_bound (χ : QuadChar) (P : List (ℕ × ℕ)) (hv : ValidPairs χ P) (X k : ℕ) :
    (∑ n ∈ matchedLayer χ P X k, term χ n = 0) ∧
    |Tlayer χ X k| ≤ ((unhitLayer χ P X k).card : ℝ) + ((exitLayer χ P X k).card : ℝ) := by
  have hmatch_zero : ∑ n ∈ matchedLayer χ P X k, term χ n = 0 := by
    apply sum_involution_neg (f := invFun P X)
    · intro n hn
      simp only [matchedLayer, matchedSet, Finset.mem_filter] at hn ⊢
      rcases hn with ⟨⟨hlive, hsome⟩, hlay⟩
      simp only [liveSet, Finset.mem_filter, Finset.mem_Ioc] at hlive
      unfold swapMap at hsome
      cases hfh : firstHit P n with
      | none => simp [hfh] at hsome
      | some ab =>
        simp only [hfh] at hsome
        split_ifs at hsome with hbd
        · have hin : invFun P X n = swapPair ab n := by simp [invFun, swapMap, hfh, hbd]
          rw [hin]
          obtain ⟨hl', _, hfh', hback, _⟩ := firstHit_swap_props hv hlive.2 hfh
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simp only [liveSet, Finset.mem_filter, Finset.mem_Ioc]; exact ⟨hbd, hl'⟩
          · simp [swapMap, hfh', hback, hlive.1.1, hlive.1.2]
          · rw [firstHit_swap_preserves_layer hv hlive.2 hfh]; exact hlay
        · simp at hsome
    · intro n hn
      simp only [matchedLayer, matchedSet, Finset.mem_filter] at hn
      rcases hn with ⟨⟨hlive, hsome⟩, _⟩
      simp only [liveSet, Finset.mem_filter, Finset.mem_Ioc] at hlive
      unfold swapMap at hsome
      cases hfh : firstHit P n with
      | none => simp [hfh] at hsome
      | some ab =>
        simp only [hfh] at hsome
        split_ifs at hsome with hbd
        · have hin : invFun P X n = swapPair ab n := by simp [invFun, swapMap, hfh, hbd]
          rw [hin]
          obtain ⟨_, _, hfh', hback, _⟩ := firstHit_swap_props hv hlive.2 hfh
          simp [invFun, swapMap, hfh', hback, hlive.1.1, hlive.1.2]
        · simp at hsome
    · intro n hn
      simp only [matchedLayer, matchedSet, Finset.mem_filter] at hn
      rcases hn with ⟨⟨hlive, hsome⟩, _⟩
      simp only [liveSet, Finset.mem_filter, Finset.mem_Ioc] at hlive
      unfold swapMap at hsome
      cases hfh : firstHit P n with
      | none => simp [hfh] at hsome
      | some ab =>
        simp only [hfh] at hsome
        split_ifs at hsome with hbd
        · have hin : invFun P X n = swapPair ab n := by simp [invFun, swapMap, hfh, hbd]
          rw [hin]
          exact (firstHit_swap_props hv hlive.2 hfh).2.2.2.2
        · simp at hsome
  have hdisj_ue : Disjoint (unhitLayer χ P X k) (exitLayer χ P X k) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [unhitLayer, exitLayer, unhitSet, exitSet, Finset.mem_filter] at h1 h2
    cases h : firstHit P n <;> simp [h] at h1 h2
  have hdisj_uem : Disjoint (unhitLayer χ P X k ∪ exitLayer χ P X k) (matchedLayer χ P X k) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_union, unhitLayer, exitLayer, matchedLayer,
      unhitSet, exitSet, matchedSet, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨⟨_, hnone⟩, _⟩ | ⟨⟨_, _, hnone⟩, _⟩
    · simp only [swapMap, Option.isNone_iff_eq_none.mp hnone] at h2; simp at h2
    · rw [Option.isNone_iff_eq_none.mp hnone] at h2; simp at h2
  have hunion : (unhitLayer χ P X k ∪ exitLayer χ P X k) ∪ matchedLayer χ P X k = layerSet χ X k := by
    ext n
    simp only [Finset.mem_union, unhitLayer, exitLayer, matchedLayer,
      unhitSet, exitSet, matchedSet, layerSet, Finset.mem_filter]
    constructor
    · rintro ((⟨⟨h, _⟩, hk⟩ | ⟨⟨h, _⟩, hk⟩) | ⟨⟨h, _⟩, hk⟩) <;> exact ⟨h, hk⟩
    · rintro ⟨hl, hk⟩
      cases hfh : firstHit P n with
      | none => exact Or.inl (Or.inl ⟨⟨hl, by simp⟩, hk⟩)
      | some ab =>
        cases hsm : swapMap P X n with
        | none => exact Or.inl (Or.inr ⟨⟨hl, by simp, by simp⟩, hk⟩)
        | some m => exact Or.inr ⟨⟨hl, by simp⟩, hk⟩
  have hTk_eq : Tlayer χ X k =
      (∑ n ∈ unhitLayer χ P X k, term χ n) + (∑ n ∈ exitLayer χ P X k, term χ n) := by
    unfold Tlayer
    rw [← hunion, Finset.sum_union hdisj_uem, Finset.sum_union hdisj_ue, hmatch_zero, add_zero]
  have habs_le : |Tlayer χ X k| ≤ ((unhitLayer χ P X k).card : ℝ) + ((exitLayer χ P X k).card : ℝ) := by
    rw [hTk_eq]
    have h1 : |∑ n ∈ unhitLayer χ P X k, term χ n| ≤ ((unhitLayer χ P X k).card : ℝ) := by
      calc |∑ n ∈ unhitLayer χ P X k, term χ n|
          ≤ ∑ n ∈ unhitLayer χ P X k, |term χ n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ unhitLayer χ P X k, (1 : ℝ) := Finset.sum_le_sum fun n _ => term_abs_le_one χ n
        _ = ((unhitLayer χ P X k).card : ℝ) := by simp
    have h2 : |∑ n ∈ exitLayer χ P X k, term χ n| ≤ ((exitLayer χ P X k).card : ℝ) := by
      calc |∑ n ∈ exitLayer χ P X k, term χ n|
          ≤ ∑ n ∈ exitLayer χ P X k, |term χ n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ exitLayer χ P X k, (1 : ℝ) := Finset.sum_le_sum fun n _ => term_abs_le_one χ n
        _ = ((exitLayer χ P X k).card : ℝ) := by simp
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  exact ⟨hmatch_zero, habs_le⟩

theorem Bchi_le_swap_unmatched (χ : QuadChar) (P : List (ℕ × ℕ)) (hv : ValidPairs χ P) (X : ℕ) :
    Bchi χ X ≤ ((unhitSet χ P X).card : ℝ) + ((exitSet χ P X).card : ℝ) := by
  have hunhit_sum : ((unhitSet χ P X).card : ℝ) =
      ∑ k ∈ Finset.range (X + 1), ((unhitLayer χ P X k).card : ℝ) := by
    have h1 : ((unhitSet χ P X).card : ℝ) = ∑ _n ∈ unhitSet χ P X, (1 : ℝ) := by simp
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := layerOf) (t := Finset.range (X + 1))]
    · apply Finset.sum_congr rfl; intro k _; simp [unhitLayer]
    · intro n hn
      simp only [unhitSet, liveSet, Finset.mem_filter, Finset.mem_Ioc] at hn
      simp only [Finset.mem_range]
      have hle := layerOf_le_self n; omega
  have hexit_sum : ((exitSet χ P X).card : ℝ) =
      ∑ k ∈ Finset.range (X + 1), ((exitLayer χ P X k).card : ℝ) := by
    have h1 : ((exitSet χ P X).card : ℝ) = ∑ _n ∈ exitSet χ P X, (1 : ℝ) := by simp
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := layerOf) (t := Finset.range (X + 1))]
    · apply Finset.sum_congr rfl; intro k _; simp [exitLayer]
    · intro n hn
      simp only [exitSet, liveSet, Finset.mem_filter, Finset.mem_Ioc] at hn
      simp only [Finset.mem_range]
      have hle := layerOf_le_self n; omega
  rw [hunhit_sum, hexit_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => (layer_swap_exact_bound χ P hv X k).2

/-- 6. Layer-1 prime character sum bound and quasi-GRH Mertens barrier from B_χ. -/
theorem prime_layer_le_Bchi (χ : QuadChar) (X : ℕ) (hX : 1 ≤ X) :
    |Tlayer χ X 1| ≤ Bchi χ X := by
  unfold Bchi
  exact Finset.single_le_sum (f := fun k => |Tlayer χ X k|) (fun k _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))

theorem dyadic_mertens_of_Bchi_bound
    (χ : QuadChar) (C_const θ : ℝ) (_hC : 0 ≤ C_const) (hθ : 0 < θ)
    (hB : ∀ X : ℕ, 1 ≤ X → Bchi χ X ≤ C_const * (X : ℝ) ^ θ) :
    ∀ N : ℕ, 1 ≤ N →
      |Mchi χ N| ≤ max 1 (C_const / (1 - (2 : ℝ) ^ (-θ))) * (N : ℝ) ^ θ := by
  set K : ℝ := max 1 (C_const / (1 - (2 : ℝ) ^ (-θ)))
  have h2pow_lt : (2 : ℝ) ^ (-θ) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_iff₀.mpr (Or.inr (Real.one_lt_rpow (by norm_num) hθ))
  have hdenom : 0 < 1 - (2 : ℝ) ^ (-θ) := by linarith
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_step : K * (2 : ℝ) ^ (-θ) + C_const ≤ K := by
    have hmul : C_const ≤ K * (1 - (2 : ℝ) ^ (-θ)) :=
      (div_le_iff₀ hdenom).mp (le_max_right _ _)
    linarith
  have hK_nn : 0 ≤ K := by linarith
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases h1 : N = 1
    · subst h1
      have hM1 : Mchi χ 1 = 1 := by unfold Mchi term; simp [χ.map_one]
      rw [hM1]; simp [hK1]
    · have hhalf_ge1 : 1 ≤ N / 2 := by omega
      have hhalf_lt : N / 2 < N := Nat.div_lt_self (by omega) (by norm_num)
      have hIH := ih (N / 2) hhalf_lt hhalf_ge1
      have hVle : |Vchi χ N| ≤ C_const * (N : ℝ) ^ θ :=
        (exact_layer_decomposition χ N).2.2.2.1.trans (hB N hN)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hhalf_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
        have : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 2
        linarith
      have hhalf_pow : ((N / 2 : ℕ) : ℝ) ^ θ ≤ (2 : ℝ) ^ (-θ) * (N : ℝ) ^ θ := by
        have hmono : ((N / 2 : ℕ) : ℝ) ^ θ ≤ ((N : ℝ) / 2) ^ θ :=
          Real.rpow_le_rpow (by positivity) hhalf_le hθ.le
        have hdiv : ((N : ℝ) / 2) ^ θ = (2 : ℝ) ^ (-θ) * (N : ℝ) ^ θ := by
          rw [div_eq_mul_inv, Real.mul_rpow hNpos.le (by positivity),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              mul_comm]
        linarith
      have htri : |Mchi χ N| ≤ |Mchi χ (N / 2)| + |Vchi χ N| := by
        have heq : Mchi χ N = Mchi χ (N / 2) + Vchi χ N := by linarith [Vchi_eq_Mchi_sub χ N]
        rw [heq]; exact abs_add_le _ _
      calc |Mchi χ N| ≤ |Mchi χ (N / 2)| + |Vchi χ N| := htri
        _ ≤ K * ((N / 2 : ℕ) : ℝ) ^ θ + C_const * (N : ℝ) ^ θ := add_le_add hIH hVle
        _ ≤ K * ((2 : ℝ) ^ (-θ) * (N : ℝ) ^ θ) + C_const * (N : ℝ) ^ θ := by gcongr
        _ = (K * (2 : ℝ) ^ (-θ) + C_const) * (N : ℝ) ^ θ := by ring
        _ ≤ K * (N : ℝ) ^ θ := by gcongr

#print axioms layer_term_eq_signed_chi
#print axioms Tlayer_eq_signed_Clayer
#print axioms Vchi_eq_sum_layers
#print axioms exact_layer_decomposition
#print axioms between_layer_zero_of_nonneg
#print axioms layer_swap_exact_bound
#print axioms Bchi_le_swap_unmatched
#print axioms prime_layer_le_Bchi
#print axioms dyadic_mertens_of_Bchi_bound

end
end LayerBalance
