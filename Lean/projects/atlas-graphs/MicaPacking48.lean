import Exponent47

open Finset PrimePairSwap Boundary45 Dilation46 Power46 Filter47 Exponent47

namespace MicaPacking48

noncomputable section

/-- Eligible squarefree integers in `[1, X]` coprime to `30 * 91 * 209`. -/
def okSet (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter Dilation46.ok

/-- Legal single-prime-exchange edge on `okSet X`: common cofactor `m`, distinct-character primes `p, q`. -/
def legalEdge (X a b : ℕ) : Prop :=
  a ∈ okSet X ∧ b ∈ okSet X ∧
  ∃ m p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ a = m * p ∧ b = m * q ∧ chi.val p = -chi.val q

/-- Any vertex-disjoint matching of legal single-prime-exchange edges on `okSet X` (all earlier matches free to move). -/
structure FullRewireMatching (X : ℕ) where
  left : Finset ℕ
  mate : ℕ → ℕ
  inj : Set.InjOn mate ↑left
  dis : Disjoint left (left.image mate)
  edge : ∀ a ∈ left, legalEdge X a (mate a)

/-- Unmatched vertices in `okSet X` under a full-rewiring matching `M`. -/
def unmatched (X : ℕ) (M : FullRewireMatching X) : Finset ℕ :=
  okSet X \ (M.left ∪ M.left.image M.mate)

/-- Unmatched population count `U(X, M)`. -/
def U (X : ℕ) (M : FullRewireMatching X) : ℕ :=
  (unmatched X M).card

/-- Layer `k = ω(n)` of `okSet X`. -/
def layer (X k : ℕ) : Finset ℕ :=
  (okSet X).filter fun n => n.primeFactors.card = k

/-- Signed sum `F_k(X)` in layer `k`. -/
def layerSum (X k : ℕ) : ℝ :=
  ∑ n ∈ layer X k, Dilation46.f n

/-- Layer-wise signed-imbalance lower bound `B_{χ₅}(X) = ∑_{k ≤ X} |F_k(X)|`. -/
def layerImbalance (X : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (X + 1), |layerSum X k|

lemma chi_ne_zero_of_cop5 {r : ℕ} (hcop5 : Nat.Coprime r 5) : chi.val r ≠ 0 := by
  intro h0
  have hmod : r % 5 = 0 := by
    change res (r % 5) = 0 at h0
    unfold res at h0
    by_cases h1 : r % 5 = 1 ∨ r % 5 = 4
    · rw [ite_eq_left h1] at h0; norm_num at h0
    · rw [ite_eq_right h1] at h0
      by_cases h2 : r % 5 = 0
      · exact h2
      · rw [ite_eq_right h2] at h0; norm_num at h0
  have h1 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hmod) dvd_rfl
  rw [hcop5.gcd_eq_one] at h1
  omega

lemma f_abs_le_one (n : ℕ) : |Dilation46.f n| ≤ 1 := by
  unfold Dilation46.f term
  split_ifs
  · have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      by_cases hs : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
        simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
        simp
    have hchi : |(chi.val n : ℝ)| ≤ 1 := by
      rcases chi.val_cases n with h | h | h <;> simp [h]
    rw [abs_mul]
    nlinarith [abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (chi.val n : ℝ)]
  · norm_num
  · norm_num

lemma legalEdge_opp {X a b : ℕ} (h : legalEdge X a b) :
    Dilation46.f b = -Dilation46.f a := by
  rcases h with ⟨ha, hb, m, p, q, hp, hq, rfl, rfl, hchi⟩
  have ha_ok : Dilation46.ok (m * p) := (Finset.mem_filter.mp ha).2
  have hb_ok : Dilation46.ok (m * q) := (Finset.mem_filter.mp hb).2
  have hcop_mp : Nat.Coprime m p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    exact hp.not_isUnit (ha_ok.1 p (Nat.mul_dvd_mul hdvd dvd_rfl))
  have hcop_mq : Nat.Coprime m q := by
    refine (hq.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    exact hq.not_isUnit (hb_ok.1 q (Nat.mul_dvd_mul hdvd dvd_rfl))
  have ha6 : Nat.Coprime (m * p) 6 := ha_ok.2.coprime_dvd_right (by decide)
  have hb6 : Nat.Coprime (m * q) 6 := hb_ok.2.coprime_dvd_right (by decide)
  unfold Dilation46.f term
  rw [ite_eq_left ha_ok, ite_eq_left hb_ok, ite_eq_left ha6, ite_eq_left hb6]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_mp]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_mq]
  rw [ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq]
  rw [chi.map_mul, chi.map_mul, hchi]
  push_cast
  ring

lemma legalEdge_same_omega {X a b : ℕ} (h : legalEdge X a b) :
    a.primeFactors.card = b.primeFactors.card := by
  rcases h with ⟨ha, hb, m, p, q, hp, hq, rfl, rfl, _⟩
  have ha_pos : 0 < m * p := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have hm_ne : m ≠ 0 := by intro hm0; simp [hm0] at ha_pos
  have ha_ok : Dilation46.ok (m * p) := (Finset.mem_filter.mp ha).2
  have hb_ok : Dilation46.ok (m * q) := (Finset.mem_filter.mp hb).2
  have hnp : ¬ p ∣ m := fun hdvd => hp.not_isUnit (ha_ok.1 p (Nat.mul_dvd_mul hdvd dvd_rfl))
  have hnq : ¬ q ∣ m := fun hdvd => hq.not_isUnit (hb_ok.1 q (Nat.mul_dvd_mul hdvd dvd_rfl))
  have hmp : (m * p).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hm_ne hp.ne_zero, hp.primeFactors, Finset.union_comm,
      Finset.singleton_union]
  have hmq : (m * q).primeFactors = insert q m.primeFactors := by
    rw [Nat.primeFactors_mul hm_ne hq.ne_zero, hq.primeFactors, Finset.union_comm,
      Finset.singleton_union]
  have hp_not : p ∉ m.primeFactors := by
    rw [Nat.mem_primeFactors]; intro hc; exact hnp hc.2.1
  have hq_not : q ∉ m.primeFactors := by
    rw [Nat.mem_primeFactors]; intro hc; exact hnq hc.2.1
  rw [hmp, hmq, Finset.card_insert_of_notMem hp_not, Finset.card_insert_of_notMem hq_not]

lemma matched_subset_okSet (X : ℕ) (M : FullRewireMatching X) :
    M.left ∪ M.left.image M.mate ⊆ okSet X := by
  intro x hx
  rcases Finset.mem_union.mp hx with hL | hR
  · exact (M.edge x hL).1
  · rcases Finset.mem_image.mp hR with ⟨a, ha, rfl⟩
    exact (M.edge a ha).2.1

/-- 1. Equal-vertex-cover lower bound on unmatched population (same weak-duality step as `Rematch47.coverLower`). -/
theorem cover_lower_bound (X : ℕ) (M : FullRewireMatching X) (C : Finset ℕ)
    (hC : ∀ a b, legalEdge X a b → a ∈ C ∨ b ∈ C) :
    M.left.card ≤ C.card ∧ (okSet X).card ≤ U X M + 2 * C.card := by
  have hle : M.left.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn (fun x => if x ∈ C then x else M.mate x)
    · intro x hx
      change (if x ∈ C then x else M.mate x) ∈ C
      split
      · assumption
      · exact (hC x (M.mate x) (M.edge x hx)).resolve_left (by assumption)
    · intro x hx y hy eq
      dsimp only at eq
      split_ifs at eq
      · exact eq
      · exact False.elim (Finset.disjoint_left.mp M.dis hx (eq.symm ▸ Finset.mem_image_of_mem M.mate hy))
      · exact False.elim (Finset.disjoint_left.mp M.dis hy (eq ▸ Finset.mem_image_of_mem M.mate hx))
      · exact M.inj hx hy eq
  have hsub := matched_subset_okSet X M
  have hcard_m : (M.left ∪ M.left.image M.mate).card = 2 * M.left.card := by
    rw [Finset.card_union_of_disjoint M.dis, Finset.card_image_of_injOn M.inj]
    omega
  have hcard_u : U X M + (M.left ∪ M.left.image M.mate).card = (okSet X).card := by
    unfold U unmatched
    exact Finset.card_sdiff_add_card_eq_card hsub
  exact ⟨hle, by omega⟩

/-- 2. Exact layer-wise signed-imbalance floor for ANY full-rewiring matching `M`. -/
theorem layer_sum_le_unmatched (X k : ℕ) (M : FullRewireMatching X) :
    |layerSum X k| ≤ (((unmatched X M).filter fun n => n.primeFactors.card = k).card : ℝ) := by
  let L_k := M.left.filter fun a => a.primeFactors.card = k
  let R_k := L_k.image M.mate
  let U_k := (unmatched X M).filter fun n => n.primeFactors.card = k
  have hR_eq : R_k = (M.left.image M.mate).filter fun b => b.primeFactors.card = k := by
    ext b
    simp only [R_k, L_k, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, hak⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, (legalEdge_same_omega (M.edge a ha)).symm.trans hak⟩
    · rintro ⟨⟨a, ha, rfl⟩, hbk⟩
      exact ⟨a, ⟨ha, (legalEdge_same_omega (M.edge a ha)).trans hbk⟩, rfl⟩
  have hdis_LR : Disjoint L_k R_k := by
    rw [hR_eq]
    exact M.dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdis_U : Disjoint (L_k ∪ R_k) U_k := by
    rw [Finset.disjoint_left]
    intro x hx hu
    have hu' := (Finset.mem_filter.mp hu).1
    unfold unmatched at hu'
    have hnot := (Finset.mem_sdiff.mp hu').2
    rcases Finset.mem_union.mp hx with hL | hR
    · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mp hL).1)
    · rw [hR_eq] at hR
      exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mp hR).1)
  have hpart : (L_k ∪ R_k) ∪ U_k = layer X k := by
    ext x
    rw [hR_eq]
    simp only [L_k, U_k, layer, unmatched, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ((⟨hL, hk⟩ | ⟨hR, hk⟩) | ⟨⟨hx, _⟩, hk⟩)
      · exact ⟨(matched_subset_okSet X M) (Finset.mem_union_left _ hL), hk⟩
      · exact ⟨(matched_subset_okSet X M) (Finset.mem_union_right _ hR), hk⟩
      · exact ⟨hx, hk⟩
    · rintro ⟨hx, hk⟩
      by_cases hm : x ∈ M.left ∪ M.left.image M.mate
      · rcases Finset.mem_union.mp hm with hL | hR
        · exact Or.inl (Or.inl ⟨hL, hk⟩)
        · exact Or.inl (Or.inr ⟨hR, hk⟩)
      · exact Or.inr ⟨⟨hx, fun h => hm (Finset.mem_union.mpr h)⟩, hk⟩
  have hinj_k : Set.InjOn M.mate ↑L_k := M.inj.mono (by intro a ha; exact (Finset.mem_filter.mp ha).1)
  have hsum_eq : layerSum X k = ∑ x ∈ U_k, Dilation46.f x := by
    unfold layerSum
    rw [← hpart, Finset.sum_union hdis_U, Finset.sum_union hdis_LR,
      Finset.sum_image hinj_k]
    have hopp : ∀ a ∈ L_k, Dilation46.f (M.mate a) = -Dilation46.f a :=
      fun a ha => legalEdge_opp (M.edge a (Finset.mem_filter.mp ha).1)
    rw [Finset.sum_congr rfl hopp, Finset.sum_neg_distrib]
    ring
  rw [hsum_eq]
  calc |∑ x ∈ U_k, Dilation46.f x|
      ≤ ∑ x ∈ U_k, |Dilation46.f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ U_k, (1 : ℝ) := Finset.sum_le_sum fun x _ => f_abs_le_one x
    _ = (U_k.card : ℝ) := by simp

lemma primeFactors_card_le_self (n : ℕ) : n.primeFactors.card ≤ n := by
  by_cases hn : n = 0
  · simp [hn]
  · calc n.primeFactors.card
        ≤ (Finset.Icc 1 n).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Nat.mem_primeFactors] at hp
          exact Finset.mem_Icc.mpr ⟨hp.1.pos, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp.2.1⟩
      _ = n := by simp

theorem layerImbalance_le_unmatched (X : ℕ) (M : FullRewireMatching X) :
    |Dilation46.F X| ≤ layerImbalance X ∧ layerImbalance X ≤ (U X M : ℝ) := by
  have hF_ok : Dilation46.F X = ∑ n ∈ okSet X, Dilation46.f n := by
    unfold Dilation46.F okSet
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n _
    unfold Dilation46.f; split_ifs <;> rfl
  have hmaps : ∀ n ∈ okSet X, n.primeFactors.card ∈ Finset.range (X + 1) := by
    intro n hn
    have hle : n ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((primeFactors_card_le_self n).trans hle))
  have hF_layers : Dilation46.F X = ∑ k ∈ Finset.range (X + 1), layerSum X k := by
    rw [hF_ok, ← Finset.sum_fiberwise_of_maps_to hmaps]
    rfl
  have h1 : |Dilation46.F X| ≤ layerImbalance X := by
    rw [hF_layers]
    exact Finset.abs_sum_le_sum_abs _ _
  have hU_maps : ∀ n ∈ unmatched X M, n.primeFactors.card ∈ Finset.range (X + 1) :=
    fun n hn => hmaps n (Finset.mem_sdiff.mp hn).1
  have h2 : layerImbalance X ≤ (U X M : ℝ) := by
    unfold layerImbalance
    calc ∑ k ∈ Finset.range (X + 1), |layerSum X k|
        ≤ ∑ k ∈ Finset.range (X + 1),
            (((unmatched X M).filter fun n => n.primeFactors.card = k).card : ℝ) :=
          Finset.sum_le_sum fun k _ => layer_sum_le_unmatched X k M
      _ = ((∑ k ∈ Finset.range (X + 1),
            ((unmatched X M).filter fun n => n.primeFactors.card = k).card : ℕ) : ℝ) := by
          push_cast; rfl
      _ = (U X M : ℝ) := by
          unfold U
          congr 1
          exact Finset.sum_card_fiberwise_eq_card_filter (unmatched X M)
            (Finset.range (X + 1)) (fun n => n.primeFactors.card) |> fun h => by
              rw [h]
              congr 1
              ext n
              simp only [Finset.mem_filter, and_iff_left_iff_imp]
              exact hU_maps n
  exact ⟨h1, h2⟩

theorem abs_F_le_unmatched (X : ℕ) (M : FullRewireMatching X) :
    |Dilation46.F X| ≤ (U X M : ℝ) :=
  (layerImbalance_le_unmatched X M).1.trans (layerImbalance_le_unmatched X M).2

/-- 3. Pointwise refutation at `X = 1`: `U(1, M) = 1`, never strictly `< √1`. -/
theorem pointwise_fail_at_one (M : FullRewireMatching 1) :
    U 1 M = 1 ∧ ¬ ((U 1 M : ℝ) < Real.sqrt 1) := by
  have hok1 : okSet 1 = {1} := by
    ext n
    simp only [okSet, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · intro h; omega
    · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, squarefree_one, Nat.coprime_one_left _⟩
  have hL_empty : M.left = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have he := M.edge a ha
    rcases he with ⟨ha1, _, m, p, _, hp, hamp, _, _⟩
    rw [hok1, Finset.mem_singleton] at ha1
    subst ha1
    have hp1 : p ∣ 1 := ⟨m, by linarith⟩
    exact hp.not_isUnit (isUnit_of_dvd_one hp1)
  have hU1 : U 1 M = 1 := by
    unfold U unmatched
    rw [hL_empty, hok1]
    simp
  refine ⟨hU1, ?_⟩
  rw [hU1]
  norm_num

/-- 4. Eventual/uniform arithmetic barrier (NO RH, NO GRH, NO principal window):
    any eventual `O(X^θ)` full-rewiring unmatched bound forces `Bound θ` for `F`, `S 1` (`M_{χ₅}`), and `T`. -/
theorem eventual_rewire_implies_M_chi5_bound {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) (X₀ : ℕ)
    (h : ∀ X : ℕ, X₀ ≤ X → ∃ M : FullRewireMatching X, (U X M : ℝ) ≤ C * (X : ℝ) ^ θ) :
    Power46.Bound θ Dilation46.F ∧
    Power46.Bound θ (Filter47.S 1) ∧
    Power46.Bound θ Dilation46.T := by
  have hF : Power46.Bound θ Dilation46.F := by
    refine ⟨C + (X₀ : ℝ), by positivity, ?_⟩
    intro n
    by_cases hn : X₀ ≤ n
    · obtain ⟨M, hM⟩ := h n hn
      have h1 := (abs_F_le_unmatched n M).trans hM
      have hpow : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg n) θ
      nlinarith
    · by_cases h0 : n = 0
      · subst h0
        have hF0 : Dilation46.F 0 = 0 := by simp [Dilation46.F]
        rw [hF0, abs_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) θ)
      · have hpos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        have h1pow : (1 : ℝ) ≤ (n : ℝ) ^ θ := Real.one_le_rpow hpos hθ.le
        have hFn : |Dilation46.F n| ≤ (n : ℝ) := by
          unfold Dilation46.F
          calc |∑ r ∈ Finset.Icc 1 n, Dilation46.f r|
              ≤ ∑ r ∈ Finset.Icc 1 n, |Dilation46.f r| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _r ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun r _ => f_abs_le_one r
            _ = (n : ℝ) := by simp
        have hlt : (n : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast Nat.le_of_not_ge hn
        have hpow : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg n) θ
        nlinarith
  have hS1 : Power46.Bound θ (Filter47.S 1) := (Exponent47.stripFilters hθ).mp hF
  have hT : Power46.Bound θ Dilation46.T := (Power46.power_iff hθ).mpr hF
  exact ⟨hF, hS1, hT⟩

/-- 5. Specializing to `U(X, M) < √X` eventually forces the Mertens-type bound `|M_{χ₅}(X)| ≤ C' √X`. -/
theorem eventual_below_sqrt_implies_mertens_half
    (h : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∃ M : FullRewireMatching X, (U X M : ℝ) < Real.sqrt X) :
    Power46.Bound (1 / 2) (Filter47.S 1) := by
  obtain ⟨X₀, hX⟩ := h
  have h' : ∀ X : ℕ, X₀ ≤ X → ∃ M : FullRewireMatching X, (U X M : ℝ) ≤ 1 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    intro X hle
    obtain ⟨M, hM⟩ := hX X hle
    refine ⟨M, ?_⟩
    rw [one_mul, ← Real.sqrt_eq_rpow]
    exact hM.le
  exact (eventual_rewire_implies_M_chi5_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1) X₀ h').2.1

end
end MicaPacking48
