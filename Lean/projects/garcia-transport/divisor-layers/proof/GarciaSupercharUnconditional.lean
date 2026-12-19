import GarciaBalance

/-! Unconditional identities and equivalences for the García supercharacter /
denominator-pair path (no RH, GRH, or ERH hypotheses).
Prepared in collaboration with saphir. -/

namespace AtlasPairs.SupercharUnconditional

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

/-! ### 1A. Ramanujan-sum factorization on reduced denominator pairs -/

/-- Classical integer Ramanujan sum `c_q(n) = ∑_{g ∣ gcd(q, n)} g * μ(q / g)`. -/
def ramanujanSum (q n : ℕ) : ℤ :=
  ∑ g ∈ (q.gcd n).divisors, (g : ℤ) * μ (q / g)

theorem ramanujanSum_one (q : ℕ) : ramanujanSum q 1 = μ q := by
  simp [ramanujanSum, Nat.gcd_one_right]

theorem ramanujan_pair_factorization (d a b : ℕ)
    (hab : a.Coprime b) (hda : d.Coprime a) (hdb : d.Coprime b) :
    (μ (d * a) : ℝ) * (μ (d * b) : ℝ) =
      (μ d : ℝ) ^ 2 * (ramanujanSum (a * b) 1 : ℝ) := by
  rw [isMultiplicative_moebius.map_mul_of_coprime hda,
    isMultiplicative_moebius.map_mul_of_coprime hdb,
    ramanujanSum_one, isMultiplicative_moebius.map_mul_of_coprime hab]
  push_cast
  ring

theorem pairWeight_eq_ramanujan (d a b : ℕ)
    (hab : a.Coprime b) (hda : d.Coprime a) (hdb : d.Coprime b) :
    pairWeight (d * a, d * b) =
      2 * (μ d : ℝ) ^ 2 * (ramanujanSum (a * b) 1 : ℝ) := by
  unfold pairWeight
  rw [mul_assoc (2 : ℝ), ramanujan_pair_factorization d a b hab hda hdb]
  ring

/-! ### 1B. Exact density at modulus 6 and sharp bandDiagonal asymptotic -/

private theorem six_primeFactors : (6 : ℕ).primeFactors = {2, 3} := by
  have h : (2 : ℕ).Coprime 3 := by decide
  rw [show (6 : ℕ) = 2 * 3 by decide, h.primeFactors_mul]
  simp [Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]

theorem density_six : density 6 = 3 / Real.pi ^ 2 := by
  unfold density
  rw [six_primeFactors, prod_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num
  ring

theorem density_six_pos : 0 < density 6 := by
  rw [density_six]
  positivity

theorem bandDiagonal_eq_count_sub (N : ℕ) :
    bandDiagonal N = count 6 (N : ℝ) - count 6 ((N : ℝ) / 2) := by
  unfold bandDiagonal count denominatorBand
  rw [Nat.floor_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Nat.floor_div_natCast, Nat.floor_natCast]
  have hpart : Icc 1 N = Icc 1 (N / 2) ∪ Ioc (N / 2) N := by
    ext q
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hdisj : Disjoint (Icc 1 (N / 2)) (Ioc (N / 2) N) :=
    disjoint_left.mpr fun q h1 h2 => (not_lt_of_ge (mem_Icc.mp h1).2) (mem_Ioc.mp h2).1
  have hsub : ((Icc 1 N).filter fun q => N < 2 * q ∧ q.Coprime 6) =
      ((Ioc (N / 2) N).filter fun q => q.Coprime 6) := by
    ext q
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  rw [hsub, sum_filter, sum_filter, sum_filter, hpart, sum_union hdisj, add_sub_cancel_left]

theorem bandDiagonal_asymptotic (N : ℕ) (hN : 2 ≤ N) :
    |bandDiagonal N - (N : ℝ) * (density 6 / 2)| ≤ 96 * Real.sqrt N := by
  rw [bandDiagonal_eq_count_sub N]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN2 : (1 : ℝ) ≤ (N : ℝ) / 2 := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcard : (6 : ℕ).primeFactors.card = 2 := by
    rw [six_primeFactors, card_pair (by decide : (2 : ℕ) ≠ 3)]
  have e1 := uniform_squarefree 6 (by decide) (N : ℝ) hN1
  have e2 := uniform_squarefree 6 (by decide) ((N : ℝ) / 2) hN2
  rw [hcard, show (12 : ℝ) * (2 : ℝ) ^ 2 = 48 by norm_num] at e1 e2
  have hsq2 : Real.sqrt ((N : ℝ) / 2) ≤ Real.sqrt N :=
    Real.sqrt_le_sqrt (by linarith : (N : ℝ) / 2 ≤ N)
  have e2' : |count 6 ((N : ℝ) / 2) - ((N : ℝ) / 2) * density 6| ≤ 48 * Real.sqrt N :=
    e2.trans (mul_le_mul_of_nonneg_left hsq2 (by norm_num))
  have hid : count 6 (N : ℝ) - count 6 ((N : ℝ) / 2) - (N : ℝ) * (density 6 / 2) =
      (count 6 (N : ℝ) - (N : ℝ) * density 6) -
        (count 6 ((N : ℝ) / 2) - ((N : ℝ) / 2) * density 6) := by ring
  rw [hid]
  have htri := abs_sub (count 6 (N : ℝ) - (N : ℝ) * density 6)
    (count 6 ((N : ℝ) / 2) - ((N : ℝ) / 2) * density 6)
  linarith [e1, e2', htri]

/-! ### 1C. Exact unconditional discrete-square identity for `pairCoefficient Y` -/

/-- Reduced Euler-factor weight supported on positive integers coprime to 6. -/
def coprimeWeight (n : ℕ) : ℝ :=
  if 1 ≤ n ∧ n.Coprime 6 then
    (μ n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) / (p + 1)
  else 0

/-- Dyadic-window weighted sum `W_{ell, Y}(k)` appearing in the discrete square integral. -/
def dyadicWeightSum (Y ell k : ℕ) : ℝ :=
  ∑ m ∈ (Icc 1 (min k (Y / ell))).filter (fun m => k < 2 * m),
    coprimeWeight (ell * m)

private theorem coprimeWeight_one : coprimeWeight 1 = 1 := by
  simp [coprimeWeight]

private theorem coprimeWeight_eq_zero_of_not_coprime {n : ℕ} (h : ¬ n.Coprime 6) :
    coprimeWeight n = 0 := by
  simp [coprimeWeight, h]

private theorem coprimeWeight_mul_eq_density {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a.Coprime b) (h6 : (a * b).Coprime 6) :
    coprimeWeight a * coprimeWeight b =
      (μ a : ℝ) * (μ b : ℝ) * (density (6 * a * b) / density 6) := by
  have h6a : a.Coprime 6 := (Nat.coprime_mul_iff_left.mp h6).1
  have h6b : b.Coprime 6 := (Nat.coprime_mul_iff_left.mp h6).2
  have hda : (6 : ℕ).Coprime a := h6a.symm
  have hdb : (6 : ℕ).Coprime b := h6b.symm
  have hd6ab : (6 : ℕ).Coprime (a * b) := h6.symm
  have hpf1 : (6 * a * b).primeFactors =
      (6 : ℕ).primeFactors ∪ (a.primeFactors ∪ b.primeFactors) := by
    rw [mul_assoc, hd6ab.primeFactors_mul, hab.primeFactors_mul]
  have hdisj1 : Disjoint (6 : ℕ).primeFactors (a.primeFactors ∪ b.primeFactors) := by
    rw [← hab.primeFactors_mul]
    exact Nat.Coprime.disjoint_primeFactors hd6ab
  have hdisj2 : Disjoint a.primeFactors b.primeFactors := Nat.Coprime.disjoint_primeFactors hab
  have hd_eq : density (6 * a * b) =
      density 6 * ((∏ p ∈ a.primeFactors, (p : ℝ) / (p + 1)) *
        (∏ p ∈ b.primeFactors, (p : ℝ) / (p + 1))) := by
    unfold density
    rw [hpf1, prod_union hdisj1, prod_union hdisj2]
    ring
  rw [hd_eq, mul_div_cancel_left₀ _ density_six_pos.ne']
  unfold coprimeWeight
  rw [ite_eq_left ⟨ha, h6a⟩, ite_eq_left ⟨hb, h6b⟩]
  ring

private theorem telescoping_inv_mul_succ {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∑ k ∈ Icc a b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) =
      1 / (a : ℝ) - 1 / ((b : ℝ) + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
      have ha0 : (a : ℝ) ≠ 0 := by positivity
      have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
      simp only [Icc_self, sum_singleton]
      field_simp
      ring
  | succ k hk ih =>
      rw [sum_Icc_succ_top (by omega : a ≤ k + 1), ih]
      have ha0 : (a : ℝ) ≠ 0 := by positivity
      have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk1 : ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

private theorem sum_moebius_divisors (n : ℕ) :
    (∑ ell ∈ n.divisors, (μ ell : ℝ)) = if n = 1 then 1 else 0 := by
  have idn := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  change (μ * ζ : ArithmeticFunction ℤ) n = _ at idn
  rw [coe_mul_zeta_apply, one_apply] at idn
  split_ifs with hn
  · simp [hn]
  · exact_mod_cast (by simpa [hn] using idn : (∑ ell ∈ n.divisors, μ ell) = (0 : ℤ))

private theorem layer_square_identity (Y ell : ℕ) (hell : 1 ≤ ell) (hle : ell ≤ Y) :
    (∑ k ∈ Icc 1 (2 * (Y / ell) - 1),
        dyadicWeightSum Y ell k ^ 2 / ((k : ℝ) * ((k : ℝ) + 1))) =
      (∑ m ∈ Icc 1 (Y / ell), coprimeWeight (ell * m) ^ 2 / (2 * (m : ℝ))) +
        2 * ∑ m₂ ∈ Icc 1 (Y / ell),
          ∑ m₁ ∈ (Ico 1 m₂).filter (fun m₁ => m₂ < 2 * m₁),
            coprimeWeight (ell * m₁) * coprimeWeight (ell * m₂) *
              (1 / (m₂ : ℝ) - 1 / (2 * (m₁ : ℝ))) := by
  let M := Y / ell
  have hM : 1 ≤ M := Nat.div_pos hle hell
  let K := 2 * M - 1
  have hrew (k : ℕ) : dyadicWeightSum Y ell k =
      ∑ m ∈ Icc 1 M, if m ≤ k ∧ k < 2 * m then coprimeWeight (ell * m) else 0 := by
    unfold dyadicWeightSum
    have hset : (Icc 1 (min k M)).filter (fun m => k < 2 * m) =
        (Icc 1 M).filter (fun m => m ≤ k ∧ k < 2 * m) := by
      ext m
      simp only [mem_filter, mem_Icc]
      omega
    rw [hset, sum_filter]
  have hsq (k : ℕ) : dyadicWeightSum Y ell k ^ 2 =
      ∑ z ∈ Icc 1 M ×ˢ Icc 1 M,
        if z.1 ≤ k ∧ k < 2 * z.1 ∧ z.2 ≤ k ∧ k < 2 * z.2 then
          coprimeWeight (ell * z.1) * coprimeWeight (ell * z.2)
        else 0 := by
    rw [hrew k, pow_two, sum_mul_sum, ← sum_product']
    apply sum_congr rfl
    intro z _
    by_cases h1 : z.1 ≤ k ∧ k < 2 * z.1 <;> by_cases h2 : z.2 ≤ k ∧ k < 2 * z.2
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1.1, h1.2, h2.1, h2.2⟩]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun ⟨_, _, a, b⟩ => h2 ⟨a, b⟩), mul_zero]
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun ⟨a, b, _, _⟩ => h1 ⟨a, b⟩), zero_mul]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun ⟨a, b, _, _⟩ => h1 ⟨a, b⟩), zero_mul]
  have hstep1 :
      (∑ k ∈ Icc 1 K, dyadicWeightSum Y ell k ^ 2 / ((k : ℝ) * ((k : ℝ) + 1))) =
        ∑ z ∈ Icc 1 M ×ˢ Icc 1 M,
          coprimeWeight (ell * z.1) * coprimeWeight (ell * z.2) *
            ∑ k ∈ (Icc 1 K).filter (fun k => z.1 ≤ k ∧ k < 2 * z.1 ∧ z.2 ≤ k ∧ k < 2 * z.2),
              (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    simp_rw [hsq, div_eq_mul_inv, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [hstep1]
  have hkval (z : ℕ × ℕ) (hz : z ∈ Icc 1 M ×ˢ Icc 1 M) :
      (∑ k ∈ (Icc 1 K).filter (fun k => z.1 ≤ k ∧ k < 2 * z.1 ∧ z.2 ≤ k ∧ k < 2 * z.2),
          (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) =
        if max z.1 z.2 < 2 * min z.1 z.2 then
          1 / (max z.1 z.2 : ℝ) - 1 / (2 * (min z.1 z.2 : ℝ))
        else 0 := by
    obtain ⟨hz1, hz2⟩ := mem_product.mp hz
    have hm1 := mem_Icc.mp hz1
    have hm2 := mem_Icc.mp hz2
    have hfilt : (Icc 1 K).filter (fun k => z.1 ≤ k ∧ k < 2 * z.1 ∧ z.2 ≤ k ∧ k < 2 * z.2) =
        Icc (max z.1 z.2) (2 * min z.1 z.2 - 1) := by
      ext k
      simp only [mem_filter, mem_Icc, K]
      omega
    rw [hfilt]
    split_ifs with hlt
    · have hle_k : max z.1 z.2 ≤ 2 * min z.1 z.2 - 1 := by omega
      have hmax1 : 1 ≤ max z.1 z.2 := le_trans hm1.1 (le_max_left _ _)
      have hmin1 : 1 ≤ min z.1 z.2 := le_min hm1.1 hm2.1
      rw [telescoping_inv_mul_succ hmax1 hle_k]
      have hcast : ((2 * min z.1 z.2 - 1 : ℕ) : ℝ) + 1 = 2 * (min z.1 z.2 : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * min z.1 z.2)]
        push_cast
        ring
      rw [hcast]
      push_cast
      rfl
    · have hemp : Icc (max z.1 z.2) (2 * min z.1 z.2 - 1) = ∅ := by
        ext k
        simp only [mem_Icc, notMem_empty, iff_false]
        omega
      rw [hemp, sum_empty]
  have hstep2 :
      (∑ z ∈ Icc 1 M ×ˢ Icc 1 M,
          coprimeWeight (ell * z.1) * coprimeWeight (ell * z.2) *
            ∑ k ∈ (Icc 1 K).filter (fun k => z.1 ≤ k ∧ k < 2 * z.1 ∧ z.2 ≤ k ∧ k < 2 * z.2),
              (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) =
        ∑ z ∈ Icc 1 M ×ˢ Icc 1 M,
          if max z.1 z.2 < 2 * min z.1 z.2 then
            coprimeWeight (ell * z.1) * coprimeWeight (ell * z.2) *
              (1 / (max z.1 z.2 : ℝ) - 1 / (2 * (min z.1 z.2 : ℝ)))
          else 0 := by
    apply sum_congr rfl
    intro z hz
    rw [hkval z hz]
    split_ifs <;> ring
  rw [hstep2]
  let f (z : ℕ × ℕ) : ℝ :=
    if max z.1 z.2 < 2 * min z.1 z.2 then
      coprimeWeight (ell * z.1) * coprimeWeight (ell * z.2) *
        (1 / (max z.1 z.2 : ℝ) - 1 / (2 * (min z.1 z.2 : ℝ)))
    else 0
  change (∑ z ∈ Icc 1 M ×ˢ Icc 1 M, f z) = _
  let S := Icc 1 M ×ˢ Icc 1 M
  let ltP := S.filter fun z => z.1 < z.2
  let geP := S.filter fun z => ¬ z.1 < z.2
  let gtP := S.filter fun z => z.2 < z.1
  let eqP := S.filter fun z => z.1 = z.2
  have h1 : ltP ∪ geP = S := by
    ext z; simp only [ltP, geP, mem_union, mem_filter]; tauto
  have d1 : Disjoint ltP geP :=
    disjoint_left.mpr fun _ ha hb => (mem_filter.mp hb).2 (mem_filter.mp ha).2
  have h2 : gtP ∪ eqP = geP := by
    ext z; simp only [gtP, eqP, geP, mem_union, mem_filter]
    have : z.2 < z.1 ∨ z.1 = z.2 ↔ ¬ z.1 < z.2 := by omega
    tauto
  have d2 : Disjoint gtP eqP :=
    disjoint_left.mpr fun _ ha hb => (ne_of_gt (mem_filter.mp ha).2) (mem_filter.mp hb).2
  have hswap : ∑ z ∈ gtP, f z = ∑ z ∈ ltP, f z := by
    refine sum_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_ ?_ ?_ ?_
    · intro z hz; rw [mem_filter, mem_product] at hz ⊢; exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2⟩
    · intro z hz; rw [mem_filter, mem_product] at hz ⊢; exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2⟩
    · simp
    · simp
    · intro z _
      dsimp [f]
      simp only [max_comm z.1 z.2, min_comm z.1 z.2, max_comm (z.1 : ℝ) (z.2 : ℝ),
        min_comm (z.1 : ℝ) (z.2 : ℝ), mul_comm (coprimeWeight (ell * z.1))]
  have hdiag : ∑ z ∈ eqP, f z =
      ∑ m ∈ Icc 1 M, coprimeWeight (ell * m) ^ 2 / (2 * (m : ℝ)) := by
    refine sum_bij' (fun z _ => z.1) (fun m _ => (m, m)) ?_ ?_ ?_ ?_ ?_
    · intro z hz; exact (mem_product.mp (mem_filter.mp hz).1).1
    · intro m hm; exact mem_filter.mpr ⟨mem_product.mpr ⟨hm, hm⟩, rfl⟩
    · intro z hz; exact Prod.ext rfl (mem_filter.mp hz).2
    · simp
    · intro z hz
      have hmz := mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1
      have heq : z.1 = z.2 := (mem_filter.mp hz).2
      dsimp [f]
      simp only [← heq, max_self, min_self, ite_eq_left (by omega : z.1 < 2 * z.1)]
      have hz0 : (z.1 : ℝ) ≠ 0 := (by exact_mod_cast hmz.1 : (0 : ℝ) < z.1).ne'
      field_simp
      ring
  have hlt : ∑ z ∈ ltP, f z =
      ∑ m₂ ∈ Icc 1 M, ∑ m₁ ∈ (Ico 1 m₂).filter (fun m₁ => m₂ < 2 * m₁),
        coprimeWeight (ell * m₁) * coprimeWeight (ell * m₂) *
          (1 / (m₂ : ℝ) - 1 / (2 * (m₁ : ℝ))) := by
    let T := (Icc 1 M).sigma fun m₂ => (Ico 1 m₂).filter (fun m₁ => m₂ < 2 * m₁)
    have hbij : ∑ t ∈ T, coprimeWeight (ell * t.2) * coprimeWeight (ell * t.1) *
          (1 / (t.1 : ℝ) - 1 / (2 * (t.2 : ℝ))) =
        ∑ z ∈ ltP.filter (fun z => z.2 < 2 * z.1), f z := by
      refine sum_bij' (fun t _ => (t.2, t.1)) (fun z _ => ⟨z.2, z.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        obtain ⟨hm2, hm1⟩ := mem_sigma.mp ht
        obtain ⟨hm1', hlt2⟩ := mem_filter.mp hm1
        obtain ⟨h1m, hm12⟩ := mem_Ico.mp hm1'
        obtain ⟨_, hm2M⟩ := mem_Icc.mp hm2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_Icc.mpr ⟨h1m, hm12.le.trans hm2M⟩, hm2⟩, hm12⟩, hlt2⟩
      · intro z hz
        obtain ⟨hz1, hlt2⟩ := mem_filter.mp hz
        obtain ⟨hzS, h12⟩ := mem_filter.mp hz1
        obtain ⟨hz1', hz2'⟩ := mem_product.mp hzS
        exact mem_sigma.mpr ⟨hz2', mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Icc.mp hz1').1, h12⟩, hlt2⟩⟩
      · intro ⟨_, _⟩ _; rfl
      · intro ⟨_, _⟩ _; rfl
      · intro t ht
        obtain ⟨_, hm1⟩ := mem_sigma.mp ht
        obtain ⟨hm1', hlt2⟩ := mem_filter.mp hm1
        have h12 : t.2 < t.1 := (mem_Ico.mp hm1').2
        dsimp [f]
        simp only [max_eq_right h12.le, min_eq_left h12.le, ite_eq_left hlt2,
          max_eq_right (Nat.cast_le.mpr h12.le), min_eq_left (Nat.cast_le.mpr h12.le)]
    have hfilt_eq : ∑ z ∈ ltP, f z = ∑ z ∈ ltP.filter (fun z => z.2 < 2 * z.1), f z := by
      rw [sum_filter (s := ltP)]
      refine sum_congr rfl fun z hz => ?_
      have h12 : z.1 < z.2 := (mem_filter.mp hz).2
      dsimp [f]
      simp only [max_eq_right h12.le, min_eq_left h12.le,
        max_eq_right (Nat.cast_le.mpr h12.le), min_eq_left (Nat.cast_le.mpr h12.le)]
      split_ifs <;> rfl
    rw [hfilt_eq, ← hbij]
    unfold T
    rw [sum_sigma]
  change (∑ z ∈ S, f z) = _
  rw [← h1, sum_union d1, ← h2, sum_union d2, hswap, hdiag, hlt]
  ring

/-- Exact unconditional discrete-square identity for `pairCoefficient Y`. -/
theorem pairCoefficient_discrete_square_identity (Y : ℕ) (hY : 1 ≤ Y) :
    (1 : ℝ) / 2 + pairCoefficient Y / density 6 =
      ∑ ell ∈ (Icc 1 Y).filter (fun ell => ell.Coprime 6),
        ((μ ell : ℝ) / (ell : ℝ)) *
          ∑ k ∈ Icc 1 (2 * (Y / ell) - 1),
            dyadicWeightSum Y ell k ^ 2 / ((k : ℝ) * ((k : ℝ) + 1)) := by
  let E := (Icc 1 Y).filter (fun ell => ell.Coprime 6)
  have hlayer (ell : ℕ) (hell : ell ∈ E) :
      ((μ ell : ℝ) / (ell : ℝ)) *
        (∑ k ∈ Icc 1 (2 * (Y / ell) - 1),
            dyadicWeightSum Y ell k ^ 2 / ((k : ℝ) * ((k : ℝ) + 1))) =
      (∑ m ∈ Icc 1 (Y / ell),
          (μ ell : ℝ) * (coprimeWeight (ell * m) ^ 2 / (2 * ((ell * m : ℕ) : ℝ)))) +
        ∑ m₂ ∈ Icc 1 (Y / ell),
          ∑ m₁ ∈ (Ico 1 m₂).filter (fun m₁ => m₂ < 2 * m₁),
            2 * (μ ell : ℝ) * coprimeWeight (ell * m₁) * coprimeWeight (ell * m₂) *
              (1 / ((ell * m₂ : ℕ) : ℝ) - 1 / (2 * ((ell * m₁ : ℕ) : ℝ))) := by
    obtain ⟨hmIcc, _⟩ := mem_filter.mp hell
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp hmIcc
    rw [layer_square_identity Y ell hm1 hm2, mul_add, mul_sum, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro m hm
      have h1m : (ell : ℝ) ≠ 0 := by exact_mod_cast (by omega : ell ≠ 0)
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by have := (mem_Icc.mp hm).1; omega : m ≠ 0)
      push_cast
      field_simp
    · simp_rw [mul_sum]
      apply sum_congr rfl
      intro m₂ hm2
      apply sum_congr rfl
      intro m₁ hm1'
      have h1m : (ell : ℝ) ≠ 0 := by exact_mod_cast (by omega : ell ≠ 0)
      have hm10 : (m₁ : ℝ) ≠ 0 := by
        exact_mod_cast (by have := (mem_Ico.mp (mem_filter.mp hm1').1).1; omega : m₁ ≠ 0)
      have hm20 : (m₂ : ℝ) ≠ 0 := by
        exact_mod_cast (by have := (mem_Icc.mp hm2).1; omega : m₂ ≠ 0)
      push_cast
      field_simp
  change _ = ∑ ell ∈ E, ((μ ell : ℝ) / (ell : ℝ)) * _
  rw [sum_congr rfl hlayer, sum_add_distrib]
  -- 1) Diagonal piece equals 1 / 2
  have hdiag_sum :
      (∑ ell ∈ E, ∑ m ∈ Icc 1 (Y / ell),
          (μ ell : ℝ) * (coprimeWeight (ell * m) ^ 2 / (2 * ((ell * m : ℕ) : ℝ)))) = 1 / 2 := by
    let S₁ := E.sigma fun ell => Icc 1 (Y / ell)
    let S₂ := ((Icc 1 Y).filter (fun n => n.Coprime 6)).sigma fun n => n.divisors
    have hsub (t : Σ _ : ℕ, ℕ) (ht : t ∈ S₁) :
        (μ t.1 : ℝ) * (coprimeWeight (t.1 * t.2) ^ 2 / (2 * ((t.1 * t.2 : ℕ) : ℝ))) =
          if (t.1 * t.2).Coprime 6 then
            (μ t.1 : ℝ) * (coprimeWeight (t.1 * t.2) ^ 2 / (2 * ((t.1 * t.2 : ℕ) : ℝ)))
          else 0 := by
      split_ifs with hc
      · rfl
      · simp [coprimeWeight_eq_zero_of_not_coprime hc]
    have hS1 :
        (∑ ell ∈ E, ∑ m ∈ Icc 1 (Y / ell),
            (μ ell : ℝ) * (coprimeWeight (ell * m) ^ 2 / (2 * ((ell * m : ℕ) : ℝ)))) =
          ∑ t ∈ S₁,
            (μ t.1 : ℝ) * (coprimeWeight (t.1 * t.2) ^ 2 / (2 * ((t.1 * t.2 : ℕ) : ℝ))) :=
      (sum_sigma E (fun ell => Icc 1 (Y / ell))
        (fun t => (μ t.1 : ℝ) * (coprimeWeight (t.1 * t.2) ^ 2 / (2 * ((t.1 * t.2 : ℕ) : ℝ))))).symm
    rw [hS1, sum_congr rfl hsub, ← sum_filter]
    have hbij :
        (∑ t ∈ S₁.filter (fun t => (t.1 * t.2).Coprime 6),
            (μ t.1 : ℝ) * (coprimeWeight (t.1 * t.2) ^ 2 / (2 * ((t.1 * t.2 : ℕ) : ℝ)))) =
          ∑ u ∈ S₂,
            (μ u.2 : ℝ) * (coprimeWeight u.1 ^ 2 / (2 * (u.1 : ℝ))) := by
      refine sum_bij' (fun t _ => ⟨t.1 * t.2, t.1⟩) (fun u _ => ⟨u.2, u.1 / u.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        obtain ⟨htS, hc6⟩ := mem_filter.mp ht
        obtain ⟨hell, hm⟩ := mem_sigma.mp htS
        obtain ⟨h1ell, _⟩ := mem_Icc.mp (mem_filter.mp hell).1
        obtain ⟨h1m, hmY⟩ := mem_Icc.mp hm
        have hnY : t.1 * t.2 ≤ Y := (Nat.mul_le_mul_left t.1 hmY).trans (Nat.mul_div_le Y t.1)
        have h1n : 1 ≤ t.1 * t.2 := Nat.mul_pos h1ell h1m
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1n, hnY⟩, hc6⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right t.1 t.2, Nat.ne_of_gt h1n⟩⟩
      · intro u hu
        obtain ⟨hn, hdvd⟩ := mem_sigma.mp hu
        obtain ⟨hnI, hc6⟩ := mem_filter.mp hn
        obtain ⟨h1n, hnY⟩ := mem_Icc.mp hnI
        obtain ⟨hd, _⟩ := Nat.mem_divisors.mp hdvd
        have h1u2 : 1 ≤ u.2 := Nat.pos_of_dvd_of_pos hd h1n
        have hu2Y : u.2 ≤ Y := (Nat.le_of_dvd h1n hd).trans hnY
        have hmul_eq : u.2 * (u.1 / u.2) = u.1 := Nat.mul_div_cancel' hd
        have hu2c : u.2.Coprime 6 := hc6.coprime_dvd_left hd
        have hm1 : 1 ≤ u.1 / u.2 := by
          rw [Nat.le_div_iff_mul_le h1u2, one_mul]
          exact Nat.le_of_dvd h1n hd
        have hmY : u.1 / u.2 ≤ Y / u.2 := Nat.div_le_div_right hnY
        exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1u2, hu2Y⟩, hu2c⟩,
          mem_Icc.mpr ⟨hm1, hmY⟩⟩, by simpa [hmul_eq] using hc6⟩
      · intro t ht
        obtain ⟨hell, _⟩ := mem_sigma.mp (mem_filter.mp ht).1
        have h1ell : 0 < t.1 := (mem_Icc.mp (mem_filter.mp hell).1).1
        ext <;> simp [Nat.mul_div_cancel_left t.2 h1ell]
      · intro u hu
        obtain ⟨_, hdvd⟩ := mem_sigma.mp hu
        ext <;> simp [Nat.mul_div_cancel' (Nat.mem_divisors.mp hdvd).1]
      · intro t _; rfl
    have hS2 :
        (∑ u ∈ S₂, (μ u.2 : ℝ) * (coprimeWeight u.1 ^ 2 / (2 * (u.1 : ℝ)))) =
          ∑ n ∈ (Icc 1 Y).filter (fun n => n.Coprime 6),
            ∑ ell ∈ n.divisors, (μ ell : ℝ) * (coprimeWeight n ^ 2 / (2 * (n : ℝ))) :=
      sum_sigma _ _ _
    rw [hbij, hS2]
    have hinner (n : ℕ) :
        (∑ ell ∈ n.divisors, (μ ell : ℝ) * (coprimeWeight n ^ 2 / (2 * (n : ℝ)))) =
          (if n = 1 then 1 else 0) * (coprimeWeight n ^ 2 / (2 * (n : ℝ))) := by
      rw [← sum_mul, sum_moebius_divisors]
    simp_rw [hinner]
    have h1mem : 1 ∈ (Icc 1 Y).filter (fun n => n.Coprime 6) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hY⟩, Nat.coprime_one_left 6⟩
    rw [sum_eq_single 1]
    · norm_num [coprimeWeight_one]
    · intro n _ hn; simp [hn]
    · intro habs; exact absurd h1mem habs
  -- 2) Off-diagonal piece equals pairCoefficient Y / density 6
  have hoff_sum :
      (∑ ell ∈ E, ∑ m₂ ∈ Icc 1 (Y / ell),
          ∑ m₁ ∈ (Ico 1 m₂).filter (fun m₁ => m₂ < 2 * m₁),
            2 * (μ ell : ℝ) * coprimeWeight (ell * m₁) * coprimeWeight (ell * m₂) *
              (1 / ((ell * m₂ : ℕ) : ℝ) - 1 / (2 * ((ell * m₁ : ℕ) : ℝ)))) =
        pairCoefficient Y / density 6 := by
    let P₁ := E.sigma fun ell =>
      (Icc 1 (Y / ell)).sigma fun m₂ => (Ico 1 m₂).filter fun m₁ => m₂ < 2 * m₁
    let P₂ := (Icc 1 Y).sigma fun b =>
      ((Ico 1 b).filter fun a => b < 2 * a ∧ (a * b).Coprime 6).sigma fun a => (a.gcd b).divisors
    have hrw1 :
        (∑ ell ∈ E, ∑ m₂ ∈ Icc 1 (Y / ell),
            ∑ m₁ ∈ (Ico 1 m₂).filter (fun m₁ => m₂ < 2 * m₁),
              2 * (μ ell : ℝ) * coprimeWeight (ell * m₁) * coprimeWeight (ell * m₂) *
                (1 / ((ell * m₂ : ℕ) : ℝ) - 1 / (2 * ((ell * m₁ : ℕ) : ℝ)))) =
          ∑ t ∈ P₁,
            2 * (μ t.1 : ℝ) * coprimeWeight (t.1 * t.2.2) * coprimeWeight (t.1 * t.2.1) *
              (1 / ((t.1 * t.2.1 : ℕ) : ℝ) - 1 / (2 * ((t.1 * t.2.2 : ℕ) : ℝ))) := by
      unfold P₁
      rw [sum_sigma]
      apply sum_congr rfl
      intro ell _
      rw [sum_sigma]
    have hzero (t : Σ _ : ℕ, Σ _ : ℕ, ℕ) (ht : t ∈ P₁) :
        2 * (μ t.1 : ℝ) * coprimeWeight (t.1 * t.2.2) * coprimeWeight (t.1 * t.2.1) *
          (1 / ((t.1 * t.2.1 : ℕ) : ℝ) - 1 / (2 * ((t.1 * t.2.2 : ℕ) : ℝ))) =
          if ((t.1 * t.2.2) * (t.1 * t.2.1)).Coprime 6 then
            2 * (μ t.1 : ℝ) * coprimeWeight (t.1 * t.2.2) * coprimeWeight (t.1 * t.2.1) *
              (1 / ((t.1 * t.2.1 : ℕ) : ℝ) - 1 / (2 * ((t.1 * t.2.2 : ℕ) : ℝ)))
          else 0 := by
      split_ifs with hc
      · rfl
      · rw [Nat.coprime_mul_iff_left] at hc
        by_cases h1 : (t.1 * t.2.2).Coprime 6
        · have h2 : ¬ (t.1 * t.2.1).Coprime 6 := fun h => hc ⟨h1, h⟩
          simp [coprimeWeight_eq_zero_of_not_coprime h2]
        · simp [coprimeWeight_eq_zero_of_not_coprime h1]
    rw [hrw1, sum_congr rfl hzero, ← sum_filter]
    have hbij2 :
        (∑ t ∈ P₁.filter (fun t => ((t.1 * t.2.2) * (t.1 * t.2.1)).Coprime 6),
            2 * (μ t.1 : ℝ) * coprimeWeight (t.1 * t.2.2) * coprimeWeight (t.1 * t.2.1) *
              (1 / ((t.1 * t.2.1 : ℕ) : ℝ) - 1 / (2 * ((t.1 * t.2.2 : ℕ) : ℝ)))) =
          ∑ u ∈ P₂,
            2 * (μ u.2.2 : ℝ) * coprimeWeight u.2.1 * coprimeWeight u.1 *
              (1 / (u.1 : ℝ) - 1 / (2 * (u.2.1 : ℝ))) := by
      refine sum_bij'
        (fun t _ => ⟨t.1 * t.2.1, t.1 * t.2.2, t.1⟩)
        (fun u _ => ⟨u.2.2, u.1 / u.2.2, u.2.1 / u.2.2⟩) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        obtain ⟨htP, hc6⟩ := mem_filter.mp ht
        obtain ⟨hell, hm2⟩ := mem_sigma.mp htP
        obtain ⟨hm2', hm1⟩ := mem_sigma.mp hm2
        obtain ⟨hm1', hlt⟩ := mem_filter.mp hm1
        obtain ⟨h1ell, _⟩ := mem_Icc.mp (mem_filter.mp hell).1
        obtain ⟨h1m2, hm2Y⟩ := mem_Icc.mp hm2'
        obtain ⟨h1m1, hm12⟩ := mem_Ico.mp hm1'
        have hbY : t.1 * t.2.1 ≤ Y := (Nat.mul_le_mul_left t.1 hm2Y).trans (Nat.mul_div_le Y t.1)
        have h1b : 1 ≤ t.1 * t.2.1 := Nat.mul_pos h1ell h1m2
        have h1a : 1 ≤ t.1 * t.2.2 := Nat.mul_pos h1ell h1m1
        have hab : t.1 * t.2.2 < t.1 * t.2.1 := Nat.mul_lt_mul_of_pos_left hm12 h1ell
        have hba : t.1 * t.2.1 < 2 * (t.1 * t.2.2) := by
          calc t.1 * t.2.1 < t.1 * (2 * t.2.2) := Nat.mul_lt_mul_of_pos_left hlt h1ell
            _ = 2 * (t.1 * t.2.2) := by ring
        have hg : t.1 ∣ (t.1 * t.2.2).gcd (t.1 * t.2.1) :=
          Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _)
        have hgnz : (t.1 * t.2.2).gcd (t.1 * t.2.1) ≠ 0 := by
          exact (Nat.gcd_pos_of_pos_left _ h1a).ne'
        exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨h1b, hbY⟩,
          mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨h1a, hab⟩, hba, hc6⟩,
            Nat.mem_divisors.mpr ⟨hg, hgnz⟩⟩⟩
      · intro u hu
        obtain ⟨hb, ha⟩ := mem_sigma.mp hu
        obtain ⟨ha', hell⟩ := mem_sigma.mp ha
        obtain ⟨haIco, hba, hc6⟩ := mem_filter.mp ha'
        obtain ⟨h1b, hbY⟩ := mem_Icc.mp hb
        obtain ⟨h1a, hab⟩ := mem_Ico.mp haIco
        obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hell
        have hd_a : u.2.2 ∣ u.2.1 := hdvd.trans (Nat.gcd_dvd_left _ _)
        have hd_b : u.2.2 ∣ u.1 := hdvd.trans (Nat.gcd_dvd_right _ _)
        have h1d : 1 ≤ u.2.2 := Nat.pos_of_dvd_of_pos hd_b h1b
        have hdY : u.2.2 ≤ Y := (Nat.le_of_dvd h1b hd_b).trans hbY
        have hda_eq : u.2.2 * (u.2.1 / u.2.2) = u.2.1 := Nat.mul_div_cancel' hd_a
        have hdb_eq : u.2.2 * (u.1 / u.2.2) = u.1 := Nat.mul_div_cancel' hd_b
        have hdc : u.2.2.Coprime 6 := (Nat.coprime_mul_iff_left.mp hc6).1.coprime_dvd_left hd_a
        have hm2_1 : 1 ≤ u.1 / u.2.2 := by
          rw [Nat.le_div_iff_mul_le h1d, one_mul]; exact Nat.le_of_dvd h1b hd_b
        have hm2_Y : u.1 / u.2.2 ≤ Y / u.2.2 := Nat.div_le_div_right hbY
        have hm1_1 : 1 ≤ u.2.1 / u.2.2 := by
          rw [Nat.le_div_iff_mul_le h1d, one_mul]; exact Nat.le_of_dvd h1a hd_a
        have hm12 : u.2.1 / u.2.2 < u.1 / u.2.2 := by
          rw [← Nat.mul_lt_mul_left h1d, hda_eq, hdb_eq]; exact hab
        have hm21 : u.1 / u.2.2 < 2 * (u.2.1 / u.2.2) := by
          rw [← Nat.mul_lt_mul_left h1d, hdb_eq,
            show u.2.2 * (2 * (u.2.1 / u.2.2)) = 2 * (u.2.2 * (u.2.1 / u.2.2)) by ring, hda_eq]
          exact hba
        exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1d, hdY⟩, hdc⟩,
          mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm2_1, hm2_Y⟩,
            mem_filter.mpr ⟨mem_Ico.mpr ⟨hm1_1, hm12⟩, hm21⟩⟩⟩,
          by simpa [hda_eq, hdb_eq] using hc6⟩
      · intro t ht
        obtain ⟨hell, _⟩ := mem_sigma.mp (mem_filter.mp ht).1
        have h1d : 0 < t.1 := (mem_Icc.mp (mem_filter.mp hell).1).1
        rcases t with ⟨d, m₂, m₁⟩
        change (⟨d, d * m₂ / d, d * m₁ / d⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) = ⟨d, m₂, m₁⟩
        rw [Nat.mul_div_cancel_left m₂ h1d, Nat.mul_div_cancel_left m₁ h1d]
      · intro u hu
        obtain ⟨_, ha⟩ := mem_sigma.mp hu
        obtain ⟨_, hell⟩ := mem_sigma.mp ha
        have hd := (Nat.mem_divisors.mp hell).1
        rcases u with ⟨b, a, d⟩
        change (⟨d * (b / d), d * (a / d), d⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) = ⟨b, a, d⟩
        rw [Nat.mul_div_cancel' (hd.trans (Nat.gcd_dvd_right _ _)),
          Nat.mul_div_cancel' (hd.trans (Nat.gcd_dvd_left _ _))]
      · intro _ _; rfl
    rw [hbij2]
    unfold P₂
    rw [sum_sigma]
    have hinner2 (b : ℕ) :
        (∑ x ∈ ((Ico 1 b).filter fun a => b < 2 * a ∧ (a * b).Coprime 6).sigma
            (fun a => (a.gcd b).divisors),
            2 * (μ x.2 : ℝ) * coprimeWeight x.1 * coprimeWeight b *
              (1 / (b : ℝ) - 1 / (2 * (x.1 : ℝ)))) =
          ∑ a ∈ rows b,
            2 * (μ a : ℝ) * (μ b : ℝ) * (1 / (b : ℝ) - 1 / (2 * (a : ℝ))) *
              (density (6 * a * b) / density 6) := by
      rw [sum_sigma]
      have hdsum (a : ℕ) :
          (∑ ell ∈ (a.gcd b).divisors,
              2 * (μ ell : ℝ) * coprimeWeight a * coprimeWeight b *
                (1 / (b : ℝ) - 1 / (2 * (a : ℝ)))) =
            if a.Coprime b then
              2 * coprimeWeight a * coprimeWeight b * (1 / (b : ℝ) - 1 / (2 * (a : ℝ)))
            else 0 := by
        have hfac :
            (∑ ell ∈ (a.gcd b).divisors,
                2 * (μ ell : ℝ) * coprimeWeight a * coprimeWeight b *
                  (1 / (b : ℝ) - 1 / (2 * (a : ℝ)))) =
              (∑ ell ∈ (a.gcd b).divisors, (μ ell : ℝ)) *
                (2 * coprimeWeight a * coprimeWeight b * (1 / (b : ℝ) - 1 / (2 * (a : ℝ)))) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro ell _
          ring
        rw [hfac, sum_moebius_divisors]
        change (if a.gcd b = 1 then (1 : ℝ) else 0) * _ = _
        have hc : a.gcd b = 1 ↔ a.Coprime b := Nat.coprime_iff_gcd_eq_one.symm
        rw [if_congr hc rfl rfl]
        split_ifs <;> ring
      simp_rw [hdsum, ← sum_filter]
      have hrows : ((Ico 1 b).filter fun a => b < 2 * a ∧ (a * b).Coprime 6).filter
          (fun a => a.Coprime b) = rows b := by
        unfold rows
        ext a
        simp only [mem_filter, mem_Ico]
        tauto
      rw [hrows]
      apply sum_congr rfl
      intro a ha
      obtain ⟨haIco, _, hab, h6⟩ := mem_filter.mp ha
      obtain ⟨h1a, hablt⟩ := mem_Ico.mp haIco
      have h1b : 1 ≤ b := h1a.trans hablt.le
      rw [mul_assoc (2 : ℝ) (coprimeWeight a) (coprimeWeight b),
        coprimeWeight_mul_eq_density h1a h1b hab h6]
      ring
    simp_rw [hinner2]
    unfold pairCoefficient
    rw [sum_div]
    apply sum_congr rfl
    intro b _
    rw [sum_div]
    apply sum_congr rfl
    intro a _
    ring
  rw [hdiag_sum, hoff_sum]

/-! ### 1D. Unconditional sign-flip theorem for `highPairs` -/

/-- Whenever a finite truncation height `Y` satisfies `1/2 + C(Y)/ρ(6) < 0`
(verified rigorously for `Y = 64,463`, `65,000`, `70,000`, ...), the high-pair
sum `H_Y(N)` turns strictly positive and grows at least linearly in `N`. -/
theorem highPairs_eventually_positive_of_coeff_neg (Y : ℕ)
    (hneg : (1 : ℝ) / 2 + pairCoefficient Y / density 6 < 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      bandSum N ^ 2 + c * (N : ℝ) ≤ ∑ z ∈ highPairs N Y, pairWeight z := by
  have hrho : 0 < density 6 := density_six_pos
  have hdelta_neg : density 6 / 2 + pairCoefficient Y < 0 := by
    have hmul := mul_lt_mul_of_pos_right hneg hrho
    have hrhs : ((1 : ℝ) / 2 + pairCoefficient Y / density 6) * density 6 =
        density 6 / 2 + pairCoefficient Y := by
      field_simp [hrho.ne']
    linarith
  let δ : ℝ := -(density 6 / 2 + pairCoefficient Y)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨A, hA, herr⟩ := height_error (e := (1 / 2 : ℝ)) (by norm_num)
  let B : ℝ := 96 + A * (Y : ℝ) ^ (2 : ℝ)
  have hB : 0 < B := by positivity
  let c : ℝ := δ / 2
  have hc : 0 < c := by positivity
  let thresh : ℕ := ⌈(B / c) ^ 2⌉₊ + 1
  let N₀ : ℕ := max (max 2 (2 * Y)) thresh
  refine ⟨c, hc, N₀, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left 2 (2 * Y)).trans ((le_max_left _ thresh).trans hN)
  have h2YN : 2 * Y ≤ N := (le_max_right 2 (2 * Y)).trans ((le_max_left _ thresh).trans hN)
  have hNt : thresh ≤ N := (le_max_right _ thresh).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2Yr : 2 * (Y : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2YN
  have hlow := herr (N : ℝ) Y h2Yr
  rw [show (3 / 2 + 1 / 2 : ℝ) = 2 by norm_num, ← actual_reindex N Y] at hlow
  change |∑ z ∈ actualPairs N Y, pairWeight z - (N : ℝ) * pairCoefficient Y| ≤
    A * Real.sqrt N * (Y : ℝ) ^ (2 : ℝ) at hlow
  have hdiag := bandDiagonal_asymptotic N hN2
  have hsplit := cube_root_balance_identity N Y
  have hsqrt_le : B * Real.sqrt N ≤ c * (N : ℝ) := by
    have hBc : B / c ≤ Real.sqrt N := by
      have hceil : (B / c) ^ 2 ≤ (thresh : ℝ) := by
        have h1 : (B / c) ^ 2 ≤ (⌈(B / c) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈(B / c) ^ 2⌉₊ : ℝ) ≤ (thresh : ℝ) := by
          exact_mod_cast Nat.le_succ _
        exact h1.trans h2
      have hleN : (B / c) ^ 2 ≤ (N : ℝ) := hceil.trans (by exact_mod_cast hNt)
      exact (Real.le_sqrt (by positivity) hNpos.le).mpr hleN
    have hmul := mul_le_mul_of_nonneg_right hBc hc.le
    rw [div_mul_cancel₀ B hc.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg N)
    calc B * Real.sqrt N ≤ (Real.sqrt N * c) * Real.sqrt N := hmul2
      _ = c * (Real.sqrt N * Real.sqrt N) := by ring
      _ = c * (N : ℝ) := by rw [Real.mul_self_sqrt hNpos.le]
  have hlow_ub : ∑ z ∈ actualPairs N Y, pairWeight z ≤
      (N : ℝ) * pairCoefficient Y + A * Real.sqrt N * (Y : ℝ) ^ (2 : ℝ) := by
    linarith [(abs_le.mp hlow).2]
  have hdiag_ub : bandDiagonal N ≤ (N : ℝ) * (density 6 / 2) + 96 * Real.sqrt N := by
    linarith [(abs_le.mp hdiag).2]
  have hhigh_lb : bandSum N ^ 2 + δ * (N : ℝ) - B * Real.sqrt N ≤
      ∑ z ∈ highPairs N Y, pairWeight z := by
    dsimp [B, δ]
    linarith [hsplit, hlow_ub, hdiag_ub]
  dsimp [c] at hsqrt_le ⊢
  linarith [hhigh_lb, hsqrt_le]

/-! ### 1E. Sharp residual gap & full equivalence with band cancellation -/

theorem residual_sharp_band_gap (N Y : ℕ) (hN : 2 ≤ N) :
    |((∑ z ∈ highPairs N Y, pairWeight z) + (N : ℝ) * pairCoefficient Y) -
        (bandSum N ^ 2 - (N : ℝ) * (density 6 / 2))| ≤
      96 * Real.sqrt N +
        |(∑ z ∈ actualPairs N Y, pairWeight z) - (N : ℝ) * pairCoefficient Y| := by
  have hsplit := cube_root_balance_identity N Y
  have hdiag := bandDiagonal_asymptotic N hN
  have hid : ((∑ z ∈ highPairs N Y, pairWeight z) + (N : ℝ) * pairCoefficient Y) -
      (bandSum N ^ 2 - (N : ℝ) * (density 6 / 2)) =
      -(bandDiagonal N - (N : ℝ) * (density 6 / 2)) -
        ((∑ z ∈ actualPairs N Y, pairWeight z) - (N : ℝ) * pairCoefficient Y) := by
    linarith [hsplit]
  rw [hid]
  have htri := abs_sub (-(bandDiagonal N - (N : ℝ) * (density 6 / 2)))
    ((∑ z ∈ actualPairs N Y, pairWeight z) - (N : ℝ) * pairCoefficient Y)
  rw [abs_neg] at htri
  linarith

/-- Unconditional full equivalence: the one-sided García high-pair upper bound
at `Y = ⌊N^(1/3)⌋` holds for all `ε > 0` if and only if `bandSum N` obeys
square-root cancellation `|V(N)| ≤ K_ε N^(1/2 + ε)`. -/
theorem cube_root_upper_bound_iff_band_bound :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      let Y := Nat.nthRoot 3 N
      (∑ z ∈ highPairs N Y, pairWeight z) + (N : ℝ) * pairCoefficient Y ≤
        C * (N : ℝ) ^ (1 + ε)) ↔
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      |bandSum N| ≤ K * (N : ℝ) ^ (1 / 2 + ε)) := by
  constructor
  · intro hhigh ε hε
    obtain ⟨C, _, hC⟩ := hhigh (2 * ε) (by linarith)
    obtain ⟨A, hA, herr⟩ := actual_cube_root_error (e := 2 * ε) (by linarith)
    let K : ℝ := Real.sqrt (C + 1 + A)
    have hCpos : 0 < C + 1 + A := by linarith
    refine ⟨K, Real.sqrt_pos.mpr hCpos, fun N hN => ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let Y := Nat.nthRoot 3 N
    have hsq_le : bandSum N ^ 2 ≤ (C + 1 + A) * (N : ℝ) ^ (1 + 2 * ε) := by
      have h1 := hC N hN
      have h2 := herr N hN
      have hdiag := (bandDiagonal_bounds N).2
      have hsplit := cube_root_balance_identity N Y
      have hlin : (N : ℝ) ≤ (N : ℝ) ^ (1 + 2 * ε) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (1 : ℝ) ≤ 1 + 2 * ε)
      have hlow_abs : ∑ z ∈ actualPairs N Y, pairWeight z - (N : ℝ) * pairCoefficient Y ≤
          A * (N : ℝ) ^ (1 + 2 * ε) := by
        change ∑ z ∈ actualPairs N Y, 2 * (μ z.1 : ℝ) * (μ z.2 : ℝ) -
          (N : ℝ) * pairCoefficient Y ≤ _
        exact (abs_le.mp h2).2
      linarith [h1, hdiag, hsplit, hlin, hlow_abs]
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hCpos.le] at hsqrt
    have hrpow : Real.sqrt ((N : ℝ) ^ (1 + 2 * ε)) = (N : ℝ) ^ (1 / 2 + ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      congr 1
      ring
    rwa [hrpow] at hsqrt
  · intro hband ε hε
    obtain ⟨K, _, hK⟩ := hband (ε / 2) (by linarith)
    obtain ⟨C, hC, hbound⟩ := cube_root_balance_of_band hε hK
    refine ⟨C, hC, fun N hN => (le_abs_self _).trans (hbound N hN)⟩

#print axioms ramanujanSum_one
#print axioms ramanujan_pair_factorization
#print axioms pairWeight_eq_ramanujan
#print axioms density_six
#print axioms bandDiagonal_asymptotic
#print axioms pairCoefficient_discrete_square_identity
#print axioms highPairs_eventually_positive_of_coeff_neg
#print axioms residual_sharp_band_gap
#print axioms cube_root_upper_bound_iff_band_bound

end

end AtlasPairs.SupercharUnconditional

