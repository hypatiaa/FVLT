import Mathlib

/-! Count an open arc using *all* lifts of a cyclic mesh, so arcs may cross the origin. -/
namespace RosetteSmallPrime.Arc
open Finset

noncomputable def lifts (Q : ℕ) (a b : ℝ) : Finset ℤ :=
  Ioo ⌊(Q : ℝ) * a⌋ ⌈(Q : ℝ) * b⌉

@[simp] theorem mem_lifts {Q : ℕ} {a b : ℝ} {t : ℤ} :
    t ∈ lifts Q a b ↔ (Q : ℝ)*a < t ∧ (t : ℝ) < Q*b := by
  simp [lifts, Int.floor_lt, Int.lt_ceil]

noncomputable def ticks (Q : ℕ) (a b : ℝ) : Finset (ZMod Q) :=
  (lifts Q a b).image (fun t : ℤ => (t : ZMod Q))

theorem mem_ticks {Q : ℕ} {a b : ℝ} {t : ZMod Q} :
    t ∈ ticks Q a b ↔ ∃ k : ℤ, (Q : ℝ)*a < k ∧ (k : ℝ) < Q*b ∧ (k : ZMod Q) = t := by
  simp only [ticks, mem_image, mem_lifts, and_assoc]

theorem card_ticks (Q : ℕ) (hQ : 0 < Q) (a b : ℝ) (hab : a < b) (hwidth : b-a ≤ 1) :
    ((ticks Q a b).card : ℤ) = ⌈(Q : ℝ)*b⌉ - ⌊(Q : ℝ)*a⌋ - 1 := by
  have qpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have width : (Q : ℝ)*b - Q*a ≤ Q := by nlinarith [mul_le_mul_of_nonneg_left hwidth qpos.le]
  have hinj : Set.InjOn (fun k : ℤ => (k : ZMod Q)) (lifts Q a b : Set ℤ) := by
    intro k hk j hj heq
    obtain ⟨hka,hkb⟩ := mem_lifts.mp hk
    obtain ⟨hja,hjb⟩ := mem_lifts.mp hj
    obtain ⟨v,hv⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k j Q).mp heq
    have low : -(Q : ℤ) < j-k := by exact_mod_cast (show -(Q : ℝ) < (j : ℝ)-k by linarith)
    have high : j-k < (Q : ℤ) := by exact_mod_cast (show (j : ℝ)-k < Q by linarith)
    have hzero : v = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hl|hr
      · have hv1 : v ≤ -1 := by omega
        have hw := mul_le_mul_of_nonneg_left hv1 (Int.natCast_nonneg Q)
        simp at hw
        omega
      · have hv1 : (1 : ℤ) ≤ v := by omega
        have hw := mul_le_mul_of_nonneg_left hv1 (Int.natCast_nonneg Q)
        simp at hw
        omega
    simp [hzero] at hv
    omega
  rw [ticks, card_image_of_injOn hinj]
  exact Int.card_Ioo_of_lt _ _ (Int.floor_lt_ceil_of_lt (mul_lt_mul_of_pos_left hab qpos))

theorem one_arc_error (Q : ℕ) (hQ : 0 < Q) (a b : ℝ) (hab : a < b) (hw : b-a ≤ 1) :
    |((ticks Q a b).card : ℝ) - Q*(b-a)| ≤ 1 := by
  have e := card_ticks Q hQ a b hab hw
  have er : ((ticks Q a b).card : ℝ) =
      (⌈(Q : ℝ)*b⌉ : ℝ) - (⌊(Q : ℝ)*a⌋ : ℝ) - 1 := by exact_mod_cast e
  rw [er, abs_le, mul_sub]
  constructor
  · linarith [Int.le_ceil ((Q : ℝ)*b), Int.floor_le ((Q : ℝ)*a)]
  · linarith [Int.ceil_lt_add_one ((Q : ℝ)*b), Int.lt_floor_add_one ((Q : ℝ)*a)]

theorem union_error {ι : Type*} (s : Finset ι) (Q : ℕ) (hQ : 0 < Q)
    (a b : ι → ℝ) (hpos : ∀ i ∈ s, a i < b i) (hw : ∀ i ∈ s, b i-a i ≤ 1)
    (hd : (s : Set ι).PairwiseDisjoint fun i => ticks Q (a i) (b i)) :
    |((s.biUnion fun i => ticks Q (a i) (b i)).card : ℝ)/Q - ∑ i ∈ s, (b i-a i)|
      ≤ (s.card : ℝ)/Q := by
  have hp : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [card_biUnion hd, Nat.cast_sum, div_sub' hp.ne', abs_div, abs_of_pos hp]
  apply (div_le_div_iff_of_pos_right hp).mpr
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, |((ticks Q (a i) (b i)).card : ℝ) - Q*(b i-a i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      simpa [mul_comm] using one_arc_error Q hQ (a i) (b i) (hpos i hi) (hw i hi)
    _ = _ := by simp

open Polynomial Complex

/-- The real polynomial is expressed after shifting its occupied exponents
to start at zero. On the unit circle such a shift preserves magnitude. -/
noncomputable def levelAux (p : ℝ[X]) (T : ℝ) : ℂ[X] :=
  (p * p.reverse - C T * X ^ p.natDegree).map Complex.ofRealHom

theorem degree_levelAux (p : ℝ[X]) (T : ℝ) : (levelAux p T).natDegree ≤ 2*p.natDegree := by
  apply natDegree_map_le.trans
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_mul_le ..).trans (by have := p.reverse_natDegree_le; omega)
  · exact (natDegree_C_mul_X_pow_le ..).trans (by omega)

theorem eval_levelAux (p : ℝ[X]) (T : ℝ) (z : ℂ) (hu : ‖z‖ = 1) :
    (levelAux p T).eval z =
      z ^ p.natDegree * ((‖p.eval₂ Complex.ofRealHom z‖ ^ 2 - T : ℝ) : ℂ) := by
  have hz : z ≠ 0 := by intro h; simp [h] at hu
  have hmul := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq, hu] at hmul
  have hzconj : (starRingEnd ℂ) z = z⁻¹ := by
    apply mul_left_cancel₀ hz
    simpa [hz] using hmul
  have heq : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext r
    simp
  have hc := p.hom_eval₂ Complex.ofRealHom (starRingEnd ℂ) z
  rw [heq, hzconj] at hc
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have hr := eval₂_reverse_mul_pow Complex.ofRealHom z⁻¹ p
  simp only [invOf_eq_inv, inv_inv, inv_pow] at hr
  have hr' : p.reverse.eval₂ Complex.ofRealHom z =
      p.eval₂ Complex.ofRealHom z⁻¹ * z ^ p.natDegree := by
    rw [← hr, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hz), mul_one]
  simp only [levelAux, eval_map, eval₂_sub, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, hr',
    ← hc, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sub]
  change _ = z ^ p.natDegree * _
  change _ - (T : ℂ) * _ = _
  push_cast
  ring

theorem root_levelAux_iff (p : ℝ[X]) (T : ℝ) (z : ℂ) (hu : ‖z‖ = 1) :
    (levelAux p T).IsRoot z ↔ ‖p.eval₂ Complex.ofRealHom z‖^2 = T := by
  have hz : z ≠ 0 := by intro h; simp [h] at hu
  rw [IsRoot.def, eval_levelAux p T z hu, mul_eq_zero]
  simp only [pow_ne_zero _ hz, false_or, Complex.ofReal_eq_zero, sub_eq_zero]

noncomputable def phase (u : ℝ) : ℂ := Complex.exp (2 * Real.pi * u * Complex.I)

/-- A counted endpoint incidence is one copy of its phase in the root multiset.
Two components meeting at a tangent need two copies of the same phase. -/
theorem discrepancy_of_boundary_certificate {ι : Type*} (s : Finset ι) (Q : ℕ) (hQ : 0<Q)
    (a b : ι → ℝ) (hpos : ∀ i ∈ s, a i < b i) (hw : ∀ i ∈ s, b i - a i ≤ 1)
    (hd : (s : Set ι).PairwiseDisjoint fun i => ticks Q (a i) (b i))
    (p : ℝ[X]) (T : ℝ)
    (hboundary : s.val.map (fun i => phase (a i)) + s.val.map (fun i => phase (b i))
      ≤ (levelAux p T).roots) :
    |((s.biUnion fun i => ticks Q (a i) (b i)).card : ℝ)/Q - ∑ i ∈ s, (b i-a i)|
      ≤ (p.natDegree : ℝ)/Q := by
  have hc := (Multiset.card_le_card hboundary).trans
    ((Polynomial.card_roots' _).trans (degree_levelAux p T))
  simp only [Multiset.card_add, Multiset.card_map, Finset.card_val] at hc
  apply (union_error s Q hQ a b hpos hw hd).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
  exact_mod_cast (show s.card ≤ p.natDegree by omega)

end RosetteSmallPrime.Arc
