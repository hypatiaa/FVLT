import PolynomialModes
import ModeCCR

/-! Conversion of the four finite oscillator transitions to a single signed
mode relation on the full polynomial space. -/

noncomputable section
namespace FVLT.VacuumOperators

private theorem oscillator_difference (a b : ℕ) :
    oscillator ((a : ℤ)-b) =
      if b < a then annihilate (a-b) else if a < b then create (b-a) else 0 := by
  split_ifs with h h'
  · have he : (a : ℤ)-b = ((a-b : ℕ) : ℤ) := by omega
    rw [he, oscillator_pos _ (by omega)]
  · have he : (a : ℤ)-b = -((b-a : ℕ) : ℤ) := by omega
    rw [he, oscillator_neg _ (by omega)]
  · have he : (a : ℤ)-b = 0 := by omega
    rw [he, oscillator_zero]

private theorem oscillator_difference_rev (a b : ℕ) :
    oscillator ((a : ℤ)-b) =
      if a < b then create (b-a) else if b < a then annihilate (a-b) else 0 := by
  rw [oscillator_difference]
  split_ifs <;> first | rfl | omega

private theorem pos_args {k : ℤ} (h : 0 < k) :
    oscillator k = annihilate k.natAbs := by
  have e : k = (k.natAbs : ℤ) := Int.eq_natAbs_of_nonneg h.le
  conv_lhs => rw [e, oscillator_pos _ (by omega)]

private theorem neg_args {k : ℤ} (h : k < 0) :
    oscillator k = create k.natAbs := by
  have e : k = -(k.natAbs : ℤ) := by omega
  conv_lhs => rw [e, oscillator_neg _ (by omega)]

private theorem signed_finite_bracket (c : ℕ) (m k : ℤ) (hc : k.natAbs < c) :
    rightBracket (oscillator k) (truncMode m c) = (-(k : ℚ)) • oscillator (m+k) := by
  by_cases hk0 : k = 0
  · subst k
    simp [rightBracket]
  have hkabs : 0 < k.natAbs := by omega
  by_cases hkn : k < 0
  · have hkz : k = -(k.natAbs : ℤ) := by omega
    have hkq : (k : ℚ) = -(k.natAbs : ℚ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℚ)) hkz
    rw [neg_args hkn, hkq, neg_neg]
    by_cases hmn : m < 0
    · rw [truncMode, ite_eq_left hmn, neg_create_bracket _ _ _ hkabs hc]
      have he : m+k = -((m.natAbs+k.natAbs : ℕ) : ℤ) := by omega
      rw [he, oscillator_neg _ (by omega)]
    · rw [truncMode, ite_eq_right hmn, pos_create_bracket _ _ _ hkabs hc]
      have he : m+k = (m.natAbs : ℤ)-k.natAbs := by omega
      rw [he, oscillator_difference]
  · have hkp : 0 < k := by omega
    have hkq : (k : ℚ) = (k.natAbs : ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun a : ℤ => (a : ℚ)) (Int.eq_natAbs_of_nonneg hkp.le)
    rw [pos_args hkp, hkq]
    by_cases hmn : m < 0
    · rw [truncMode, ite_eq_left hmn, neg_ann_bracket _ _ _ hkabs hc]
      have he : m+k = (k.natAbs : ℤ)-m.natAbs := by omega
      rw [he, oscillator_difference_rev]
      split_ifs <;> apply LinearMap.ext <;> intro v <;> simp
    · rw [truncMode, ite_eq_right hmn, pos_ann_bracket _ _ _ hkabs hc]
      have he : m+k = ((m.natAbs+k.natAbs : ℕ) : ℤ) := by omega
      rw [he, oscillator_pos _ (by omega)]
      ext v
      simp

theorem mode_oscillator (m k : ℤ) (v : Fock) :
    mode m (oscillator k v) - oscillator k (mode m v) = (-(k : ℚ)) • oscillator (m+k) v := by
  let c := max k.natAbs (max (v.vars.sup id) ((oscillator k v).vars.sup id)) + 1
  rw [mode_eq_truncMode m (oscillator k v) (c := c) (by dsimp [c]; omega),
    mode_eq_truncMode m v (c := c) (by dsimp [c]; omega)]
  exact congrArg (fun A : OscEnd => A v) (signed_finite_bracket c m k (by dsimp [c]; omega))

end FVLT.VacuumOperators
