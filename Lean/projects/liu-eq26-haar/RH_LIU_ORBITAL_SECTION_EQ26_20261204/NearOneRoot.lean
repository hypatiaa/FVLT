import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! The square-root branch in Liu §10.4, over a complete ultrametric normed field.
The fixed-point equation uses a derivative that is a unit even at dyadic places. -/

noncomputable section

namespace Liu.NearOneRoot

open scoped NNReal

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem quad_dist {u v : K} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖(u ^ 2 + u) - (v ^ 2 + v)‖ = ‖u - v‖ := by
  have hsum : ‖u + v‖ < 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt_iff.mpr ⟨hu, hv⟩)
  have hunit : ‖u + v + 1‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hsum.ne)]
    simpa using max_eq_right hsum.le
  rw [show (u ^ 2 + u) - (v ^ 2 + v) = (u - v) * (u + v + 1) by ring,
    norm_mul, hunit, mul_one]

theorem existsUnique_quad [CompleteSpace K] {c : K} (hc : ‖c‖ < 1) :
    ∃! u : K, ‖u‖ < 1 ∧ u ^ 2 + u = c := by
  let s := Metric.closedBall (0 : K) ‖c‖
  let f : K → K := fun u => c - u ^ 2
  have hnorm : ∀ u ∈ s, ‖u‖ ≤ ‖c‖ := by
    intro u hu
    simpa [s, Metric.mem_closedBall, dist_eq_norm] using hu
  have hmaps : Set.MapsTo f s s := by
    intro u hu
    have hub := hnorm u hu
    change dist (f u) 0 ≤ ‖c‖
    simp only [dist_eq_norm, sub_zero, f]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_neg, norm_pow, pow_two]
    calc
      ‖u‖ * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (hub.trans hc.le) (norm_nonneg u)
      _ ≤ ‖c‖ := by simpa using hub
  have hcontract : ContractingWith ‖c‖₊ (hmaps.restrict f s s) := by
    refine ⟨by exact_mod_cast hc, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    have huv : ‖(u : K) + v‖ ≤ ‖c‖ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hnorm u u.property) (hnorm v v.property))
    change dist (f u) (f v) ≤ ‖c‖ * dist (u : K) (v : K)
    rw [dist_eq_norm, dist_eq_norm,
      show f u - f v = ((v : K) + u) * ((v : K) - u) by dsimp [f]; ring,
      norm_mul, add_comm (v : K), norm_sub_rev]
    exact mul_le_mul_of_nonneg_right huv (norm_nonneg _)
  have hzero : (0 : K) ∈ s := by simp [s]
  have hcomplete : CompleteSpace s :=
    (Metric.isClosed_closedBall : IsClosed s).isComplete.completeSpace_coe
  obtain ⟨u, hu, _⟩ := hcontract.exists_fixedPoint ⟨0, hzero⟩ (edist_ne_top _ _)
  have huEq : f (u : K) = u := congrArg Subtype.val hu
  have huNorm : ‖(u : K)‖ < 1 := (hnorm u u.property).trans_lt hc
  have huRoot : (u : K) ^ 2 + u = c := by
    dsimp [f] at huEq
    linear_combination -huEq
  refine ⟨u, ⟨huNorm, huRoot⟩, ?_⟩
  intro v hv
  have h := quad_dist hv.1 huNorm
  rw [hv.2, huRoot, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h
  exact h

/-- Normalized neighborhood of all inputs for the branch in §10.4. -/
abbrev Domain (K : Type*) [NormedField K] : Type _ := {d : K // ‖(d - 1) / 4‖ < 1}

theorem isOpen_domain : IsOpen {d : K | ‖(d - 1) / 4‖ < 1} :=
  isOpen_lt (((continuous_id.sub continuous_const).div_const (4 : K)).norm)
    continuous_const

variable [CompleteSpace K]

/-- The unique solution in the open unit ball of the normalized quadratic. -/
def correction (d : Domain K) : K := Classical.choose (existsUnique_quad d.property).exists

theorem correction_spec (d : Domain K) :
    ‖correction d‖ < 1 ∧ correction d ^ 2 + correction d = ((d : K) - 1) / 4 :=
  Classical.choose_spec (existsUnique_quad d.property).exists

/-- The chart uses a strict ball of radius `‖2‖`, including when `‖2‖ < 1`. -/
def root (d : Domain K) : K := 1 + 2 * correction d

theorem root_sq [CharZero K] (d : Domain K) : root d ^ 2 = (d : K) := by
  have h := (correction_spec d).2
  have hfour : (4 : K) ≠ 0 := by norm_num
  rw [eq_div_iff hfour] at h
  unfold root
  linear_combination h

theorem root_close [CharZero K] (d : Domain K) : ‖root d - 1‖ < ‖(2 : K)‖ := by
  have htwo : (2 : K) ≠ 0 := by norm_num
  rw [root, add_sub_cancel_left, norm_mul]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr htwo) (correction_spec d).1

theorem root_unique [CharZero K] (d : Domain K) {z : K} (hz : z ^ 2 = (d : K))
    (hzClose : ‖z - 1‖ < ‖(2 : K)‖) : z = root d := by
  have htwo : (2 : K) ≠ 0 := by norm_num
  let v : K := (z - 1) / 2
  have hv : ‖v‖ < 1 := by
    rw [show v = (z - 1) / 2 by rfl, norm_div, div_lt_iff₀ (norm_pos_iff.mpr htwo), one_mul]
    exact hzClose
  have hvRoot : v ^ 2 + v = ((d : K) - 1) / 4 := by
    calc
      v ^ 2 + v = (z ^ 2 - 1) / 4 := by dsimp [v]; ring
      _ = _ := by rw [hz]
  have h := quad_dist hv (correction_spec d).1
  rw [hvRoot, (correction_spec d).2, sub_self, norm_zero, eq_comm, norm_eq_zero,
    sub_eq_zero] at h
  rw [root, ← h]
  dsimp [v]
  field_simp
  ring

theorem root_one [CharZero K] : root (⟨1, by simp⟩ : Domain K) = 1 := by
  symm
  apply root_unique <;> simp

theorem correction_dist (d e : Domain K) :
    dist (correction d) (correction e) = dist (((d : K) - 1) / 4) (((e : K) - 1) / 4) := by
  simp only [dist_eq_norm]
  rw [← (correction_spec d).2, ← (correction_spec e).2]
  exact (quad_dist (correction_spec d).1 (correction_spec e).1).symm

theorem continuous_correction : Continuous (correction : Domain K → K) := by
  let f : Domain K → K := fun d => ((d : K) - 1) / 4
  have hf : Continuous f := (continuous_subtype_val.sub continuous_const).div_const 4
  rw [Metric.continuous_iff] at hf ⊢
  intro d ε hε
  obtain ⟨δ, hδ, h⟩ := hf d ε hε
  exact ⟨δ, hδ, fun e he => correction_dist e d ▸ h e he⟩

theorem continuous_root : Continuous (root : Domain K → K) :=
  continuous_const.add (continuous_const.mul continuous_correction)

theorem norm_root [CharZero K] (d : Domain K) : ‖root d‖ = 1 := by
  have htwo : ‖(2 : K)‖ ≤ 1 := by
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one K 2
  have hsmall : ‖root d - 1‖ < 1 := (root_close d).trans_le htwo
  rw [← sub_add_cancel (root d) 1,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using hsmall.ne),
    norm_one, max_eq_right hsmall.le]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem norm_inv_sub_one {z : K} (hz : ‖z‖ = 1) : ‖z⁻¹ - 1‖ = ‖z - 1‖ := by
  have hz' : z ≠ 0 := by
    intro he
    simp [he] at hz
  have heq : z⁻¹ - 1 = (1 - z) / z := by
    rw [eq_div_iff hz', sub_mul, inv_mul_cancel₀ hz', one_mul]
  rw [heq, norm_div, hz, div_one, norm_sub_rev]

/-- The normalized neighborhood is preserved by inversion. -/
def invDomain [CharZero K] (d : Domain K) : Domain K := by
  have hd : ‖(d : K)‖ = 1 := by rw [← root_sq d, norm_pow, norm_root, one_pow]
  refine ⟨(d : K)⁻¹, ?_⟩
  rw [norm_div, norm_inv_sub_one hd, ← norm_div]
  exact d.property

@[simp] theorem coe_invDomain [CharZero K] (d : Domain K) :
    (invDomain d : K) = (d : K)⁻¹ := rfl

/-- Inversion preserves the selected branch, including in the dyadic ball. -/
theorem root_inv [CharZero K] (d : Domain K) : root (invDomain d) = (root d)⁻¹ := by
  symm
  apply root_unique
  · rw [inv_pow, root_sq]
    rfl
  · rw [norm_inv_sub_one (norm_root d)]
    exact root_close d

/-- The two coordinate roots give the aligned scalar for a split pair with swap involution. -/
theorem split_root_star_ratio [CharZero K] {b : K × K} (hb₁ : b.1 ≠ 0)
    (h : ‖(b.2 / b.1 - 1) / 4‖ < 1) :
    let d : Domain K := ⟨b.2 / b.1, h⟩
    let r := (root d, root (invDomain d))
    r ^ 2 = b.swap / b ∧ r * r.swap = 1 ∧ r * b = r.swap * b.swap := by
  let d : Domain K := ⟨b.2 / b.1, h⟩
  change (root d, root (invDomain d)) ^ 2 = b.swap / b ∧
    (root d, root (invDomain d)) * (root (invDomain d), root d) = 1 ∧
    (root d, root (invDomain d)) * b = (root (invDomain d), root d) * b.swap
  have hr : root d ≠ 0 := by
    intro he
    simpa [he] using norm_root d
  have halign : root d * b.1 = (root d)⁻¹ * b.2 := by
    have hs : root d ^ 2 * b.1 = b.2 := by
      rw [root_sq]
      exact div_mul_cancel₀ _ hb₁
    rw [← hs, ← mul_assoc, pow_two, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext
    · exact root_sq d
    · change root (invDomain d) ^ 2 = b.1 / b.2
      rw [root_sq]
      exact inv_div _ _
  · rw [root_inv]
    exact Prod.ext (mul_inv_cancel₀ hr) (inv_mul_cancel₀ hr)
  · rw [root_inv]
    exact Prod.ext halign halign.symm

/-- The branch is compatible with a norm-preserving involution at inputs of norm one
under the involution. -/
theorem root_mul_star [CharZero K] [StarRing K]
    (hstar : ∀ z : K, ‖star z‖ = ‖z‖) (d : Domain K)
    (hd : (d : K) * star (d : K) = 1) : root d * star (root d) = 1 := by
  let z := root d * star (root d)
  have hsq : z ^ 2 = 1 := by
    change (root d * star (root d)) ^ 2 = 1
    rw [mul_pow, ← star_pow, root_sq, hd]
  have hnorm : ‖star (root d)‖ = 1 := (hstar _).trans (norm_root d)
  have hconj : ‖star (root d) - 1‖ < ‖(2 : K)‖ := by
    rw [← star_one K, ← star_sub, hstar]
    exact root_close d
  have hclose : ‖z - 1‖ < ‖(2 : K)‖ := by
    rw [show z - 1 = (root d - 1) * star (root d) + (star (root d) - 1) by
      dsimp [z]
      ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt_iff.mpr ⟨?_, hconj⟩)
    rw [norm_mul, hnorm, mul_one]
    exact root_close d
  exact (root_unique (⟨1, by simp⟩ : Domain K) hsq hclose).trans root_one

/-- The normalized ratio from Liu §10.4 gives the two scalar identities for the section. -/
theorem root_star_ratio [CharZero K] [StarRing K]
    (hstar : ∀ z : K, ‖star z‖ = ‖z‖) {b : K} (hb : b ≠ 0)
    (h : ‖(star b / b - 1) / 4‖ < 1) :
    let r := root (⟨star b / b, h⟩ : Domain K)
    r * star r = 1 ∧ r * b = star r * star b := by
  dsimp
  let d : Domain K := ⟨star b / b, h⟩
  change root d * star (root d) = 1 ∧ root d * b = star (root d) * star b
  have hb' : star b ≠ 0 := by simpa using hb
  have hd : (d : K) * star (d : K) = 1 := by
    change (star b / b) * star (star b / b) = 1
    rw [star_div₀, star_star]
    field_simp
  have hn := root_mul_star hstar d hd
  have hsq := root_sq d
  change root d ^ 2 = star b / b at hsq
  rw [eq_div_iff hb] at hsq
  refine ⟨hn, ?_⟩
  calc
    root d * b = (root d * star (root d)) * (root d * b) := by rw [hn, one_mul]
    _ = star (root d) * (root d ^ 2 * b) := by ring
    _ = star (root d) * star b := by rw [hsq]

end Liu.NearOneRoot
