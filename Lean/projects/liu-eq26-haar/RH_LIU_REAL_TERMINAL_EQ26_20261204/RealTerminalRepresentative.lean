import RankOneUnitary
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! The real terminal representative in Liu §11.3, acting on the original Hermitian space. -/

namespace LiuRealTerminal

open LiuOrbitalSection

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {h : HermitianForm ℂ V}

/-- The ordered positive and negative unit directions in the terminal block. -/
structure TerminalFrame (h : HermitianForm ℂ V) where
  u : V
  z : V
  positive : h u u = 1
  negative : h z z = -1
  orthogonal : h z u = 0

/-- The linear automorphisms preserving the original Hermitian pairing. -/
def unitaryGroup (h : HermitianForm ℂ V) : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | ∀ x y : V, h (g x) (g y) = h x y}
  one_mem' := fun _ _ => rfl
  mul_mem' {a b} ha hb x y := by
    change h (a (b x)) (a (b y)) = h x y
    rw [ha, hb]
  inv_mem' {g} hg x y := by
    change h (g.symm x) (g.symm y) = h x y
    simpa only [LinearEquiv.apply_symm_apply] using (hg (g.symm x) (g.symm y)).symm

namespace TerminalFrame

variable (f : TerminalFrame h)

private theorem orthogonal' (hs : h.IsSymm) : h f.u f.z = 0 := by
  rw [← hs.eq f.z f.u, f.orthogonal, map_zero]

private def p : V →ₗ[ℂ] ℂ := h f.u
private def n : V →ₗ[ℂ] ℂ := -(h f.z)

private def plane (p n : ℂ) : V := p • f.u + n • f.z

private def away : V →ₗ[ℂ] V :=
  LinearMap.id - f.p.smulRight f.u - f.n.smulRight f.z

private theorem away_apply (v : V) : f.away v = v - f.p v • f.u - f.n v • f.z := rfl

private theorem p_plane (hs : h.IsSymm) (p n : ℂ) : f.p (f.plane p n) = p := by
  simp [TerminalFrame.p, plane, f.positive, f.orthogonal' hs, smul_eq_mul]

private theorem n_plane (p n : ℂ) : f.n (f.plane p n) = n := by
  simp [TerminalFrame.n, plane, f.negative, f.orthogonal, smul_eq_mul]

private theorem p_away (hs : h.IsSymm) (x : V) : f.p (f.away x) = 0 := by
  simp [away_apply, TerminalFrame.p, f.positive, f.orthogonal' hs, smul_eq_mul]

private theorem n_away (x : V) : f.n (f.away x) = 0 := by
  simp [away_apply, TerminalFrame.n, f.negative, f.orthogonal, smul_eq_mul]

private theorem away_plane (hs : h.IsSymm) (p n : ℂ) : f.away (f.plane p n) = 0 := by
  rw [away_apply, p_plane _ hs, n_plane]
  unfold plane
  abel

private theorem away_away (hs : h.IsSymm) (x : V) : f.away (f.away x) = f.away x := by
  rw [away_apply f (f.away x), p_away _ hs, n_away]
  simp

private theorem split (x : V) : f.away x + f.plane (f.p x) (f.n x) = x := by
  unfold plane
  rw [away_apply]
  abel

private noncomputable def block (c b : ℂ) : V →ₗ[ℂ] V :=
  f.away +
    (star c • f.p + b • f.n).smulRight f.u +
    ((-b) • f.p - c • f.n).smulRight f.z

private theorem block_apply (c b : ℂ) (x : V) :
    f.block c b x =
      f.away x + f.plane (star c * f.p x + b * f.n x) (-b * f.p x - c * f.n x) := by
  simp only [block, plane, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, smul_eq_mul, add_assoc]

private theorem block_cancel (hs : h.IsSymm) (c b : ℂ)
    (hb : c * star c - b ^ 2 = 1) (x : V) : f.block (star c) b (f.block c b x) = x := by
  rw [block_apply, block_apply]
  simp only [map_add, away_away _ hs, away_plane _ hs, add_zero, p_away _ hs, p_plane _ hs,
    n_away, n_plane, zero_add, star_star]
  calc
    _ = f.away x + f.plane (f.p x) (f.n x) := by
      congr 2
      · linear_combination (f.p x) * hb
      · linear_combination (f.n x) * hb
    _ = x := f.split x

/-- The real off-diagonal coefficient in Liu's displayed block. -/
noncomputable def radius (c : ℂ) : ℝ := Real.sqrt (‖c‖ ^ 2 - 1)

theorem radius_sq (c : ℂ) (hc : 1 ≤ ‖c‖) : radius c ^ 2 = ‖c‖ ^ 2 - 1 := by
  rw [radius, Real.sq_sqrt]
  nlinarith [norm_nonneg c]

private theorem norm_sq_sub_radius_sq (c : ℂ) (hc : 1 ≤ ‖c‖) :
    c * star c - (radius c : ℂ) ^ 2 = 1 := by
  change c * (starRingEnd ℂ) c - (radius c : ℂ) ^ 2 = 1
  rw [Complex.mul_conj, ← Complex.sq_norm]
  exact_mod_cast (show ‖c‖ ^ 2 - radius c ^ 2 = 1 by rw [radius_sq c hc]; ring)

/-- Liu's displayed block on the ordered pair (u,z), fixing their joint orthogonal complement. -/
noncomputable def representative (hs : h.IsSymm) (c : ℂ) (hc : 1 ≤ ‖c‖) : V ≃ₗ[ℂ] V := by
  let b : ℂ := radius c
  have he : c * star c - b ^ 2 = 1 := norm_sq_sub_radius_sq c hc
  have he' : star c * star (star c) - b ^ 2 = 1 := by simpa [mul_comm] using he
  exact LinearEquiv.ofLinearMap (f.block c b) (f.block (star c) b)
    (LinearMap.ext (fun x => by
      change f.block c b (f.block (star c) b x) = x
      simpa only [star_star] using f.block_cancel hs (star c) b he' x))
    (LinearMap.ext (f.block_cancel hs c b he))

private theorem representative_apply (hs : h.IsSymm) (c : ℂ) (hc : 1 ≤ ‖c‖) (x : V) :
    f.representative hs c hc x = f.block c (radius c) x := rfl

private theorem h_plane_right (w : V) (p n : ℂ) :
    h w (f.plane p n) = p * h w f.u + n * h w f.z := by
  simp [plane, smul_eq_mul]

private theorem h_plane_left (w : V) (p n : ℂ) :
    h (f.plane p n) w = star p * h f.u w + star n * h f.z w := by
  simp only [plane, map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, starRingEnd_apply,
    LinearMap.smul_apply, smul_eq_mul]

private theorem pairing_coordinates (hs : h.IsSymm) (x y : V) (p₁ n₁ p₂ n₂ : ℂ) :
    h (f.away x + f.plane p₁ n₁) (f.away y + f.plane p₂ n₂) =
      h (f.away x) (f.away y) + star p₁ * p₂ - star n₁ * n₂ := by
  have hpu (v : V) : h f.u (f.away v) = 0 := f.p_away hs v
  have hnz (v : V) : h f.z (f.away v) = 0 := neg_eq_zero.mp (f.n_away v)
  have hup (v : V) : h (f.away v) f.u = 0 := by rw [← hs.eq f.u, hpu, map_zero]
  have hzn (v : V) : h (f.away v) f.z = 0 := by rw [← hs.eq f.z, hnz, map_zero]
  simp only [map_add, LinearMap.add_apply, h_plane_right, h_plane_left, hpu, hnz, hup, hzn,
    f.positive, f.negative, f.orthogonal, f.orthogonal' hs]
  ring

theorem representative_preserves (hs : h.IsSymm) (c : ℂ) (hc : 1 ≤ ‖c‖) (x y : V) :
    h (f.representative hs c hc x) (f.representative hs c hc y) = h x y := by
  let b : ℂ := radius c
  have hbstar : star b = b := Complex.conj_ofReal _
  have he : c * star c - b ^ 2 = 1 := norm_sq_sub_radius_sq c hc
  simp only [representative_apply, block_apply, pairing_coordinates _ hs]
  conv_rhs =>
    rw [← f.split x, ← f.split y, f.pairing_coordinates hs]
  change h (f.away x) (f.away y) +
    star (star c * f.p x + b * f.n x) * (star c * f.p y + b * f.n y) -
    star (-b * f.p x - c * f.n x) * (-b * f.p y - c * f.n y) = _
  simp only [star_add, star_sub, star_mul, star_neg, star_star, hbstar]
  linear_combination (star (f.p x) * f.p y - star (f.n x) * f.n y) * he

theorem representative_u (hs : h.IsSymm) (c : ℂ) (hc : 1 ≤ ‖c‖) :
    f.representative hs c hc f.u = star c • f.u - (radius c : ℂ) • f.z := by
  have hu : f.u = f.plane 1 0 := by simp [plane]
  rw [representative_apply, block_apply]
  have hp : f.p f.u = 1 := f.positive
  have hn : f.n f.u = 0 := by simp [n, f.orthogonal]
  have ha : f.away f.u = 0 := by rw [hu, away_plane _ hs]
  simp [hp, hn, ha, plane, sub_eq_add_neg, neg_smul]

theorem representative_z (hs : h.IsSymm) (c : ℂ) (hc : 1 ≤ ‖c‖) :
    f.representative hs c hc f.z = (radius c : ℂ) • f.u - c • f.z := by
  have hz : f.z = f.plane 0 1 := by simp [plane]
  rw [representative_apply, block_apply]
  have hp : f.p f.z = 0 := f.orthogonal' hs
  have hn : f.n f.z = 1 := by simp [n, f.negative]
  have ha : f.away f.z = 0 := by rw [hz, away_plane _ hs]
  simp [hp, hn, ha, plane, sub_eq_add_neg, neg_smul]

theorem representative_fixes_complement (hs : h.IsSymm) (c : ℂ) (hc : 1 ≤ ‖c‖)
    (x : V) (hu : h f.u x = 0) (hz : h f.z x = 0) :
    f.representative hs c hc x = x := by
  simp [representative_apply, block_apply, away_apply, p, n, plane, hu, hz]

theorem representative_terminal_entry (hs : h.IsSymm) (c : ℂ) (hc : 1 ≤ ‖c‖) :
    h f.z (f.representative hs c hc f.z) = c := by
  simp [representative_z, f.negative, f.orthogonal, smul_eq_mul]

/-- The positive-definiteness hypothesis on the orthogonal complement of the negative line. -/
def PositiveComplement : Prop :=
  ∀ x : V, h f.z x = 0 → x ≠ 0 → 0 < (h x x).re

/-- Membership in the unitary stabilizer of the marked negative vector. -/
def InStabilizer (g : V ≃ₗ[ℂ] V) : Prop :=
  g f.z = f.z ∧ ∀ x y : V, h (g x) (g y) = h x y

theorem inverse_inStabilizer {g : V ≃ₗ[ℂ] V} (hg : f.InStabilizer g) :
    f.InStabilizer g.symm := by
  refine ⟨g.injective (by rw [LinearEquiv.apply_symm_apply, hg.1]), ?_⟩
  intro x y
  simpa only [LinearEquiv.apply_symm_apply] using (hg.2 (g.symm x) (g.symm y)).symm

/-- Equal-length vectors in the positive complement are carried to each other by a unitary
which fixes the negative vector. The nontrivial move uses their difference. -/
theorem exists_stabilizer_align (hs : h.IsSymm) (hp : f.PositiveComplement)
    (x y : V) (hx : h f.z x = 0) (hy : h f.z y = 0) (hn : h x x = h y y) :
    ∃ g : V ≃ₗ[ℂ] V, f.InStabilizer g ∧ g x = y := by
  by_cases he : x = y
  · exact ⟨LinearEquiv.refl ℂ V, ⟨rfl, fun _ _ => rfl⟩, he⟩
  have hv : x - y ≠ 0 := sub_ne_zero.mpr he
  have hzv : h f.z (x - y) = 0 := by rw [map_sub, hx, hy, sub_zero]
  have hvz : h (x - y) f.z = 0 := by rw [← hs.eq f.z, hzv, map_zero]
  have hcoef : h (x - y) (x - y) = h (x - y) x + star (h (x - y) x) := by
    rw [show star (h (x - y) x) = h x (x - y) from hs.eq _ _]
    simp only [map_sub, LinearMap.sub_apply, hn]
    ring
  have hnonzero : h (x - y) x ≠ 0 := by
    intro hzero
    have hself : h (x - y) (x - y) = 0 := by simp only [hcoef, hzero, star_zero, add_zero]
    have hpos := hp (x - y) hzv hv
    rw [hself, Complex.zero_re] at hpos
    exact (lt_irrefl 0) hpos
  let q : ℂˣ := Units.mk0 (h (x - y) x) hnonzero
  have hq : h (x - y) (x - y) = (q : ℂ) + star (q : ℂ) := hcoef
  let g := rankOneUnitary h (x - y) q hq
  refine ⟨g, ⟨?_, rankOneUnitary_preserves h hs (x - y) q hq⟩, ?_⟩
  · change rankOneUnitary h (x - y) q hq f.z = f.z
    rw [rankOneUnitary_apply, hvz, mul_zero, zero_smul, sub_zero]
  · change rankOneUnitary h (x - y) q hq x = y
    have hcoeff : (↑q⁻¹ : ℂ) * h (x - y) x = 1 := q.inv_mul
    rw [rankOneUnitary_apply, hcoeff, one_smul]
    abel

private theorem positive_part_orthogonal (w : V) (c : ℂ) (hc : h f.z w = c) :
    h f.z (w + c • f.z) = 0 := by
  simp [map_add, map_smul, smul_eq_mul, hc, f.negative]

private theorem positive_part_norm (hs : h.IsSymm) (w : V) (c : ℂ) (hc : h f.z w = c)
    (hw : h w w = -1) : h (w + c • f.z) (w + c • f.z) = c * star c - 1 := by
  have hz : h w f.z = star c := by rw [← hs.eq f.z w, hc]; rfl
  simp only [map_add, map_smul, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
    starRingEnd_apply, smul_eq_mul, hc, hw, hz, f.negative]
  ring

/-- Every terminal entry for a unitary orbit of the negative unit vector lies in the closed
region on which Liu's exact block has terminal entry c. -/
theorem terminal_entry_norm_ge_one (hs : h.IsSymm) (hp : f.PositiveComplement)
    (w : V) (hw : h w w = -1) : 1 ≤ ‖h f.z w‖ := by
  let c := h f.z w
  let x := w + c • f.z
  have hn : h x x = c * star c - 1 := f.positive_part_norm hs w c rfl hw
  have hx : 0 ≤ (h x x).re := by
    by_cases he : x = 0
    · simp [he]
    · exact (hp x (f.positive_part_orthogonal w c rfl) he).le
  rw [hn] at hx
  change 0 ≤ (c * (starRingEnd ℂ) c - 1).re at hx
  rw [Complex.mul_conj, ← Complex.sq_norm, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at hx
  change 1 ≤ ‖c‖
  nlinarith [norm_nonneg c]

/-- Liu's stabilizer factorization on the real terminal orbit, including the boundary
where the positive component vanishes. The order of composition is g₁ ∘ a(c) ∘ g₂. -/
theorem double_coset (hs : h.IsSymm) (hp : f.PositiveComplement)
    (σ : V ≃ₗ[ℂ] V) (hσ : ∀ x y : V, h (σ x) (σ y) = h x y)
    (c : ℂ) (hentry : h f.z (σ f.z) = c) (hc : 1 ≤ ‖c‖) :
    ∃ g₁ g₂ : V ≃ₗ[ℂ] V, f.InStabilizer g₁ ∧ f.InStabilizer g₂ ∧
      σ = (g₂.trans (f.representative hs c hc)).trans g₁ := by
  let a := f.representative hs c hc
  let x := σ f.z + c • f.z
  let y := a f.z + c • f.z
  have has : ∀ x y : V, h (a x) (a y) = h x y := f.representative_preserves hs c hc
  have hentrya : h f.z (a f.z) = c := f.representative_terminal_entry hs c hc
  have hn : h x x = h y y := by
    trans c * star c - 1
    · apply f.positive_part_norm hs _ _ hentry
      rw [hσ, f.negative]
    · symm
      apply f.positive_part_norm hs _ _ hentrya
      rw [has, f.negative]
  obtain ⟨g, hg, hxy⟩ := f.exists_stabilizer_align hs hp x y
    (f.positive_part_orthogonal _ _ hentry) (f.positive_part_orthogonal _ _ hentrya) hn
  have hmove : g (σ f.z) = a f.z := by
    change g (σ f.z + c • f.z) = a f.z + c • f.z at hxy
    rw [map_add, map_smul, hg.1] at hxy
    exact add_right_cancel hxy
  let g₂ := (σ.trans g).trans a.symm
  have hg₂ : f.InStabilizer g₂ := by
    refine ⟨?_, ?_⟩
    · change a.symm (g (σ f.z)) = f.z
      rw [hmove, LinearEquiv.symm_apply_apply]
    · intro s t
      change h (a.symm (g (σ s))) (a.symm (g (σ t))) = h s t
      calc
        _ = h (g (σ s)) (g (σ t)) := by
          simpa only [LinearEquiv.apply_symm_apply] using
            (has (a.symm (g (σ s))) (a.symm (g (σ t)))).symm
        _ = h (σ s) (σ t) := hg.2 _ _
        _ = h s t := hσ _ _
  refine ⟨g.symm, g₂, f.inverse_inStabilizer hg, hg₂, ?_⟩
  ext w
  change σ w = g.symm (a (a.symm (g (σ w))))
  simp

/-- The compact-factor algebraic subgroup, realized as the stabilizer of z in the
form-preserving group. -/
def stabilizer : Subgroup (unitaryGroup h) where
  carrier := {g | (g : V ≃ₗ[ℂ] V) f.z = f.z}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change (a : V ≃ₗ[ℂ] V) ((b : V ≃ₗ[ℂ] V) f.z) = f.z
    rw [show (b : V ≃ₗ[ℂ] V) f.z = f.z from hb]
    exact ha
  inv_mem' {g} hg := by
    change (g : V ≃ₗ[ℂ] V).symm f.z = f.z
    exact (f.inverse_inStabilizer ⟨hg, g.property⟩).1

/-- The representative as an element of the form-preserving group. -/
noncomputable def representativeUnitary (hs : h.IsSymm) (c : ℂ) (hc : 1 ≤ ‖c‖) :
    unitaryGroup h :=
  ⟨f.representative hs c hc, f.representative_preserves hs c hc⟩

/-- The last entry of a form-preserving element. -/
def terminalEntry (σ : unitaryGroup h) : ℂ := h f.z ((σ : V ≃ₗ[ℂ] V) f.z)

theorem terminalEntry_admissible (hs : h.IsSymm) (hp : f.PositiveComplement) (σ : unitaryGroup h) :
    1 ≤ ‖f.terminalEntry σ‖ := by
  apply f.terminal_entry_norm_ge_one hs hp
  exact (σ.property f.z f.z).trans f.negative

theorem terminalEntry_representative (hs : h.IsSymm) (c : ℂ) (hc : 1 ≤ ‖c‖) :
    f.terminalEntry (f.representativeUnitary hs c hc) = c :=
  f.representative_terminal_entry hs c hc

/-- Bundled stabilizer factorization in the original form-preserving group. -/
theorem unitary_double_coset (hs : h.IsSymm) (hp : f.PositiveComplement) (σ : unitaryGroup h) :
    ∃ g₁ g₂ : f.stabilizer,
      σ = f.stabilizer.subtype g₁ *
        f.representativeUnitary hs (f.terminalEntry σ) (f.terminalEntry_admissible hs hp σ) *
        f.stabilizer.subtype g₂ := by
  obtain ⟨g₁, g₂, hg₁, hg₂, he⟩ := f.double_coset hs hp σ.val σ.property
    (f.terminalEntry σ) rfl (f.terminalEntry_admissible hs hp σ)
  refine ⟨⟨⟨g₁, hg₁.2⟩, hg₁.1⟩, ⟨⟨g₂, hg₂.2⟩, hg₂.1⟩, ?_⟩
  exact Subtype.ext he

end TerminalFrame
end LiuRealTerminal
