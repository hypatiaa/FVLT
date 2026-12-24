import GearboxChord
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle
noncomputable section
namespace Ratioque.GearboxGauss.ShiftAverage.WordGates
open Coherent Words Finset Matrix InnerProductGeometry
open scoped Classical
variable {M L r : ℕ}

lemma small (hl : 2 ≤ L) (hs : M = L^2) (k : ℕ) : rowMax M L k ≤ 1/2 := by
  unfold rowMax
  split
  · norm_num
  have h : ((M:ℝ)-1)*L/(M:ℝ)^2 ≤ 1/L := by
    rw [hs];push_cast;field_simp; nlinarith
  have b : (1:ℝ)/L ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hl)
  have a : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by rw [hs]; nlinarith)
  exact le_trans (sub_le_self _ (div_nonneg (sub_nonneg.mpr a) (by positivity))) (h.trans b)

lemma rowPositive (hm : 0 < M) (hl : 0 < L) (i : ℕ) (hi : i < r) :
    0 ≤ rowMax M L (r-1-i) := by
  rw [← rowCount hm L i hi]
  exact sum_nonneg fun j _ => (term_bounds hl hm hm i j).1.trans (term_bounds hl hm hm i j).2

lemma phaseChord (hm : 0 < M) (hl : 2 ≤ L) (hs : M = L^2) (i : Fin r) (z : Wire M r) :
    ‖phaseAt L true i z - phaseAt L false i z‖ ≤
      chord (rowMax M L (r-1-i.val)) := by
  have a : 0 ≤ diagTurns L true i z - diagTurns L false i z ∧
      diagTurns L true i z - diagTurns L false i z ≤ rowMax M L (r-1-i.val) := by
    unfold diagTurns
    rw [← sum_sub_distrib,← rowCount hm L i.val i.isLt]
    have term (j : ℕ) (hj : j ∈ range r) :=
      term_bounds (by omega : 0 < L) (z i).isLt (show readWord z j < M by
        simp only [readWord,dite_eq_left (mem_range.mp hj)];exact Fin.isLt _) i.val j
    constructor
    · apply sum_nonneg
      intro j hj
      split
      · simpa using (term j hj).1
      · simp
    · apply sum_le_sum
      intro j hj
      split
      · simpa using (term j hj).2
      · simpa using le_trans (term j hj).1 (term j hj).2
  let t := 2 * Real.pi * (diagTurns L true i z - diagTurns L false i z)
  have e : phaseAt L true i z - phaseAt L false i z =
      (cis t - 1) * phaseAt L false i z := by
    unfold phaseAt
    rw [sub_mul,one_mul,← cis_add]
    unfold t
    ring_nf
  have p : ‖phaseAt L false i z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [e,norm_mul,p,mul_one]
  have q : 0 ≤ t := mul_nonneg (by positivity) a.1
  unfold cis
  rw [mul_comm]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  have k : t/2 ≤ Real.pi*rowMax M L (r-1-i.val) := by
    unfold t;linarith [mul_le_mul_of_nonneg_left a.2 Real.pi_pos.le]
  have u : Real.pi*rowMax M L (r-1-i.val) ≤ Real.pi/2 := by
    linarith [mul_le_mul_of_nonneg_left (small hl hs (r-1-i.val)) Real.pi_pos.le]
  rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t/2) (by linarith [Real.pi_pos])))]
  exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) u k) (by norm_num)

lemma stepChord (hm : 2 ≤ M) (hl : 2 ≤ L) (hs : M = L^2) (i : Fin r) (v : Wire M r → ℂ) :
    size ((layer L true i *ᵥ v) - (layer L false i *ᵥ v)) ≤
      chord (rowMax M L (r-1-i.val)) * size v := by
  let c := chord (rowMax M L (r-1-i.val))
  let w := layer L false i *ᵥ v
  have h (z : Wire M r) : ‖(layer L true i *ᵥ v - layer L false i *ᵥ v) z‖ ≤ c * ‖w z‖ := by
    let u := ∑ t, (if Off i z t then S M (z i) (t i) else 0) * v t
    have e (b : Bool) : (layer L b i *ᵥ v) z = phaseAt L b i z * u := by
      unfold u
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      by_cases g : Off i z t <;> simp [layer,g,mul_assoc]
    unfold w
    rw [Pi.sub_apply,e,e,← sub_mul,norm_mul,norm_mul,
      show ‖phaseAt L false i z‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
    exact mul_le_mul_of_nonneg_right (phaseChord (by omega) hl hs i z) (norm_nonneg _)
  have cp : 0 ≤ c := (norm_nonneg _).trans (phaseChord (by omega) hl hs i (fun _ => ⟨0,by omega⟩))
  have le := sum_le_sum (s:=univ) (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (h z) 2)
  simp only [mul_pow,← Finset.mul_sum] at le
  have e := Real.sqrt_le_sqrt le
  rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq cp] at e
  exact e.trans_eq (congrArg (c * ·) (preserve (local_proof hm L r i false) v))

lemma runChord (hm : 2 ≤ M) (hl : 2 ≤ L) (hs : M = L^2) (i k : ℕ) (hi : i < k) (hr : k ≤ r)
    (v : Wire M r → ℂ) :
    size (run M L r (i+1) k *ᵥ v - run M L r i k *ᵥ v) ≤
      chord (rowMax M L (r-1-i)) * size v := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [run,run,dite_eq_left (by omega : k < r),dite_eq_left (by omega : k < r),
      ← mulVec_mulVec,← mulVec_mulVec]
    by_cases e : k = i
    · subst k
      simp only [decide_eq_true (show i < i+1 by omega),lt_self_iff_false,decide_false,
        beforeStep M L r i i le_rfl]
      have b := stepChord hm hl hs (⟨i,by omega⟩ : Fin r) (run M L r i i *ᵥ v)
      rw [preserve (run_ok i i (local_proof hm L r))] at b
      exact b
    · simp only [decide_eq_false (by omega : ¬k < i+1),decide_eq_false (by omega : ¬k < i),
        ← mulVec_sub,preserve (local_proof hm L r ⟨k,by omega⟩ false)]
      exact ih (by omega) (by omega)

theorem layerChord (hm : 0 < M) (hm2 : 2 ≤ M) (hl : 2 ≤ L) (hs : M = L^2) : ∀ i < r, OpBound (circuit (r := r) L (i+1) hm - circuit L i hm)
    (chord (rowMax M L (r-1-i))) := by
  intro i hi v
  obtain ⟨ho,hx⟩ := label_proof hm r
  let a := Equiv.ofBijective _ ho
  let b := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hx,by simp [Wire]⟩)
  let u := fun j => v (b.symm j)
  have e (h : ℕ) (y : Fin (M^r)) :
      (circuit L h hm *ᵥ v) y = (run M L r h r *ᵥ u) (a y) := by
    rw [mulVec,dotProduct,mulVec,dotProduct,← Equiv.sum_comp b]
    apply sum_congr rfl
    intro j _
    unfold u
    rw [b.symm_apply_apply]
    rfl
  have t := runChord hm2 hl hs i r hi le_rfl u
  have ev : size u = len v := congrArg Real.sqrt (Equiv.sum_comp b.symm (fun j => ‖v j‖^2))
  rw [ev] at t
  rw [sub_mulVec]
  apply le_trans (le_of_eq _) t
  unfold len size
  apply congrArg Real.sqrt
  rw [← Equiv.sum_comp a]
  simp only [Pi.sub_apply,e]


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma sphereDistance (x y : E) (n : ℝ) (hx : ‖x‖ = n) (hy : ‖y‖ = n) :
    ‖x-y‖ = 2*Real.sin (InnerProductGeometry.angle x y / 2)*n := by
  have a := norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x y
  rw [hx,hy] at a
  have b := Real.cos_two_mul' (InnerProductGeometry.angle x y / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at b
  have p := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ InnerProductGeometry.angle x y/2 by linarith [angle_nonneg x y]) (by linarith [angle_le_pi x y,Real.pi_pos])
  have np : 0 ≤ n := hx ▸ norm_nonneg x
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have h : Real.cos (InnerProductGeometry.angle x y) = 1-2*Real.sin (InnerProductGeometry.angle x y/2)^2 := by
    linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle x y/2)]
  rw [h] at a
  rw [sq,a];ring

lemma arcStep (x y : E) {n t : ℝ} (hn : 0 < n) (hx : ‖x‖ = n) (hy : ‖y‖ = n)
    (ht : 0 ≤ t) (hs : t ≤ 1/2) (h : ‖x-y‖ ≤ chord t*n) :
    InnerProductGeometry.angle x y ≤ 2*Real.pi*t := by
  rw [sphereDistance x y n hx hy] at h
  have a := le_of_mul_le_mul_right h hn
  unfold chord at a
  by_contra! e
  have p : 0 ≤ Real.pi*t := mul_nonneg Real.pi_pos.le ht
  have b := Real.strictMonoOn_sin
    (show Real.pi*t ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
       ⟨by linarith [Real.pi_pos],by linarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]⟩)
    (show InnerProductGeometry.angle x y/2 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
       ⟨by linarith [Real.pi_pos,angle_nonneg x y],by linarith [angle_le_pi x y]⟩)
    (by linarith)
  linarith

lemma arcSum (w : ℕ → E) (r : ℕ) :
    InnerProductGeometry.angle (w r) (w 0) ≤ ∑ i ∈ range r, InnerProductGeometry.angle (w (i+1)) (w i) + InnerProductGeometry.angle (w 0) (w 0) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ]
    linarith [angle_le_angle_add_angle (w (r+1)) (w r) (w 0)]

theorem spherical (hl : 2 ≤ L) (hs : M = L^2) (hr : 1 ≤ r) :
    OpBound (S (M^r) - V (Φ M L r)) (chord (min (B M L r) (1/2))) := by
  have hm2 : 2 ≤ M := by rw [hs];exact Nat.one_lt_pow (by decide) hl
  have hm : 0 < M := by omega
  letI : NeZero (M^r) := ⟨by positivity⟩
  obtain ⟨h0,h1,_⟩ := square_word_gates hl hs hr hm
  intro v
  let w := fun k => WithLp.toLp 2 (circuit (r:=r) L k hm *ᵥ v)
  have n (k : ℕ) : ‖w k‖ = len v := by
    have lab := label_proof hm r
    have a : OK (circuit (r:=r) L k hm) :=
      relabel_ok (run_ok k r (local_proof hm2 L r)) _ _ lab.1 lab.2
    exact (EuclideanSpace.norm_eq (w k)).trans (preserve a v)
  have d (j k : ℕ) : ‖w j-w k‖ = len ((circuit L j hm-circuit L k hm) *ᵥ v) := by
    rw [sub_mulVec];exact EuclideanSpace.norm_eq (w j-w k)
  rw [← h1,← h0,← d]
  have np : 0 ≤ len v := Real.sqrt_nonneg _
  by_cases h : len v = 0
  · rw [norm_eq_zero.mp ((n r).trans h),norm_eq_zero.mp ((n 0).trans h),h];simp
  have step (i : ℕ) (hi : i ∈ range r) :
      InnerProductGeometry.angle (w (i+1)) (w i) ≤ 2*Real.pi*rowMax M L (r-1-i) := by
    apply arcStep _ _ (lt_of_le_of_ne np (Ne.symm h)) (n _) (n _)
      (rowPositive hm (by omega) i (mem_range.mp hi)) (small hl hs _)
    rw [d];exact layerChord hm hm2 hl hs i (mem_range.mp hi) v
  have ec : (∑ i ∈ range r, rowMax M L (r-1-i)) = B M L r := by
    exact (sum_congr rfl (fun i h => (rowCount hm L i (mem_range.mp h)).symm)).trans
      (countCaps M L r hr)
  have b := sum_le_sum step
  rw [← Finset.mul_sum,ec] at b
  have hn : w 0 ≠ 0 := norm_ne_zero_iff.mp ((n 0).trans_ne h)
  have t := arcSum w r
  rw [angle_self hn,add_zero] at t
  have z : InnerProductGeometry.angle (w r) (w 0)/2 ≤ Real.pi*min (B M L r) (1/2) := by
    rcases le_total (B M L r) (1/2) with l|l
    · rw [min_eq_left l];linarith
    · rw [min_eq_right l];linarith [angle_le_pi (w r) (w 0)]
  rw [sphereDistance _ _ _ (n _) (n _)]
  apply mul_le_mul_of_nonneg_right _ np
  exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [angle_nonneg (w r) (w 0),Real.pi_pos])
    (by linarith [mul_le_mul_of_nonneg_left (min_le_right (B M L r) (1/2)) Real.pi_pos.le]) z)
    (by norm_num)
#print axioms layerChord
#print axioms spherical
end Ratioque.GearboxGauss.ShiftAverage.WordGates
