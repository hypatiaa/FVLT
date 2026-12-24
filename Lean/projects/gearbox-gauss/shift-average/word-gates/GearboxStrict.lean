import GearboxSphere
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle
noncomputable section
namespace Ratioque.GearboxGauss.ShiftAverage.WordGates
open Coherent Words Finset Matrix InnerProductGeometry
open scoped Classical
variable {M L r : ℕ}
lemma strictPhase (hm : 0 < M) (hl : 2 ≤ L) (hs : M = L^2) (i : Fin r) (z : Wire M r)
    (hi : i.val+1 < r)
    (loss : (z i).val < M-1 ∨ (z ⟨i.val+1,hi⟩).val = 0) :
    ‖phaseAt L true i z - phaseAt L false i z‖ <
      chord (rowMax M L (r-1-i.val)) := by
  have a : 0 ≤ diagTurns L true i z - diagTurns L false i z ∧
      diagTurns L true i z - diagTurns L false i z < rowMax M L (r-1-i.val) := by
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
    · apply sum_lt_sum
      · intro j hj
        split
        · simpa using (term j hj).2
        · simpa using le_trans (term j hj).1 (term j hj).2
      refine ⟨i.val+1,mem_range.mpr hi,?_⟩
      simp [cap,restored,readWord,hi]
      have hL : 1 < (L:ℝ) := by exact_mod_cast hl
      have hM : 1 < (M:ℝ) := by rw [hs];push_cast;nlinarith
      rcases loss with l|l
      · have e : ((z i).val:ℝ) < (M:ℝ)-1 := by
          rw [lt_sub_iff_add_lt];exact_mod_cast (by omega : (z i).val+1 < M)
        have m : (↑((z ⟨i.val+1,hi⟩).val % L):ℝ) ≤ (L:ℝ)-1 := by
          rw [le_sub_iff_add_le]; exact_mod_cast Nat.mod_lt (z ⟨i.val+1,hi⟩).val (by omega : 0<L)
        exact div_lt_div_of_pos_right ((mul_le_mul_of_nonneg_left m (by positivity)).trans_lt
          (mul_lt_mul_of_pos_right e (by linarith))) (by positivity)
      · rw [l];simp; positivity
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
  have k : t/2 < Real.pi*rowMax M L (r-1-i.val) := by
    unfold t;linarith [mul_lt_mul_of_pos_left a.2 Real.pi_pos]
  have u : Real.pi*rowMax M L (r-1-i.val) ≤ Real.pi/2 := by
    linarith [mul_le_mul_of_nonneg_left (small hl hs (r-1-i.val)) Real.pi_pos.le]
  rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ t/2) (by linarith [Real.pi_pos])))]
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin
    ⟨by linarith [Real.pi_pos],by linarith⟩
    ⟨by linarith [Real.pi_pos],u⟩ k) (by norm_num)

lemma strictStep (hm : 2 ≤ M) (hl : 2 ≤ L) (hs : M = L^2) (i : Fin r) (v : Wire M r → ℂ)
    (hi : i.val+1 < r) (z₀ : Wire M r)
    (loss : (z₀ i).val < M-1 ∨ (z₀ ⟨i.val+1,hi⟩).val = 0)
    (live : (layer L false i *ᵥ v) z₀ ≠ 0) :
    size ((layer L true i *ᵥ v) - (layer L false i *ᵥ v)) <
      chord (rowMax M L (r-1-i.val)) * size v := by
  let c := chord (rowMax M L (r-1-i.val))
  let w := layer L false i *ᵥ v
  have he (z : Wire M r) : ‖(layer L true i *ᵥ v - layer L false i *ᵥ v) z‖ = ‖phaseAt L true i z - phaseAt L false i z‖ * ‖w z‖ := by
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
  have cp : 0 ≤ c := (norm_nonneg _).trans (phaseChord (by omega) hl hs i (fun _ => ⟨0,by omega⟩))
  have h (z : Wire M r) := (he z).le.trans (mul_le_mul_of_nonneg_right
    (phaseChord (by omega) hl hs i z) (norm_nonneg _))
  have lt := (he z₀).trans_lt (mul_lt_mul_of_pos_right
    (strictPhase (by omega) hl hs i z₀ hi loss) (norm_pos_iff.mpr live))
  have le := sum_lt_sum (s:=univ) (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (h z) 2)
    ⟨z₀,mem_univ _,pow_lt_pow_left₀ lt (norm_nonneg _) (by decide : 2 ≠ 0)⟩
  simp only [mul_pow,← Finset.mul_sum] at le
  have e := Real.sqrt_lt_sqrt (by positivity) le
  rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq cp] at e
  exact e.trans_eq (congrArg (c * ·) (preserve (local_proof hm L r i false) v))


lemma inverseSupport (hm : 2 ≤ M) (i : Fin r) (v : Wire M r → ℂ) (hn : 0 < size v)
    (p : Fin M) (empty : ∀ z : Wire M r, z i = p → v z = 0)
    (single : ∀ z : Wire M r, (z i).val < M-1 → (layer L false i *ᵥ v) z = 0) : False := by
  let A : Gate (Wire M r) := layer L false i
  let w := A *ᵥ v
  have h : ∃ z, w z ≠ 0 := by
    by_contra! h
    have a : size w = 0 := by simp [size,h]
    rw [show size w = size v from preserve (local_proof hm L r i false) v] at a
    linarith
  obtain ⟨z,hz⟩ := h
  let t := Function.update z i p
  have off : Off i z t := fun j hj => by simp [t,hj]
  have inv : Aᴴ *ᵥ w = v := by
    unfold w
    rw [mulVec_mulVec,show Aᴴ*A = 1 from local_proof hm L r i false,one_mulVec]
  have a : (Aᴴ *ᵥ w) t = 0 := by rw [inv];exact empty t (by simp [t])
  rw [mulVec,dotProduct,sum_eq_single z] at a
  · rw [conjTranspose_apply] at a
    have nz : A z t ≠ 0 := by
      unfold A layer
      rw [ite_eq_left off,letter hm]
      have pos : 0 < M := by omega
      simp [phaseAt,cis,scale,Nat.ne_of_gt pos,Complex.exp_ne_zero]
    exact mul_ne_zero (star_ne_zero.mpr nz) hz a
  · intro j _ hj
    by_cases g : Off i j t
    · have ne : j i ≠ z i := fun he => hj (by
        funext k;by_cases b : k=i
        · subst k;exact he
        · exact (g k b).trans (off k b).symm)
      have b : ¬ (z i).val < M-1 := fun b => hz (single z b)
      have c : (j i).val ≠ (z i).val := fun e => ne (Fin.ext e)
      have d := (j i).isLt
      have e := (z i).isLt
      rw [show w j = 0 from single j (by omega),mul_zero]
    · simp [A,conjTranspose_apply,layer,g]
  · simp
lemma strictRun (hm : 2 ≤ M) (hl : 2 ≤ L) (hs : M = L^2) (i k : ℕ) (hi : i < k) (hr : k ≤ r)
    (v : Wire M r → ℂ)
    (ha : i+1 < r) (z : Wire M r)
    (loss : (z ⟨i,by omega⟩).val < M-1 ∨ (z ⟨i+1,ha⟩).val = 0)
    (live : (layer L false ⟨i,by omega⟩ *ᵥ (run M L r i i *ᵥ v)) z ≠ 0) :
    size (run M L r (i+1) k *ᵥ v - run M L r i k *ᵥ v) <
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
      have b := strictStep hm hl hs (⟨i,by omega⟩ : Fin r) (run M L r i i *ᵥ v) ha z loss live
      rw [preserve (run_ok i i (local_proof hm L r))] at b
      exact b
    · simp only [decide_eq_false (by omega : ¬k < i+1),decide_eq_false (by omega : ¬k < i),
        ← mulVec_sub,preserve (local_proof hm L r ⟨k,by omega⟩ false)]
      exact ih (by omega) (by omega) loss live


lemma lostStep (hm : 0 < M) (hm2 : 2 ≤ M) (hl : 2 ≤ L) (hs : M = L^2)
    (hr : 3 ≤ r) (v : Fin (M^r) → ℂ) (hv : 0 < len v) :
    ∃ i ∈ range r, len ((circuit L (i+1) hm - circuit L i hm) *ᵥ v) <
      chord (rowMax M L (r-1-i))*len v := by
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

  have ev : size u = len v := congrArg Real.sqrt (Equiv.sum_comp b.symm (fun j => ‖v j‖^2))
  by_contra! no
  have supp (i : ℕ) (ha : i+1 < r) (z : Wire M r)
      (loss : (z ⟨i,by omega⟩).val < M-1 ∨ (z ⟨i+1,ha⟩).val = 0) :
      (layer L false ⟨i,by omega⟩ *ᵥ (run M L r i i *ᵥ u)) z = 0 := by
    by_contra live
    have t := strictRun hm2 hl hs i r (by omega) le_rfl u ha z loss live
    rw [ev] at t
    apply (not_lt.mpr (no i (mem_range.mpr (by omega))))
    rw [sub_mulVec]
    apply lt_of_eq_of_lt _ t
    unfold len size
    apply congrArg Real.sqrt
    rw [← Equiv.sum_comp a]
    simp only [Pi.sub_apply,e]
  let j : Fin r := ⟨1,by omega⟩
  apply inverseSupport (L:=L) hm2 j (run M L r 1 1 *ᵥ u) _ (⟨0,hm⟩ : Fin M)
  · intro z hz
    have x := supp 0 (by omega) z (Or.inr (congrArg Fin.val hz))
    simp [run,show 0 < r by omega] at x ⊢
    let i : Fin r := ⟨0,by omega⟩
    let base := ∑ t, (if Off i z t then S M (z i) (t i) else 0) * u t
    have e (b : Bool) : (layer L b i *ᵥ u) z = phaseAt L b i z * base := by
      unfold base
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      by_cases g : Off i z t <;> simp [layer,g,mul_assoc]
    rw [e] at x ⊢
    have ne : phaseAt L false i z ≠ 0 := Complex.exp_ne_zero _
    rw [((mul_eq_zero.mp x).resolve_left ne),mul_zero]
  · intro z hz
    exact supp 1 (by omega) z (Or.inl hz)
  · rw [preserve (run_ok 1 1 (local_proof hm2 L r)),ev]
    exact hv

theorem strictBeforeHalf (hl : 2 ≤ L) (hs : M = L^2) (hr : 3 ≤ r)
    (half : B M L r ≤ 1/2) (v : Fin (M^r) → ℂ) (hv : 0 < len v) :
    len ((S (M^r) - V (Φ M L r)) *ᵥ v) < chord (B M L r)*len v := by
  have hm2 : 2 ≤ M := by rw [hs];exact Nat.one_lt_pow (by decide) hl
  have hm : 0 < M := by omega
  letI : NeZero (M^r) := ⟨by positivity⟩
  obtain ⟨h0,h1,_⟩ := square_word_gates hl hs (by omega : 0 < r) hm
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
  have h := hv.ne'
  have step (i : ℕ) (hi : i ∈ range r) :
      InnerProductGeometry.angle (w (i+1)) (w i) ≤ 2*Real.pi*rowMax M L (r-1-i) := by
    apply arcStep _ _ (lt_of_le_of_ne np (Ne.symm h)) (n _) (n _)
      (rowPositive hm (by omega) i (mem_range.mp hi)) (small hl hs _)
    rw [d];exact layerChord hm hm2 hl hs i (mem_range.mp hi) v
  have ec : (∑ i ∈ range r, rowMax M L (r-1-i)) = B M L r := by
    exact (sum_congr rfl (fun i h => (rowCount hm L i (mem_range.mp h)).symm)).trans
      (countCaps M L r (by omega))

  obtain ⟨j,hj,l⟩ := lostStep hm hm2 hl hs hr v hv
  have sl : InnerProductGeometry.angle (w (j+1)) (w j) < 2*Real.pi*rowMax M L (r-1-j) := by
    apply lt_of_le_of_ne (step j hj)
    intro eq
    rw [← d, sphereDistance _ _ _ (n _) (n _),eq,
      show 2 * Real.pi * rowMax M L (r-1-j)/2 = Real.pi * rowMax M L (r-1-j) by ring] at l
    exact lt_irrefl _ l
  have b := sum_lt_sum step ⟨j,hj,sl⟩
  rw [← Finset.mul_sum,ec] at b
  have hn : w 0 ≠ 0 := norm_ne_zero_iff.mp ((n 0).trans_ne h)
  have t := arcSum w r
  rw [angle_self hn,add_zero] at t
  have z : InnerProductGeometry.angle (w r) (w 0)/2 < Real.pi*B M L r := by linarith
  rw [sphereDistance _ _ _ (n _) (n _)]
  have a := angle_nonneg (w r) (w 0)
  have u := mul_le_mul_of_nonneg_left half Real.pi_pos.le
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos],by linarith⟩ z) (by norm_num)) hv

theorem threeNine (v : Fin (9^3) → ℂ) (hv : len v = 1) :
    len ((S (9^3) - V (Φ 9 3 3)) *ᵥ v) < chord (352/729) := by
  have e : B 9 3 3 = 352/729 := by norm_num [B,sum_range_succ]
  have h := strictBeforeHalf (L:=3) (M:=9) (r:=3) (by decide) (by decide) (by decide)
    (by rw [e];norm_num) v (by rw [hv];norm_num)
  rwa [e,hv,mul_one] at h
#print axioms strictBeforeHalf
#print axioms threeNine
end Ratioque.GearboxGauss.ShiftAverage.WordGates
