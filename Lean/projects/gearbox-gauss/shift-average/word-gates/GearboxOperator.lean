import GearboxPeak
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace Ratioque.GearboxGauss.ShiftAverage.WordGates
open Coherent Words Finset Matrix
open scoped Classical
variable {M L r : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def size (v : D → ℂ) := Real.sqrt (∑ i, ‖v i‖^2)

lemma preserve {A : Gate D} (h : OK A) (v : D → ℂ) : size (A *ᵥ v) = size v := by
  have eq (w : D → ℂ) : star w ⬝ᵥ w = ((∑ i, ‖w i‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self];rfl
  have e : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ v := by
    unfold OK at h
    rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,h,one_mulVec]
  rw [eq,eq] at e
  exact congrArg Real.sqrt (Complex.ofReal_injective e)

lemma rowCount (hm : 0 < M) (L : ℕ) (i : ℕ) (hi : i < r) :
    (∑ j ∈ range r, cap M L i j) = rowMax M L (r-1-i) := by
  induction r with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : i = n
    · subst i
      rw [sum_eq_zero (fun j hj => by
        have := mem_range.mp hj
        simp [cap,show j ≠ n+1 by omega,show ¬ n+2 ≤ j by omega])]
      simp [cap,rowMax]
    rw [ih (by omega)]
    by_cases b : n=i+1
    · subst n
      simp [cap,rowMax]
      ring
    have a : i+2 ≤ n := by omega
    simp only [cap,ite_eq_right b,ite_eq_left a,rowMax,ite_eq_right (by omega : n-1-i ≠ 0),
      ite_eq_right (by omega : n+1-1-i ≠ 0)]
    rw [show n-1-i+1=n-i by omega,show n+1-1-i=n-i by omega,pow_succ]
    field_simp
    <;> ring

lemma phaseBound (hm : 0 < M) (hl : 0 < L) (i : Fin r) (z : Wire M r) :
    ‖phaseAt L true i z - phaseAt L false i z‖ ≤
      2 * Real.pi * rowMax M L (r-1-i.val) := by
  have a : 0 ≤ diagTurns L true i z - diagTurns L false i z ∧
      diagTurns L true i z - diagTurns L false i z ≤ rowMax M L (r-1-i.val) := by
    unfold diagTurns
    rw [← sum_sub_distrib,← rowCount hm L i.val i.isLt]
    have term (j : ℕ) (hj : j ∈ range r) :=
      term_bounds hl (z i).isLt (show readWord z j < M by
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
  exact le_trans Real.norm_exp_I_mul_ofReal_sub_one_le
    (by rw [Real.norm_eq_abs,abs_of_nonneg q];exact mul_le_mul_of_nonneg_left a.2 (by positivity))

lemma stepSize (hm : 2 ≤ M) (hl : 0 < L) (i : Fin r) (v : Wire M r → ℂ) :
    size ((layer L true i *ᵥ v) - (layer L false i *ᵥ v)) ≤
      2 * Real.pi * rowMax M L (r-1-i.val) * size v := by
  let c := 2 * Real.pi * rowMax M L (r-1-i.val)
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
    exact mul_le_mul_of_nonneg_right (phaseBound (by omega) hl i z) (norm_nonneg _)
  have cp : 0 ≤ c := (norm_nonneg _).trans (phaseBound (by omega) hl i (fun _ => ⟨0,by omega⟩))
  have le := sum_le_sum (s:=univ) (fun z _ => pow_le_pow_left₀ (norm_nonneg _) (h z) 2)
  simp only [mul_pow,← Finset.mul_sum] at le
  have e := Real.sqrt_le_sqrt le
  rw [Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq cp] at e
  exact e.trans_eq (congrArg (c * ·) (preserve (local_proof hm L r i false) v))

lemma beforeStep (M L r i k : ℕ) (h : k ≤ i) :
    run M L r (i+1) k = run M L r i k := by
  induction k with
  | zero => simp [run]
  | succ k ih => simp [run,ih (by omega),show k < i by omega,show k < i+1 by omega]

lemma runDiff (hm : 2 ≤ M) (hl : 0 < L) (i k : ℕ) (hi : i < k) (hr : k ≤ r)
    (v : Wire M r → ℂ) :
    size (run M L r (i+1) k *ᵥ v - run M L r i k *ᵥ v) ≤
      2 * Real.pi * rowMax M L (r-1-i) * size v := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [run,run,dite_eq_left (by omega : k < r),dite_eq_left (by omega : k < r),
      ← mulVec_mulVec,← mulVec_mulVec]
    by_cases e : k = i
    · subst k
      simp only [decide_eq_true (show i < i+1 by omega),lt_self_iff_false,decide_false,
        beforeStep M L r i i le_rfl]
      have b := stepSize hm hl (⟨i,by omega⟩ : Fin r) (run M L r i i *ᵥ v)
      rw [preserve (run_ok i i (local_proof hm L r))] at b
      exact b
    · simp only [decide_eq_false (by omega : ¬k < i+1),decide_eq_false (by omega : ¬k < i),
        ← mulVec_sub,preserve (local_proof hm L r ⟨k,by omega⟩ false)]
      exact ih (by omega) (by omega)

theorem hybridSpec (hm : 0 < M) (hm2 : 2 ≤ M) (hl : 0 < L) : HybridSpec M L r hm := by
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
  have t := runDiff hm2 hl i r hi le_rfl u
  have ev : size u = len v := congrArg Real.sqrt (Equiv.sum_comp b.symm (fun j => ‖v j‖^2))
  rw [ev] at t
  rw [sub_mulVec]
  apply le_trans (le_of_eq _) t
  unfold len size
  apply congrArg Real.sqrt
  rw [← Equiv.sum_comp a]
  simp only [Pi.sub_apply,e]

theorem opSpec (hl : 2 ≤ L) (hs : M = L^2) (hr : 1 ≤ r) (hm : 0 < M)
    (hh : HybridSpec M L r hm) : OpSpec M L r := by
  letI : NeZero (M^r) := ⟨by positivity⟩
  obtain ⟨h0,h1,hu⟩ := square_word_gates hl hs hr hm
  intro v
  let E := fun w : Fin (M^r) → ℂ => WithLp.toLp 2 w
  have ne (w : Fin (M^r) → ℂ) : ‖E w‖ = len w := EuclideanSpace.norm_eq _
  have de (w z : Fin (M^r) → ℂ) : ‖E w - E z‖ = len (w-z) := by
    rw [← ne];rfl
  have eq (a b : ℝ) : min a b * len v = min (a*len v) (b*len v) := by
    have p : 0 ≤ len v := Real.sqrt_nonneg _
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_right h p)]
    · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_right h p)]
  rw [sub_mulVec,eq]
  apply le_min
  · have t := norm_sub_le (E (S (M^r) *ᵥ v)) (E (V (Φ M L r) *ᵥ v))
    rw [de,ne,ne] at t
    have ht : OK (S (M^r)) := by
      rw [← h1]
      exact relabel_ok (run_ok r r (local_proof (by rw [hs];exact Nat.one_lt_pow (by decide) hl) L r))
        _ _ (label_proof hm r).1 (label_proof hm r).2
    rw [show len (S (M^r) *ᵥ v) = len v from preserve ht v,
        show len (V (Φ M L r) *ᵥ v) = len v from preserve hu v,← two_mul] at t
    exact t
  · have t := hybrid (fun i => E (circuit L i hm *ᵥ v))
      (fun i => 2*Real.pi*rowMax M L (r-1-i)*len v) r (by
        intro i hi
        rw [de,← sub_mulVec]
        exact hh i hi v)
    rw [de,h1,h0,← Finset.sum_mul,← Finset.mul_sum] at t
    have ec : (∑ i ∈ range r, rowMax M L (r-1-i)) = B M L r := by
      exact (sum_congr rfl (fun i h => (rowCount hm L i (mem_range.mp h)).symm)).trans
        (countCaps M L r hr)
    rwa [ec] at t

theorem gearboxTarget : Target := by
  intro M L r hl hs hr hm hp
  letI : NeZero (M^r) := ⟨hp.ne'⟩
  obtain ⟨h0,h1,hu⟩ := square_word_gates hl hs hr hm
  have hh := hybridSpec (r:=r) hm (by rw [hs];exact Nat.one_lt_pow (by decide) hl) (by omega : 0 < L)
  exact ⟨h0,h1,hu,peak hl hs hr,attains hl hs hr hp,B_lt hl hs,hh,opSpec hl hs hr hm hh⟩
#print axioms hybridSpec
#print axioms opSpec
#print axioms gearboxTarget
end Ratioque.GearboxGauss.ShiftAverage.WordGates
