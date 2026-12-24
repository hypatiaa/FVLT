import GearboxOperator
noncomputable section
namespace Ratioque.GearboxGauss.ShiftAverage.WordGates
open Coherent Words Finset Matrix
open scoped Classical
variable {M L : ℕ}

def chord (t : ℝ) := 2 * Real.sin (Real.pi*t)

theorem twoWord (hl : 2 ≤ L) (hs : M = L^2) :
    OpBound (S (M^2) - V (Φ M L 2)) (chord (B M L 2)) ∧
    ∃ v : Fin (M^2) → ℂ, len v = 1 ∧
      len ((S (M^2) - V (Φ M L 2)).mulVec v) = chord (B M L 2) := by
  have hm2 : 2 ≤ M := by rw [hs];exact Nat.one_lt_pow (by decide) hl
  have hm : 0 < M := by omega
  have hp : 0 < M^2 := by positivity
  letI : NeZero (M^2) := ⟨hp.ne'⟩
  obtain ⟨h0,h1,_⟩ := square_word_gates hl hs (by decide : 0 < 2) hm
  rw [← h0,← h1]
  let C := chord (B M L 2)
  let z₀ : Wire M 2 := fun _ => ⟨M-1,by omega⟩
  let f := fun z : Wire M 2 => restored M L 0 1 (z 0).val (z 1).val
  have bc : B M L 2 = cap M L 0 1 := by norm_num [B,cap]
  have eq : f z₀ = B M L 2 := by
    have a : (M-1)%L = L-1 := by rw [hs,sq]; exact lastMod (by omega) (by omega)
    simp [f,z₀,restored,bc,cap,a,Nat.cast_sub (by omega : 1≤M),Nat.cast_sub (by omega : 1≤L)]
  have hf (z : Wire M 2) : 0 ≤ f z ∧ f z ≤ B M L 2 := by
    rw [bc];exact term_bounds (by omega) (z 0).isLt (z 1).isLt 0 1
  have upper : Real.pi * B M L 2 ≤ Real.pi / 2 := by
    have b := B_lt hl hs (by decide : 2 ≤ 2)
    rw [Nat.cast_ofNat,show (2:ℝ)-1=1 by norm_num] at b
    have c : (1:ℝ)/L ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hl)
    linarith [mul_le_mul_of_nonneg_left (b.le.trans c) Real.pi_pos.le]
  have bounds (z : Wire M 2) : 0 ≤ chord (f z) ∧ chord (f z) ≤ C := by
    have a := mul_nonneg Real.pi_pos.le (hf z).1
    have b := mul_le_mul_of_nonneg_left (hf z).2 Real.pi_pos.le
    exact ⟨mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi a (by linarith [Real.pi_pos])),
      mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) upper b) (by norm_num)⟩
  have cp : 0 ≤ C := (bounds z₀).1.trans (bounds z₀).2
  have ph (z : Wire M 2) : ‖phaseAt L true 0 z - phaseAt L false 0 z‖ = chord (f z) := by
    have q : diagTurns L true 0 z =  f z + diagTurns L false 0 z := by
      norm_num [diagTurns,readWord,sum_range_succ,f]; ring
    unfold phaseAt
    rw [q,mul_add,cis_add,← sub_one_mul,norm_mul,show ‖cis _‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
    unfold cis
    rw [mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2*Real.pi*f z/2=Real.pi*f z by ring,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 2 * Real.sin (Real.pi * f z) from (bounds z).1)]
    rfl
  let A : Gate (Wire M 2) := layer L false 0
  let F : Gate (Wire M 2) := layer L true 0
  have ha : OK A := local_proof hm2 L 2 0 false
  have pointwise (v : Wire M 2 → ℂ) (z : Wire M 2) :
      ‖(F *ᵥ v - A *ᵥ v) z‖ = chord (f z) * ‖(A *ᵥ v) z‖ := by
    let u := ∑ t, (if Off 0 z t then S M (z 0) (t 0) else 0) * v t
    have e (b : Bool) : (layer L b 0 *ᵥ v) z = phaseAt L b 0 z * u := by
      unfold u
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      by_cases g : Off 0 z t <;> simp [layer,g,mul_assoc]
    unfold F A
    rw [Pi.sub_apply,e,e,← sub_mul,norm_mul,norm_mul,ph,
        show ‖phaseAt L false 0 z‖ = 1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
  obtain ⟨ho,hx⟩ := label_proof hm 2
  let a := Equiv.ofBijective _ ho
  let b := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hx,by simp [Wire]⟩)
  have last : (layer L true 1 : Gate (Wire M 2)) = layer L false 1 := by
    ext z w
    simp [layer,phaseAt,diagTurns,sum_range_succ]
  have reduce (v : Fin (M^2) → ℂ) :
      len ((circuit L 2 hm - circuit L 0 hm).mulVec v) =
        size (F *ᵥ (v ∘ b.symm) - A *ᵥ (v ∘ b.symm)) := by
    let u := v ∘ b.symm
    have e (h : ℕ) (y : Fin (M^2)) :
        (circuit L h hm *ᵥ v) y = (run M L 2 h 2 *ᵥ u) (a y) := by
      rw [mulVec,dotProduct,mulVec,dotProduct,← Equiv.sum_comp b]
      apply sum_congr rfl
      intro j _
      simp only [u,Function.comp_apply,b.symm_apply_apply];rfl
    rw [sub_mulVec]
    have l : size (run M L 2 2 2 *ᵥ u - run M L 2 0 2 *ᵥ u) = size (F *ᵥ u - A *ᵥ u) := by
      have et : run M L 2 2 2 = layer L true 1 * F := by simp [run,F]
      have ef : run M L 2 0 2 = layer L false 1 * A := by simp [run,A]
      rw [et,ef,last,← mulVec_mulVec,← mulVec_mulVec,← mulVec_sub,preserve (local_proof hm2 L 2 1 false)]
    apply Eq.trans _ l
    unfold len size
    apply congrArg Real.sqrt
    rw [← Equiv.sum_comp a]
    simp only [Pi.sub_apply,e]
  constructor
  · intro v
    rw [reduce]
    let u := v ∘ b.symm
    have t := sum_le_sum (s:=univ) fun z _ => pow_le_pow_left₀ (norm_nonneg _)
      ((pointwise u z).le.trans (mul_le_mul_of_nonneg_right (bounds z).2 (norm_nonneg _))) 2
    simp only [mul_pow,← Finset.mul_sum] at t
    have h := Real.sqrt_le_sqrt t
    rw [Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq cp] at h
    exact h.trans_eq (congrArg (C * ·) ((preserve ha u).trans
      (congrArg Real.sqrt (Equiv.sum_comp b.symm (fun j => ‖v j‖^2)))))
  · let w : Wire M 2 → ℂ := Pi.single z₀ 1
    let u := Aᴴ *ᵥ w
    have hw : size w = 1 := by
      unfold size
      rw [sum_eq_single z₀]
      · simp [w]
      · intro j _ ne; simp [w,Pi.single_apply,ne]
      · simp
    have eu : A *ᵥ u = w := by
      unfold u
      have inv : A * Aᴴ = 1 := mul_eq_one_comm.mp (show Aᴴ * A = 1 from ha)
      rw [mulVec_mulVec,inv,one_mulVec]
    refine ⟨u ∘ b,?_,?_⟩
    · exact (congrArg Real.sqrt (Equiv.sum_comp b (fun j => ‖u j‖^2))).trans
        ((preserve ha u).symm.trans (by rw [eu,hw]))
    · rw [reduce,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
      unfold size
      rw [sum_eq_single z₀]
      · rw [pointwise,eu,eq]
        simpa [w] using Real.sqrt_sq cp
      · intro j _ ne
        rw [pointwise,eu]
        simp [w,Pi.single_apply,ne]
      · simp
#print axioms twoWord
end Ratioque.GearboxGauss.ShiftAverage.WordGates
