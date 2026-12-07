import CompositeTransform
import FareyAnchorTwist
import PrimitivePolyaVinogradov

/-! A Pólya–Vinogradov bound for the actual lifted residue weight. -/

namespace FareyAnchorSieve

open Finset
open scoped Classical ComplexConjugate
noncomputable section

private theorem weighted_prefix_eq (v : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ Icc 1 n, (j : ℂ) * v j) =
      ((n : ℂ) + 1) * (∑ j ∈ Icc 1 n, v j) -
        ∑ m ∈ Icc 1 n, ∑ j ∈ Icc 1 m, v j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hset : Icc 1 (n + 1) = insert (n+1) (Icc 1 n) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : n + 1 ∉ Icc 1 n := by simp
    rw [hset, sum_insert hnot, sum_insert hnot, sum_insert hnot]
    rw [hset, sum_insert hnot]
    rw [ih]
    push_cast
    ring

private theorem norm_weighted_prefix_le (v : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    {n : ℕ} (hn : 0 < n) (hb : ∀ m, ‖∑ j ∈ Icc 1 m, v j‖ ≤ B) :
    ‖∑ j ∈ Icc 1 n, (j : ℂ) * v j‖ ≤ 3 * (n : ℝ) * B := by
  rw [weighted_prefix_eq]
  have hfirst : ‖((n : ℂ) + 1) * (∑ j ∈ Icc 1 n, v j)‖ ≤ ((n : ℝ) + 1) * B := by
    rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hb n) (by positivity)
  have hsecond : ‖∑ m ∈ Icc 1 n, ∑ j ∈ Icc 1 m, v j‖ ≤ (n : ℝ) * B := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ m ∈ Icc 1 n, B := sum_le_sum fun m _ => hb m
      _ = _ := by simp [sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (norm_sub_le _ _).trans <| (add_le_add hfirst hsecond).trans (by nlinarith)

theorem norm_lift_prefix_le {f h : ℕ} [NeZero f] (hf : 1 < f) (hh : 0 < h)
    (ξ : DirichletCharacter ℂ f) (hξ : ξ.IsPrimitive) (n : ℕ) :
    ‖∑ j ∈ Icc 1 n, ξ.changeLevel (dvd_mul_right f h) (j : ZMod (f*h))‖ ≤
      (h.divisors.card : ℝ) * (Real.sqrt f * (1 + Real.log f)) := by
  have hb : 0 ≤ Real.sqrt f * (1 + Real.log f) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ f by exact_mod_cast hf.le)
    positivity
  simpa only [one_mul] using (calc
    ‖∑ j ∈ Icc 1 n, (1 : ℂ) * ξ.changeLevel (dvd_mul_right f h) (j : ZMod (f*h))‖
        = ‖∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℂ) * ξ (d : ZMod f) *
          ∑ j ∈ Icc 1 (n/d), ξ (j : ZMod f)‖ := by
            rw [sum_lifted_twist hh ξ n (fun _ => 1)]; simp only [one_mul]
    _ ≤ ∑ d ∈ h.divisors, Real.sqrt f * (1 + Real.log f) := by
      apply (norm_sum_le ..).trans
      apply sum_le_sum
      intro d _
      rw [norm_mul, norm_mul]
      have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      have hprod : ‖(ArithmeticFunction.moebius d : ℂ)‖ * ‖ξ (d : ZMod f)‖ ≤ 1 := by
        simpa using (mul_le_mul hmu (ξ.norm_le_one (d : ZMod f)) (norm_nonneg _) zero_le_one)
      calc
        _ ≤ 1 * ‖∑ j ∈ Icc 1 (n/d), ξ (j : ZMod f)‖ :=
          mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
        _ ≤ _ := by simpa using polya_vinogradov_primitive hf hξ (n/d)
    _ = _ := by simp [sum_const, nsmul_eq_mul])

private theorem sum_units_val_eq_sum_nat {r : ℕ} [NeZero r] (hr : 1 < r)
    (ψ : DirichletCharacter ℂ r) :
    (∑ a : (ZMod r)ˣ, (((a : ZMod r).val : ℕ) : ℂ) * ψ (a : ZMod r)) =
      ∑ j ∈ Icc 1 r, (j : ℂ) * ψ (j : ZMod r) := by
  let v := fun z : ZMod r => (z.val : ℂ) * ψ z
  have hu : (∑ z ∈ (univ : Finset (ZMod r)).filter IsUnit, v z) = ∑ a : (ZMod r)ˣ, v a := by
    apply sum_bij (fun z hz => ((mem_filter.mp hz).2).unit)
    · intros; simp
    · intro x hx y hy hxy
      simpa only [IsUnit.unit_spec] using congrArg Units.val hxy
    · intro a _
      refine ⟨a.val, mem_filter.mpr ⟨mem_univ _, a.isUnit⟩, ?_⟩
      apply Units.ext
      exact IsUnit.unit_spec _
    · intro a ha
      rw [IsUnit.unit_spec]
  have hall : (∑ z ∈ (univ : Finset (ZMod r)).filter IsUnit, v z) = ∑ z : ZMod r, v z := by
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hz : IsUnit z
    · simp [hz]
    · simp [hz, v, MulChar.map_nonunit _ hz]
  have hcast : (∑ j ∈ range r, (j : ℂ) * ψ (j : ZMod r)) = ∑ z : ZMod r, v z := by
    refine sum_nbij' (fun j => (j : ZMod r)) (fun z => z.val) (by simp)
      (fun z _ => mem_range.mpr (ZMod.val_lt z))
      (fun j hj => ZMod.val_cast_of_lt (mem_range.mp hj)) (by simp) ?_
    intro j hj
    change (j : ℂ) * ψ (j : ZMod r) = (((j : ZMod r).val : ℕ) : ℂ) * ψ (j : ZMod r)
    rw [ZMod.val_cast_of_lt (mem_range.mp hj)]
  calc
    _ = ∑ z : ZMod r, v z := hu.symm.trans hall
    _ = ∑ j ∈ range r, (j : ℂ) * ψ (j : ZMod r) := hcast.symm
    _ = _ := by
      have h0 : range r = insert 0 (Ico 1 r) := by
        ext j
        simp only [mem_range, mem_insert, mem_Ico]
        omega
      have hr' : Icc 1 r = insert r (Ico 1 r) := by
        ext j
        simp only [mem_Icc, mem_insert, mem_Ico]
        omega
      rw [h0, hr', sum_insert (by simp), sum_insert (by simp)]
      simp [ψ.map_zero' hr.ne']

theorem characterWeight_eq_weighted_prefix {r : ℕ} [NeZero r] (hr : 1 < r)
    (ψ : DirichletCharacter ℂ r) :
    FareyComposite.characterWeight ψ =
      -((r.totient : ℂ)⁻¹ * (r : ℂ)⁻¹) *
        ∑ j ∈ Icc 1 r, (j : ℂ) * ψ⁻¹ (j : ZMod r) := by
  rw [← sum_units_val_eq_sum_nat hr ψ⁻¹]
  simp only [FareyComposite.characterWeight, FareyComposite.coefficient,
    FareyComposite.residueWeight, ← RCLike.star_def, MulChar.star_apply']
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro a _
  ring

theorem norm_lift_weight_le {f h : ℕ} [NeZero f] [NeZero (f*h)]
    (hf : 1 < f) (hh : 0 < h) (ξ : DirichletCharacter ℂ f) (hξ : ξ.IsPrimitive) :
    ‖FareyComposite.characterWeight (ξ.changeLevel (dvd_mul_right f h))‖ ≤
      3 * (h.divisors.card : ℝ) * (Real.sqrt f * (1 + Real.log f)) / ((f*h).totient : ℝ) := by
  let r := f*h
  have hr : 1 < r := Nat.lt_of_lt_of_le hf (Nat.le_mul_of_pos_right f hh)
  have hξinv : ξ⁻¹.IsPrimitive := by
    simpa only [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv] using hξ
  have hb : 0 ≤ (h.divisors.card : ℝ) * (Real.sqrt f * (1 + Real.log f)) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ f by exact_mod_cast hf.le)
    positivity
  rw [characterWeight_eq_weighted_prefix hr, norm_mul, norm_neg, norm_mul, norm_inv, norm_inv,
    Complex.norm_natCast, Complex.norm_natCast]
  have hnorm := norm_weighted_prefix_le
    (fun j : ℕ => (ξ⁻¹).changeLevel (dvd_mul_right f h) (j : ZMod r)) hb
    (Nat.zero_lt_of_lt hr) (norm_lift_prefix_le hf hh ξ⁻¹ hξinv)
  simp only [map_inv] at hnorm
  refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans ?_
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hr).ne'
  have ht0 : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Nat.zero_lt_of_lt hr)).ne'
  change (r.totient : ℝ)⁻¹ * (r : ℝ)⁻¹ * _ ≤ _
  apply le_of_eq
  field_simp [hr0, ht0]
  ring

end
end FareyAnchorSieve
