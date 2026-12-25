import LayerTail24
open Finset Disp23 Disp24
namespace Disp25
noncomputable def mass (X H g : ℕ) : ℝ :=
  ∑ r ∈ shifts H, |(layer X r g : ℝ)|
theorem outside (X r g : ℕ) (h : ¬g ∣ r) : layer X r g = 0 := by
  unfold layer
  apply sum_eq_zero
  intro i _
  have b : (X/2+1+i).gcd r ≠ g := by intro he; apply h; rw [← he]; exact Nat.gcd_dvd_right _ _
  simp [b]
theorem supportCS (X H g : ℕ) (hh : 0 < H) (hg : 0 < g) :
    mass X H g ^ 2 ≤ (2*(H:ℝ)/g) * energy X H g := by
  let s := (shifts H).filter fun r => g ∣ r
  have hc := multiples g (2*H) s id Function.injective_id (by
    intro r hr
    obtain ⟨a,b⟩ := mem_filter.mp hr
    have t := mem_Ico.mp (mem_filter.mp a).1
    exact ⟨hh.trans_le t.1,t.2.le,b⟩)
  have a : (s.card:ℝ) ≤ 2*(H:ℝ)/g := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<g)).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hg).mp hc
  have e : mass X H g = ∑ r ∈ s, |(layer X r g:ℝ)| := by
    symm
    exact sum_subset (filter_subset _ _) (by
      intro r hr nr
      rw [outside X r g (fun h => nr (mem_filter.mpr ⟨hr,h⟩))]; simp)
  rw [e]
  have u := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun r => |(layer X r g:ℝ)|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at u
  unfold energy
  push_cast
  exact u.trans (mul_le_mul a (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;positivity)) (by positivity) (by positivity))
noncomputable def weight (g : ℕ) : ℝ := 1/((g:ℝ)*Real.sqrt g)
theorem weightSum (b : ℕ) (hb : 1 ≤ b) :
    ∑ g ∈ Icc 1 b, weight g ≤ 3 - 2/Real.sqrt b := by
  induction b,hb using Nat.le_induction with
  | base => norm_num [weight]
  | succ b hb ih =>
    have e : Icc 1 (b+1) = insert (b+1) (Icc 1 b) := by ext; simp;omega
    rw [e,sum_insert (by simp)]
    have p : (0:ℝ) < b := by positivity
    have q := Real.sqrt_le_sqrt (show (b:ℝ) ≤ b+1 by linarith)
    have x := Real.sq_sqrt p.le
    have y := Real.sq_sqrt (show (0:ℝ) ≤ b+1 by positivity)
    have key : weight (b+1) ≤ 2/Real.sqrt b - 2/Real.sqrt (b+1:ℕ) := by
      unfold weight
      push_cast
      have ha := Real.sqrt_pos.mpr p
      generalize Real.sqrt (b:ℝ) = a at *
      generalize Real.sqrt ((b:ℝ)+1) = c at *
      have hc := ha.trans_le q
      have h : 1 ≤ 2*c*(c-a) := by nlinarith [sq_nonneg (c-a)]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left h hc.le, congrArg (fun z : ℝ => z*(c-a)) y]
    linarith
#print axioms supportCS
#print axioms weightSum
end Disp25
