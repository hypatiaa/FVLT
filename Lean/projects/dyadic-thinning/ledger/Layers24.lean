import ActualBand23
open Finset Disp23
namespace Disp24
def layer (X r g : ℕ) : ℤ :=
  ∑ i ∈ range (X-X/2-r), if (X/2+1+i).gcd r = g then
    band X i * band X (i+r) else 0
def energy (X H g : ℕ) := ∑ r ∈ shifts H, layer X r g ^ 2
theorem decompose (X r : ℕ) (hr : 0 < r) :
    corr (band X) (X-X/2) r = ∑ g ∈ r.divisors, layer X r g := by
  unfold layer corr
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have e : (X/2+1+i).gcd r ∈ r.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hr.ne'⟩
  simp [e]
theorem aggregate (X H K : ℕ) (hh : 0 < H)
    (hk : ∀ r ∈ shifts H, r.divisors.card ≤ K) :
    moment (band X) (X-X/2) H ≤ (K:ℤ) * ∑ g ∈ Icc 1 (2*H), energy X H g := by
  unfold energy moment
  rw [sum_comm (s := Icc 1 (2*H)),mul_sum]
  apply sum_le_sum
  intro r hr
  obtain ⟨lo,hi⟩ := mem_Ico.mp (mem_filter.mp hr).1
  rw [decompose X r (hh.trans_le lo)]
  have b := sum_mul_sq_le_sq_mul_sq r.divisors (fun _ => (1:ℤ)) (layer X r)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at b
  refine b.trans (mul_le_mul (by exact_mod_cast hk r hr) ?_ (by positivity) (by positivity))
  apply sum_le_sum_of_subset_of_nonneg
  · intro g hg
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hg,(Nat.le_of_dvd (hh.trans_le lo) (Nat.mem_divisors.mp hg).1).trans hi.le⟩
  · intros; positivity
theorem squareSum (b : ℕ) (hb : 1 ≤ b) :
    ∑ g ∈ Icc 1 b, 1/(g:ℝ)^2 ≤ 2 := by
  have e : Icc 1 b = insert 1 (Ioc 1 b) := by ext; simp;omega
  rw [e,sum_insert (by simp)]
  have h := telescoping 1 b (by decide) hb
  norm_num at h ⊢
  linarith [show (0:ℝ) ≤ (b:ℝ)⁻¹ by positivity]
theorem uniform (X H K : ℕ) (hh : 0 < H) (B : ℝ) (hb : 0 ≤ B)
    (hk : ∀ r ∈ shifts H, r.divisors.card ≤ K)
    (h : ∀ g ∈ Icc 1 (2*H), (energy X H g : ℝ) ≤ B / (g:ℝ)^2) :
    (moment (band X) (X-X/2) H : ℝ) ≤ K * (B * 2) := by
  have e := (Int.cast_le (R:=ℝ)).mpr (aggregate X H K hh hk)
  push_cast at e
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (sum_le_sum h).trans ?_
  have u := mul_le_mul_of_nonneg_left (squareSum (2*H) (by omega)) hb
  simpa only [mul_sum,← mul_div_assoc,mul_one] using u
#print axioms decompose
#print axioms aggregate
#print axioms squareSum
#print axioms uniform
end Disp24
