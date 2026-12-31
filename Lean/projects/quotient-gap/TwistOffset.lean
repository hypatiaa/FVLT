import ShortOffset
open Finset
namespace TwistOffset

theorem near (x n P t N δ : ℝ) (hx : x^2=P*t) (hp : N ≤ P)
    (hn : 0<N) (hb : |n+x| ≤ 6*N) (e : |n-x| ≤ δ) :
    |n^2/P-t| ≤ 6*δ := by
  have h : 0<P := by linarith
  have d := (abs_nonneg _).trans e
  rw [show n^2/P-t=(n-x)*(n+x)/P by field_simp; nlinarith,abs_div,abs_of_pos h,
    div_le_iff₀ h,abs_mul]
  have u := mul_le_mul e hb (abs_nonneg _) d
  nlinarith

theorem unique (x δ : ℝ) (h : 12*δ < 1) (t u : ℕ)
    (ht : |x-t| ≤ 6*δ) (hu : |x-u| ≤ 6*δ) : t=u := by
  rw [abs_le] at ht hu
  have a : (t:ℝ) < (u:ℝ)+1 := by linarith
  have b : (u:ℝ) < (t:ℝ)+1 := by linarith
  have a' : t < u+1 := by exact_mod_cast a
  have b' : u < t+1 := by exact_mod_cast b
  omega

theorem transfer (I T : Finset ℕ) (H : ℕ) (c : ℕ → ℕ → ℂ)
    (v : ℕ → ℕ → ℂ) (mask : ℕ → ℕ → ℕ → ℂ) (D : ℝ)
    (hv : ∀ i ∈ range H, ∀ t ∈ T, ‖v i t‖ ≤ 1)
    (h : ∀ i ∈ range H, ∑ t ∈ T, ‖∑ n ∈ I, c n t * mask i t n‖ ≤ D) :
    ‖∑ n ∈ I, ∑ t ∈ T, c n t * ∑ i ∈ range H, v i t * mask i t n‖ ≤ H*D := by
  have e : (∑ n ∈ I, ∑ t ∈ T, c n t * ∑ i ∈ range H, v i t * mask i t n) =
      ∑ i ∈ range H, ∑ t ∈ T, v i t * ∑ n ∈ I, c n t * mask i t n := by
    simp only [mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro n _
    ring
  rw [e]
  apply le_trans (norm_sum_le _ _)
  have u : ∑ _i ∈ range H, D = H*D := by simp
  rw [← u]
  apply sum_le_sum
  intro i hi
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (h i hi)
  apply sum_le_sum
  intro t ht
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hv i hi t ht) (norm_nonneg _)).trans (by rw [one_mul])

theorem lock (I : Finset ℕ) (z : ℕ → ℂ) (w : ℂ) (D : ℝ)
    (hw : ‖w‖=1) (h : ‖∑ n ∈ I, z n‖ ≤ D) :
    ∑ n ∈ I, (w*z n).re ≤ D := by
  rw [← Complex.re_sum,← mul_sum]
  apply le_trans (Complex.re_le_norm _)
  rwa [norm_mul,hw,one_mul]

theorem noRepeat (x y n P N δ : ℝ) (t u : ℕ) (hx : x^2=P*t) (hy : y^2=P*u)
    (hp : N ≤ P) (hn : 0<N) (hb : |n+x| ≤ 6*N) (hc : |n+y| ≤ 6*N)
    (ex : |n-x| ≤ δ) (ey : |n-y| ≤ δ) (h : 12*δ<1) : t=u :=
  unique _ δ h t u (near x n P t N δ hx hp hn hb ex) (near y n P u N δ hy hp hn hc ey)

end TwistOffset

#print axioms TwistOffset.near
#print axioms TwistOffset.unique
#print axioms TwistOffset.transfer
#print axioms TwistOffset.lock
#print axioms TwistOffset.noRepeat
