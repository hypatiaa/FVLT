import Chains
open Finset
namespace WindCap.Atlas
noncomputable section
def R (n : ℕ) := (WindCap.A n - diagonal n)/(n:ℝ)
def delta (f : ℕ → ℝ) (p n : ℕ) := f (p*n)-f n
theorem comm (f v : ℕ → ℝ) (p n : ℕ) :
    f (p*n)*v (p*n) - f n*v (p*n) = delta f p n * v (p*n) := by
  rw [delta,sub_mul]
theorem square (f : ℕ → ℝ) (p q n : ℕ) :
    delta (delta f q) p n = f (p*q*n)-f (p*n)-f (q*n)+f n := by
  unfold delta
  rw [← mul_assoc q p n,mul_comm q p]
  ring
theorem outgoing (f : ℕ → ℝ) (ps : Finset ℕ) (n : ℕ) :
    0 ≤ ∑ p ∈ ps, (delta f p n)^2 := sum_nonneg fun _ _ => sq_nonneg _
theorem point (s : Finset ℕ) (n : ℕ) (hn : n ∈ s) (m g e : ℝ)
    (gp : 0 < g) (gap : g * (∑ d ∈ s, (R d-m)^2) ≤ e) :
    (R n-m)^2 ≤ e/g := by
  rw [le_div_iff₀ gp,mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun d => (R d-m)^2) (fun _ _ => sq_nonneg _) hn) gp.le) gap
theorem bridge (B : ℕ → ℝ) (cap : U (fun n => (n:ℝ)*B n))
    (dom : ∀ n, 0 < n → |R n| ≤ B n) : U WindCap.A := by
  apply signedTransfer.mpr
  intro k hk
  obtain ⟨C,c,h⟩ := cap k hk
  refine ⟨C,c,fun n hn => le_trans ?_ (h n hn)⟩
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have z := dom n hn
  have a := (div_le_iff₀ hp).mp (le_trans (le_abs_self _) z : (WindCap.A n - diagonal n)/(n:ℝ) ≤ B n)
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le (by simpa only [mul_comm] using a) (mul_nonneg hp.le ((abs_nonneg _).trans z))
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
theorem splitZero (P : V →ₗ[ℝ] V) (Q : W →ₗ[ℝ] W) (T : V →ₗ[ℝ] W) (r : V) (b : W) :
    Q (T r + b) = Q (T (P r)) + Q (T (r - P r)) + Q b := by
  simp only [map_add,map_sub]; abel
theorem noConversion (Q : W →ₗ[ℝ] W) (T : V →ₗ[ℝ] W)
    (u : V → V) (v : W → W) (inv : ∀ y, Q (v y) = Q y)
    (inter : ∀ x, v (T x) = T (u x)) (x : V) :
    Q (T (u x - x)) = 0 := by
  rw [map_sub,map_sub,← inter,inv,sub_self]
theorem leakage (s : Finset ℕ) (w : ℕ → ℝ) (m : ℝ) :
    ∑ i ∈ s, w i * R i = (∑ i ∈ s, w i)*m + ∑ i ∈ s, w i*(R i-m) := by
  rw [sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring
#print axioms bridge
#print axioms point
#print axioms noConversion
#print axioms splitZero
#print axioms leakage
#print axioms square
#print axioms comm
#print axioms outgoing
end
end WindCap.Atlas
