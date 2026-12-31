import LaneContrast
open LaneContrast FockResidual PrimeLanes AdaptiveLanes PartnerBand ContrastCertificate
noncomputable section
namespace Folded

theorem residual (a b c d e f : ℂ) (U L₂ L₃ L₆ : ℝ)
    (hu : total a b c d e f ≤ U)
    (h₂ : L₂ ≤ q2 a b c d e f) (h₃ : L₃ ≤ q3 a b c d e f)
    (h₆ : L₆ ≤ q6 a b c d e f) :
    dc a b c d e f ≤ U-L₂-L₃-L₆ := by
  linarith [six a b c d e f]

theorem occupation (x : ℕ → ℂ) (u : ℕ → ℝ) (h : ∀ j < 6, ‖x j‖ ≤ u j) :
    total (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ≤
      6*((u 0)^2+(u 1)^2+(u 2)^2+(u 3)^2+(u 4)^2+(u 5)^2) := by
  have p (j : ℕ) (hj : j < 6) : energy (x j) ≤ (u j)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h j hj) 2
  unfold total
  linarith [p 0 (by decide),p 1 (by decide),p 2 (by decide),p 3 (by decide),
    p 4 (by decide),p 5 (by decide)]

theorem lane_fold (a b l : ℕ) (k : ℕ) (ps : List ℕ) (hp : 0 < ps.prod)
    (U L₂ L₃ L₆ : ℕ → ℝ) :
    let z := LaneFold.signal l k
    let S := Finset.Ioc a b
    let m := 6*ps.prod
    let x := slot S z m
    (∀ r < m, total (x r 0) (x r 1) (x r 2) (x r 3) (x r 4) (x r 5) ≤ U r) →
    (∀ r < m, L₂ r ≤ q2 (x r 0) (x r 1) (x r 2) (x r 3) (x r 4) (x r 5)) →
    (∀ r < m, L₃ r ≤ q3 (x r 0) (x r 1) (x r 2) (x r 3) (x r 4) (x r 5)) →
    (∀ r < m, L₆ r ≤ q6 (x r 0) (x r 1) (x r 2) (x r 3) (x r 4) (x r 5)) →
    ‖lane l k a b‖^2 ≤ cost S (cross z) 6 ps +
      ∑ r ∈ Finset.range m, min (budget S z m r) (U r-L₂ r-L₃ r-L₆ r) := by
  intro z S m x hu h₂ h₃ h₆
  rw [← LaneFold.start]
  refine combined S z 6 ps m (by unfold m; positivity) rfl _ ?_
  intro r hr
  refine le_min (local_bound _ _ _ _) ?_
  rw [cell_eq]
  have h := Finset.mem_range.mp hr
  exact residual _ _ _ _ _ _ _ _ _ _ (hu r h) (h₂ r h) (h₃ r h) (h₆ r h)

theorem quadratic (u v : ℂ) (hn : ‖u‖ = 1) (h : u*v = 1) :
    ‖u+v-2‖ = ‖u-1‖^2 := by
  have e : u*(u+v-2) = (u-1)^2 := by linear_combination h
  rw [← norm_pow, ← e,norm_mul,hn,one_mul]

theorem quartic (u v : ℂ) (hn : ‖u‖ = 1) (h : u*v = 1) :
    ‖u^3+v^3-9*(u+v)+16‖ ≤ 6*‖u-1‖^4 := by
  have e : u^3*(u^3+v^3-9*(u+v)+16) = (u^2+4*u+1)*(u-1)^4 := by
    linear_combination ((u*v)^2+u*v+1-9*u^2)*h
  have b : ‖u^2+4*u+1‖ ≤ 6 := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul,norm_pow,hn]
    norm_num
  have p := mul_le_mul_of_nonneg_right b (show 0 ≤ ‖u-1‖^4 by positivity)
  rw [← norm_pow,← norm_mul,← e,norm_mul,norm_pow,hn,one_pow,one_mul] at p
  rw [norm_pow] at p
  exact p
#print axioms lane_fold
#print axioms occupation
#print axioms quadratic
#print axioms quartic
end Folded

namespace Folded
def defect (u v : ℂ) :=
  2048 - 1225*(u+v) + 245*(u^3+v^3) - 49*(u^5+v^5) + 5*(u^7+v^7)

set_option maxHeartbeats 1200000 in
theorem eighth (u v : ℂ) (hn : ‖u‖ = 1) (h : u*v = 1) :
    ‖defect u v‖ ≤ 560*‖u-1‖^8 := by
  let P := 5*u^6+40*u^5+131*u^4+208*u^3+131*u^2+40*u+5
  have e : u^7*defect u v = P*(u-1)^8 := by
    unfold defect P
    linear_combination (-1225*u^6 + 245*u^4*((u*v)^2+u*v+1)
      -49*u^2*((u*v)^4+(u*v)^3+(u*v)^2+u*v+1)
      +5*((u*v)^6+(u*v)^5+(u*v)^4+(u*v)^3+(u*v)^2+u*v+1))*h
  have b : ‖P‖ ≤ 560 := by
    unfold P
    apply (norm_add_le _ _).trans
    iterate 5
      apply (add_le_add_left (norm_add_le _ _) _).trans
      rw [add_assoc]
    simp only [norm_mul,norm_pow,hn]
    norm_num
  have g := congrArg norm e
  simp only [norm_mul,norm_pow,hn,one_pow,one_mul] at g
  rw [g]
  exact mul_le_mul_of_nonneg_right b (by positivity)

theorem filter_error (S : Finset ℕ) (c : ℕ → ℂ) (t h : ℝ) (x : ℕ → ℝ) :
    ‖∑ n ∈ S, c n * osc t (x n) * defect (osc h (x n)) (osc (-h) (x n))‖ ≤
      560*|h|^8 * ∑ n ∈ S, ‖c n‖ * |x n|^8 := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hu (s : ℝ) : ‖osc s (x i)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hv : osc h (x i)*osc (-h) (x i) = 1 := by
    unfold osc
    rw [← Complex.exp_add]
    push_cast
    ring_nf
    simp
  have g := drift h 0 (x i)
  simp [osc] at g
  rw [norm_mul,norm_mul,hu,mul_one]
  refine (mul_le_mul_of_nonneg_left (eighth _ _ (hu h) hv) (norm_nonneg _)).trans ?_
  have d : ‖osc h (x i)-1‖ ≤ |h| * |x i| := by simpa [osc] using g
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) d 8) (by norm_num : (0:ℝ) ≤ 560)) (norm_nonneg (c i))).trans ?_
  apply le_of_eq
  ring
#print axioms eighth
#print axioms filter_error
end Folded

namespace Folded
theorem translate (t h x : ℝ) (j : ℕ) :
    osc t x * osc h x ^ j = osc (t+j*h) x := by
  unfold osc
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def pair (F : ℝ → ℂ) (t h : ℝ) (j : ℕ) :=
  F (t+j*h)+F (t+j*(-h))

theorem interpolation (S : Finset ℕ) (c : ℕ → ℂ) (t h : ℝ) (x : ℕ → ℝ) :
    let F := response S c x
    ‖2048*F t - 1225*pair F t h 1 + 245*pair F t h 3 -
      49*pair F t h 5 + 5*pair F t h 7‖ ≤
      560*|h|^8 * ∑ n ∈ S, ‖c n‖ * |x n|^8 := by
  intro F
  have p (j : ℕ) : pair F t h j =
      ∑ i ∈ S, c i * osc t (x i) * (osc h (x i)^j + osc (-h) (x i)^j) := by
    unfold pair F response
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add,mul_assoc,mul_assoc (c i) (osc t (x i)) _,translate,translate]
  rw [p,p,p,p]
  apply le_trans _ (filter_error S c t h x)
  apply le_of_eq
  congr 1
  unfold F response
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold defect
  ring
#print axioms interpolation
#print axioms residual
end Folded
