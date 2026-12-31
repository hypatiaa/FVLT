import AdaptiveLanes
open PrimeLanes AdaptiveLanes
noncomputable section
namespace FockResidual

def energy (a : ℂ) : ℝ := ‖a‖ ^ 2
def tri (a b c : ℂ) := energy (a-b) + energy (b-c) + energy (c-a)
def dc (a b c d e f : ℂ) := energy (a+b+c+d+e+f)
def q2 (a b c d e f : ℂ) := energy (a-b+c-d+e-f)
def q3 (a b c d e f : ℂ) := tri (a+d) (b+e) (c+f)
def q6 (a b c d e f : ℂ) := tri (a-d) (e-b) (c-f)
def total (a b c d e f : ℂ) :=
  6*(energy a + energy b + energy c + energy d + energy e + energy f)

theorem tri_nonneg (a b c : ℂ) : 0 ≤ tri a b c := by
  unfold tri energy
  positivity

theorem triple (a b c : ℂ) :
    energy (a+b+c) + tri a b c = 3*(energy a + energy b + energy c) := by
  simp only [tri,energy,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

theorem six (a b c d e f : ℂ) :
    dc a b c d e f + q2 a b c d e f + q3 a b c d e f + q6 a b c d e f =
    total a b c d e f := by
  simp only [dc,q2,q3,q6,tri,total,energy,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

theorem partialBound (a b c d e f : ℂ) (T : ℝ) (h : dc a b c d e f ≤ T) :
    dc a b c d e f ≤ min T (total a b c d e f - q2 a b c d e f - q3 a b c d e f) := by
  have n : 0 ≤ q6 a b c d e f := tri_nonneg _ _ _
  exact le_min h (by linarith [six a b c d e f])

theorem two (a b : ℂ) (A B : ℝ) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    energy (a+b) ≤ (A+B)^2 - max 0 (energy (a-b) - (A-B)^2) := by
  have e : energy (a+b) + energy (a-b) = 2*(energy a + energy b) := by
    simp only [energy,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  have u : energy (a+b) ≤ (A+B)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le a b).trans (add_le_add ha hb)) 2
  have v : energy a ≤ A^2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have w : energy b ≤ B^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [le_sub_comm]
  exact max_le (by linarith) (by linarith)

theorem combined (S : Finset ℕ) (z : ℕ → ℂ) (q : ℕ) (ps : List ℕ)
    (m : ℕ) (hm : 0 < m) (he : q * ps.prod = m)
    (U : ℕ → ℝ) (h : ∀ r ∈ Finset.range m, ‖cell S z m r‖^2 ≤ U r) :
    level S (cross z) q ≤ cost S (cross z) q ps + ∑ r ∈ Finset.range m, U r := by
  have a := (le_max_left _ _).trans (upper S (cross z) ps q)
  rw [he,squares S z m hm] at a
  exact (sub_le_iff_le_add.mp a).trans (add_le_add le_rfl (Finset.sum_le_sum h))

#print axioms six
#print axioms partialBound
#print axioms two
#print axioms combined
end FockResidual

namespace FockResidual
noncomputable section

theorem q6_coordinates (u v w : ℝ) :
    tri (u : ℂ) (v : ℂ) (w : ℂ) =
    36 * (2 * (((2*u-v-w)/12)^2 + 3*((w-v)/12)^2)) := by
  simp only [tri,energy,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem group_triangle (x : ℕ → ℂ) (k : ℕ) :
    energy (∑ j ∈ Finset.range k, x j) ≤ (∑ j ∈ Finset.range k, ‖x j‖)^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2

theorem compressed (a b c d e f : ℂ) (T : ℝ) (h : dc a b c d e f ≤ T) :
    dc a b c d e f ≤ min T (3*(energy (a+d)+energy (b+e)+energy (c+f))) := by
  have eq : dc a b c d e f = energy ((a+d)+(b+e)+(c+f)) := by
    unfold dc
    congr 1
    ring
  exact le_min h (by rw [eq]; linarith [triple (a+d) (b+e) (c+f),tri_nonneg (a+d) (b+e) (c+f)])
#print axioms q6_coordinates
#print axioms group_triangle
#print axioms compressed
#print axioms triple
end
end FockResidual

namespace FockResidual
noncomputable section
def best (a b c d e f : ℂ) (A B G : ℝ) :=
  min G (min ((‖a+c+e‖ + ‖b+d+f‖)^2)
   (min ((‖a+d‖ + ‖b+e‖ + ‖c+f‖)^2)
    (min ((A+B)^2 - max 0 (q2 a b c d e f - (A-B)^2))
      (total a b c d e f - q2 a b c d e f - q3 a b c d e f))))

theorem best_valid (a b c d e f : ℂ) (A B G : ℝ)
    (ha : ‖a+c+e‖ ≤ A) (hb : ‖b+d+f‖ ≤ B) (hg : dc a b c d e f ≤ G) :
    dc a b c d e f ≤ best a b c d e f A B G := by
  have x : dc a b c d e f = energy ((a+c+e)+(b+d+f)) := by unfold dc; congr 1; ring
  have y : dc a b c d e f = energy ((a+d)+(b+e)+(c+f)) := by unfold dc; congr 1; ring
  have z : q2 a b c d e f = energy ((a+c+e)-(b+d+f)) := by unfold q2; congr 1; ring
  refine le_min hg (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
  · rw [x]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  · rw [y]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) 2
  · rw [x,z]
    exact two _ _ _ _ ha hb
  · exact (partialBound a b c d e f G hg).trans (min_le_right _ _)
#print axioms best_valid
end
end FockResidual
