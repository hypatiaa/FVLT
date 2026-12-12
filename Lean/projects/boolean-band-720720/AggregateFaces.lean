import ClippedFaces
import SquarefreeBandClip

namespace FVLT.ClippedFaces720720

open Finset FVLT.SquarefreeBandClip
local notation "μ" => ArithmeticFunction.moebius

/-- The actual coprime-six Möbius band. -/
def V (X : ℕ) : ℤ := ∑ n ∈ band X, μ n

/-- The face whose fixed 5-coordinate is absent. -/
def V5 (X : ℕ) : ℤ := ∑ n ∈ (band X).filter (fun n => n.Coprime 5), μ n

/-- The face whose fixed 5-coordinate is present. Squareful terms have
Möbius weight zero. -/
def faceFive (X : ℕ) : ℤ := ∑ n ∈ (band X).filter (fun n => 5 ∣ n), μ n

private theorem scale_five {X m : ℕ} :
    m * 5 ∈ band X ↔ m ∈ band (X/5) := by
  simp only [mem_band, Nat.coprime_mul_iff_left]
  constructor
  · rintro ⟨a,b,c,_⟩
    exact ⟨by omega, by omega, c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨by omega, by omega, c, by decide⟩

private theorem primeFive : Nat.Prime 5 := by decide

theorem V_eq_two_faces (X : ℕ) : V X = V5 X + faceFive X := by
  unfold V V5 faceFive
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  have hc : n.Coprime 5 ↔ ¬ 5 ∣ n := Nat.coprime_comm.trans primeFive.coprime_iff_not_dvd
  by_cases h : 5 ∣ n <;> simp [hc,h]

/-- Remove the marked factor 5, with sign and the two endpoints of the
window preserved. -/
theorem faceFive_eq (X : ℕ) : faceFive X = -V5 (X/5) := by
  classical
  let s := (band (X/5)).filter (fun n => n.Coprime 5)
  let t := (band X).filter (fun n => 5 ∣ n)
  have hfilter (a : Finset ℕ) :
      ∑ n ∈ a.filter Squarefree, μ n = ∑ n ∈ a, μ n :=
    sum_filter_of_ne fun n _ hn => by
      by_contra h
      exact hn (ArithmeticFunction.moebius_eq_zero_of_not_squarefree h)
  change (∑ n ∈ t, μ n) = -(∑ n ∈ s, μ n)
  rw [← hfilter t, ← hfilter s, ← sum_neg_distrib]
  symm
  refine sum_bij' (fun m _ => m*5) (fun n _ => n/5) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨⟨hb,hc⟩,hs⟩ := (mem_filter.mp hm).imp_left mem_filter.mp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨scale_five.mpr hb,dvd_mul_left _ _⟩,
      Nat.squarefree_mul_iff.mpr ⟨hc,hs,primeFive.squarefree⟩⟩
  · intro n hn
    obtain ⟨⟨hb,hd⟩,hs⟩ := (mem_filter.mp hn).imp_left mem_filter.mp
    have hdiv : n/5*5 = n := Nat.div_mul_cancel hd
    have hs' : Squarefree (n/5*5) := by rwa [hdiv]
    obtain ⟨hc,hs'',_⟩ := Nat.squarefree_mul_iff.mp hs'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨scale_five.mp (by rwa [hdiv]),hc⟩,hs''⟩
  · intro m _
    omega
  · intro n hn
    exact Nat.div_mul_cancel (mem_filter.mp (mem_filter.mp hn).1).2
  · intro m hm
    have hc : m.Coprime 5 := (mem_filter.mp (mem_filter.mp hm).1).2
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime primeFive, mul_neg_one]

theorem V_eq_V5_sub (X : ℕ) : V X = V5 X - V5 (X/5) := by
  rw [V_eq_two_faces X, faceFive_eq, sub_eq_add_neg]

/-- The absolute budget after aggregating across cores comes from the two
remaining faces. The first is the 5-free sum, and the other is its dilation. -/
theorem cube_budget_eq (X : ℕ) :
    |V5 X| + |faceFive X| = |V5 X| + |V5 (X/5)| := by
  rw [faceFive_eq, abs_neg]

theorem abs_V_le_cube_budget (X : ℕ) :
    |V X| ≤ |V5 X| + |V5 (X/5)| := by
  rw [V_eq_V5_sub]
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (V5 X) (0 : ℤ) (V5 (X/5))

/-- Square-root scale with an exponent loss. -/
noncomputable def scale (ε : ℝ) (X : ℕ) : ℝ := Real.sqrt (X : ℝ) * (X : ℝ)^ε

private theorem scale_div_five_le_half {ε : ℝ} (hε : 0 ≤ ε) (X : ℕ) :
    scale ε (X/5) ≤ scale ε X / 2 := by
  have h : 4 * (X/5) ≤ X := by omega
  have hr : 4 * ((X/5 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h
  have hs := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hs
  have hp : ((X/5 : ℕ) : ℝ)^ε ≤ (X : ℝ)^ε :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_le_self X 5) hε
  unfold scale
  have hb : Real.sqrt ((X/5 : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ)/2 := by linarith
  have hm := mul_le_mul hb hp (by positivity) (by positivity)
  linarith only [hm]

private theorem V5_le_of_V_le {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hV : ∀ X : ℕ, (|V X| : ℝ) ≤ C * scale ε X) (X : ℕ) :
    (|V5 X| : ℝ) ≤ 2*C*scale ε X := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hX : X = 0
    · subst X
      have he : band 0 = ∅ := by
        ext n
        apply iff_of_false ?_ (by simp)
        intro hn
        obtain ⟨h₁,h₂,_⟩ := mem_band.mp hn
        omega
      simp [V5, he, scale]
    have hsmall : X/5 < X := by omega
    have hdiv := (ih _ hsmall).trans (mul_le_mul_of_nonneg_left
      (scale_div_five_le_half hε X) (by positivity : 0 ≤ 2*C))
    have heq := V_eq_V5_sub X
    have heq' : V5 X = V X + V5 (X/5) := by omega
    have habs : (|V5 X| : ℝ) ≤ (|V X| : ℝ) + (|V5 (X/5)| : ℝ) := by
      exact_mod_cast (show |V5 X| ≤ |V X| + |V5 (X/5)| by
        simpa only [← heq'] using abs_add_le (V X) (V5 (X/5)))
    linarith only [habs, hV X, hdiv]

def UniformSquareRoot (s : ℕ → ℤ) : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, (|s X| : ℝ) ≤ C * scale ε X

theorem scale_eq_power (ε : ℝ) {X : ℕ} (hX : 0 < X) :
    scale ε X = (X : ℝ)^((1/2 : ℝ) + ε) := by
  rw [scale, Real.sqrt_eq_rpow, Real.rpow_add (by exact_mod_cast hX)]

def cubeBudget (X : ℕ) : ℤ := |V5 X| + |faceFive X|

private theorem cubeBudget_nonneg (X : ℕ) : 0 ≤ (cubeBudget X : ℝ) := by
  exact_mod_cast (add_nonneg (abs_nonneg (V5 X)) (abs_nonneg (faceFive X)))

/-- The cube budget has a uniform square-root-with-loss bound precisely
when the full band does. The geometric dilation costs at most a factor 3. -/
theorem uniform_cube_iff_band : UniformSquareRoot cubeBudget ↔ UniformSquareRoot V := by
  constructor
  · intro h ε hε
    obtain ⟨C,hC,hb⟩ := h ε hε
    refine ⟨C,hC,?_⟩
    intro X
    have hle : (|V X| : ℝ) ≤ (|cubeBudget X| : ℝ) := by
      rw [abs_of_nonneg (cubeBudget_nonneg X), cubeBudget, cube_budget_eq]
      exact_mod_cast abs_V_le_cube_budget X
    exact hle.trans (hb X)
  · intro h ε hε
    obtain ⟨C,hC,hV⟩ := h ε hε
    refine ⟨3*C,by positivity,?_⟩
    intro X
    rw [abs_of_nonneg (cubeBudget_nonneg X), cubeBudget, cube_budget_eq]
    push_cast
    have h₁ := V5_le_of_V_le hε.le hC hV X
    have h₂ := (V5_le_of_V_le hε.le hC hV (X/5)).trans (mul_le_mul_of_nonneg_left
      (scale_div_five_le_half hε.le X) (by positivity : 0 ≤ 2*C))
    linarith only [h₁,h₂]

#print axioms faceFive_eq
#print axioms V_eq_V5_sub
#print axioms cube_budget_eq
#print axioms abs_V_le_cube_budget
#print axioms uniform_cube_iff_band

end FVLT.ClippedFaces720720
