import Mathlib
noncomputable section
open Filter
namespace SignedEdges

def box (l h x : ℝ) : ℝ := if l < x ∧ x ≤ h then 1 else 0
def tri (l p x y : ℝ) : ℝ := if l < x ∧ l < y ∧ x*y ≤ p then 1 else 0
def strip (n h x y : ℝ) : ℝ :=
  box n h x * box n h y * (1 + if 3*n^2/2 < x*y ∧ x*y ≤ 2*n^2 then 1 else 0)

theorem splitPair (n h r x y : ℝ) (hn : 0 < n) (hh : 3*n/2 ≤ h)
    (hr : n ≤ r) (he : r*h = 2*n^2) :
    strip n h x y = 2 * box n h x * box n h y - box r h x * box r h y +
      tri r (2*n^2) x y - tri n (3*n^2/2) x y := by
  have low : ∀ u v : ℝ, n < u → n < v → u*v ≤ 3*n^2/2 → u ≤ h := by
    intro u v hu hv hp
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left hv (show 0 < u by linarith),
      mul_lt_mul_of_pos_right h hn, mul_le_mul_of_nonneg_right hh hn.le]
  have high : ∀ u v : ℝ, r < u → r < v → u*v ≤ 2*n^2 → u ≤ h := by
    intro u v hu hv hp
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left hv (show 0 < u by linarith),
      mul_lt_mul_of_pos_right h (show 0 < r by linarith)]
  have up : ∀ u v : ℝ, v ≤ h → n < v → 2*n^2 < u*v → r < u := by
    intro u v hv hv' hp
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ v by linarith),
      mul_le_mul_of_nonneg_left hv (show 0 ≤ r by linarith)]
  have l1 := low x y
  have l2 := low y x
  have h1 := high x y
  have h2 := high y x
  have a1 := up x y
  have a2 := up y x
  rw [mul_comm y x] at l2 h2 a2
  have hp : 3*n^2/2 ≤ 2*n^2 := by nlinarith
  have rx : r < x → n < x := lt_of_le_of_lt hr
  have ry : r < y → n < y := lt_of_le_of_lt hr
  unfold strip box tri
  split_ifs <;> first | norm_num; done | grind

def mass (s : Finset ℕ) (f : ℕ → ℝ) (k : ℝ → ℝ → ℝ) :=
  ∑ x ∈ s, ∑ y ∈ s, f x * f y * k x y
def band (s : Finset ℕ) (f : ℕ → ℝ) (l h : ℝ) :=
  ∑ x ∈ s, f x * box l h x

theorem triangles (s : Finset ℕ) (f : ℕ → ℝ) (n h r : ℝ)
    (hn : 0 < n) (hh : 3*n/2 ≤ h) (hr : n ≤ r) (he : r*h = 2*n^2) :
    mass s f (strip n h) = 2 * band s f n h ^ 2 - band s f r h ^ 2 +
    mass s f (tri r (2*n^2)) - mass s f (tri n (3*n^2/2)) := by
  unfold mass band
  simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [splitPair n h r x y hn hh hr he]
  ring_nf

theorem leading (u v p : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖p‖ / 2 ≤ ‖2 * u * p - (3/2 : ℂ) * v * p‖ := by
  have h := norm_sub_norm_le (2 * u * p) ((3/2 : ℂ) * v * p)
  norm_num [norm_mul, norm_div, hu, hv] at h
  linarith

/-- Lower envelope and reconstruction error are separate analytic inputs. -/
theorem incompatible (S W : ℕ → ℂ) (L B : ℕ → ℝ) (d C : ℝ)
    (gap : Tendsto (fun j => d * L j - C * B j) atTop atTop)
    (witness : ∀ᶠ j in atTop, Real.exp (-C * B j) ≤ ‖W j‖)
    (err : ∀ᶠ j in atTop, ‖W j - S j‖ ≤ Real.exp (-C * B j) / 2) :
    ¬ (∀ᶠ j in atTop, ‖S j‖ ≤ Real.exp (-d * L j)) := by
  intro save
  obtain ⟨j, hw, he, hs, hg⟩ := (witness.and (err.and (save.and
    (gap.eventually (eventually_gt_atTop (Real.log 2)))))).exists
  have h : 2 * Real.exp (-d * L j) < Real.exp (-C * B j) := by
    calc
      _ = Real.exp (Real.log 2 + -d * L j) := by rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      _ < _ := Real.exp_lt_exp.mpr (by linarith)
  linarith [norm_sub_norm_le (W j) (S j)]

theorem recombine {ι : Type} (s : Finset ι) (w z : ι → ℂ) (P : ℂ → ℂ)
    (E : ℝ) (h : ∀ i ∈ s, ‖1 - P (z i)‖ ≤ E) :
    ‖(∑ i ∈ s, w i) - ∑ i ∈ s, w i * P (z i)‖ ≤ (∑ i ∈ s, ‖w i‖) * E := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hh := mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg (w i))
  rw [← norm_mul, mul_sub, mul_one] at hh
  exact hh

def width (ρ : ℂ) : ℝ :=
  (1 - ρ.re) * (Real.log ρ.im) ^ ((2:ℝ)/3) *
    (Real.log (Real.log ρ.im)) ^ ((1:ℝ)/3)

def near (C : ℝ) : Prop :=
  ∀ H : ℝ, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ H < ρ.im ∧ width ρ ≤ C

/-- The missing contour and profile argument, stated for normalized W. -/
def spectralInput (W : ℕ → ℂ) : Prop :=
  ∀ C : ℝ, near C → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ (n : ℕ) in atTop, Real.exp (-ε * Real.log n) ≤ ‖W n‖

/-- No assertion that spectralInput or the saving holds. -/
theorem zeroFree (W S : ℕ → ℂ) (d : ℝ) (hd : 0 < d)
    (analytic : spectralInput W)
    (err : ∀ᶠ n in atTop, ‖W n - S n‖ ≤ Real.exp (-d * Real.log n))
    (save : ∀ᶠ n in atTop, ‖S n‖ ≤ Real.exp (-d * Real.log n)) :
    ∀ C : ℝ, ∃ H : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → H < ρ.im → C < width ρ := by
  intro C
  by_contra! hn
  have hnear : near C := by
    intro H
    obtain ⟨ρ, hz, hh, hw⟩ := hn H
    exact ⟨ρ, hz, hh, hw⟩
  have grow : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hw, he, hs, hl⟩ := ((analytic C hnear (d/2) (by positivity)).and_eventually
    (err.and (save.and (grow.eventually (eventually_gt_atTop (Real.log 2 / (d/2))))))).exists
  have hl' := (div_lt_iff₀ (by positivity : 0 < d/2)).mp hl
  have small : 2 * Real.exp (-d * Real.log n) < Real.exp (-(d/2) * Real.log n) := by
    calc
      _ = Real.exp (Real.log 2 + -d * Real.log n) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
      _ < _ := Real.exp_lt_exp.mpr (by linarith)
  linarith [norm_sub_norm_le (W n) (S n)]

#print axioms recombine
#print axioms zeroFree
#print axioms splitPair
#print axioms triangles
#print axioms leading
#print axioms incompatible
end SignedEdges
