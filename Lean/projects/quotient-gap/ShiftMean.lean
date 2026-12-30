import CutFlow

namespace ShiftMean

theorem low (m : ℕ) (p f : ℕ → ℝ) (U : ℝ)
    (hf : ∀ i < m, (f i)^2 ≤ U) :
    (∑ i ∈ Finset.range m, (p i*f i)^2) ≤
      U * ∑ i ∈ Finset.range m, (p i)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_pow, mul_comm U]
  exact mul_le_mul_of_nonneg_left (hf i (Finset.mem_range.mp hi)) (sq_nonneg _)

theorem energy (m : ℕ) (p f : ℕ → ℝ) (U V E T : ℝ)
    (hu : 0 ≤ U) (hf : ∀ i < m, (f i)^2 ≤ U)
    (hp : (∑ i ∈ Finset.range m, (p i)^2) ≤ V)
    (he : E ≤ (∑ i ∈ Finset.range m, (p i*f i)^2) + T) :
    E ≤ U*V + T := by
  exact he.trans (add_le_add_left ((low m p f U hf).trans
    (mul_le_mul_of_nonneg_left hp hu)) T)

theorem halve (x y : ℝ) :
    ((x+y)/2)^2 + ((x-y)/2)^2 = (x^2+y^2)/2 := by
  ring

theorem tower (m : ℕ) (e d : ℕ → ℝ)
    (h : ∀ i < m, e (i+1) + d i = e i) :
    e m + (∑ i ∈ Finset.range m, d i) = e 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem transfer (m : ℕ) (e d : ℕ → ℝ) (U V T a mass : ℝ)
    (h : ∀ i < m, e (i+1) + d i = e i) (hm : 0 ≤ e m)
    (he : e 0 ≤ U*V + T)
    (hb : mass*a^2 ≤ ∑ i ∈ Finset.range m, d i) :
    mass*a^2 ≤ U*V + T := by
  linarith [tower m e d h]

theorem maximal (S E I : ℝ) (hs : 0 ≤ S) (he : 0 ≤ E)
    (hl : S ≤ 2*I) (hc : I^2 ≤ S*E) : S ≤ 4*E := by
  by_contra! h
  have hi : 0 ≤ I := by linarith
  have h1 := mul_self_le_mul_self hs hl
  have h2 := mul_pos (show 0 < S by linarith) (sub_pos.mpr h)
  nlinarith

end ShiftMean
#print axioms ShiftMean.low
#print axioms ShiftMean.energy
#print axioms ShiftMean.halve
#print axioms ShiftMean.tower
#print axioms ShiftMean.transfer
#print axioms ShiftMean.maximal
