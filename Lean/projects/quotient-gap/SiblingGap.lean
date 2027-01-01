import ParentMix
open Finset
namespace SiblingGap
variable {ι : Type*}

theorem excess (s : Finset ι) (c : ι → ℕ) (p : ℕ)
    (he : (p:ℝ) * (∑ i ∈ s, (c i:ℝ)) <
      ∑ i ∈ s, (c i:ℝ) * ((c i:ℝ)-1)) :
    ∃ i ∈ s, p+2 ≤ c i := by
  by_contra! h
  rw [mul_sum] at he
  apply (not_lt_of_ge (sum_le_sum ?_)) he
  intro i hi
  have e : (c i:ℝ) ≤ (p:ℝ)+1 := by
    exact_mod_cast (show c i ≤ p+1 by have := h i hi; omega)
  rw [mul_comm (p:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem cost (s : Finset ι) (c : ι → ℕ) (r L : ℝ)
    (hs : ∀ i ∈ s, 2*r*((c i:ℝ)-1) ≤ L) :
    2*r*(∑ i ∈ s, (c i:ℝ)*((c i:ℝ)-1)) ≤ L*(∑ i ∈ s, (c i:ℝ)) := by
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  nlinarith [mul_le_mul_of_nonneg_right (hs i hi) (show 0 ≤ (c i:ℝ) by positivity)]

theorem localBound (s : Finset ι) (c : ι → ℕ) (p : ℕ) (r L H G : ℝ)
    (hr : 0 < r) (hl : 0 ≤ L) (hu : L ≤ H) (hg : 0 ≤ G)
    (hb : (∑ i ∈ s, (c i:ℝ)) ≤ L)
    (hs : ∀ i ∈ s, 2*r*((c i:ℝ)-1) ≤ L)
    (gap : L ≤ G + (3/2)*r*((p:ℝ)+1)) :
    r * max ((∑ i ∈ s, (c i:ℝ)*((c i:ℝ)-1)) -
      (p:ℝ)*(∑ i ∈ s, (c i:ℝ))) 0 ≤ 2*H*G := by
  have hn := hl.trans hu
  rcases le_or_gt (∑ i ∈ s, (c i:ℝ)*((c i:ℝ)-1)) ((p:ℝ)*(∑ i ∈ s, (c i:ℝ))) with e|e
  · rw [max_eq_right (sub_nonpos.mpr e),mul_zero]; positivity
  obtain ⟨i,hi,hc⟩ := excess s c p e
  have hw : (p:ℝ)+2 ≤ (c i:ℝ) := by exact_mod_cast hc
  have g : L ≤ 4*G := by nlinarith [hs i hi]
  rw [max_eq_left (sub_nonneg.mpr e.le)]
  have z := mul_le_mul hu (hb.trans g) (by positivity) hn
  have b : 0 ≤ r*((p:ℝ)*(∑ i ∈ s, (c i:ℝ))) := by positivity
  linarith [cost s c r L hs]

theorem clipped (s : Finset ι) (c : ι → ℕ) (p : ℕ) (r L H G : ℝ)
    (hr : 0 < r) (hl : 0 ≤ L) (hu : L ≤ H) (hg : 0 ≤ G)
    (hb : (∑ i ∈ s, (c i:ℝ)) ≤ L)
    (hs : ∀ i ∈ s, 2*r*((c i:ℝ)-1) ≤ L)
    (gap : L ≤ G + (3/2)*r*((p:ℝ)+1)) :
    r * (∑ i ∈ s, max ((c i:ℝ)*((c i:ℝ)-1) - (p:ℝ)*c i) 0) ≤ 2*H*G := by
  classical
  let v := fun i => (c i:ℝ)*((c i:ℝ)-1) - (p:ℝ)*c i
  let t := s.filter (fun i => 0 < v i)
  have ht : t ⊆ s := filter_subset _ _
  have a : (∑ i ∈ s, max (v i) 0) = ∑ i ∈ t, v i := by
    unfold t
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · rename_i e; exact max_eq_left e.le
    · rename_i e; exact max_eq_right (le_of_not_gt e)
  have b := localBound t c p r L H G hr hl hu hg
    ((sum_le_sum_of_subset_of_nonneg ht (by intros; positivity)).trans hb)
    (fun i hi => hs i (ht hi)) gap
  change r * (∑ i ∈ s, max (v i) 0) ≤ _
  rw [a]
  unfold v
  rw [sum_sub_distrib,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hr.le).trans b

theorem combined (s : Finset ι) (d g : ι → ℝ) (r H T : ℝ)
    (hh : 0 ≤ H) (hl : ∀ i ∈ s, r * max (d i) 0 ≤ 2*H*g i)
    (hg : ∑ i ∈ s, g i ≤ T) :
    r*(∑ i ∈ s, max (d i) 0) ≤ 2*H*T := by
  rw [mul_sum]
  exact (sum_le_sum hl).trans (by rw [← mul_sum]; gcongr)

theorem exceptional (r L H G : ℝ) (p c : ℕ) (hr : 0 < r) (hh : 0 ≤ H)
    (hc : p+2 ≤ c) (hs : 2*r*((c:ℝ)-1) ≤ L)
    (gap : L ≤ G + (3/2)*r*((p:ℝ)+1)) : r*H ≤ 2*H*G := by
  have hw : (p:ℝ)+2 ≤ (c:ℝ) := by exact_mod_cast hc
  have e : r ≤ 2*G := by nlinarith [mul_nonneg hr.le (show 0 ≤ (p:ℝ) by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right e hh]

theorem reserved (P B U E A : ℝ) :
    (B-P+U)^2 = (E-A) + (P^2-(2*P*B-A)+(B^2-E)+2*(B-P)*U+U^2) := by ring

theorem split (P B U E : ℝ) :
    (B-P+U)^2 = (E-P*B) + (P^2-P*B+(B^2-E)+2*(B-P)*U+U^2) := by ring

#print axioms excess
#print axioms cost
#print axioms localBound
#print axioms combined
#print axioms clipped
#print axioms exceptional
#print axioms reserved
#print axioms split
end SiblingGap
