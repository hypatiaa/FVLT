import Localization
import EqualBudget

namespace AtlasLog.Huxley
open Finset
noncomputable section

theorem weight_nonneg {T : ℝ} : 0 ≤ logWeight T := by
  unfold logWeight
  have h : (1:ℝ) ≤ ((⌊2*T⌋₊+1:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  linarith [Real.log_nonneg h]

/-- The true frequencies enter via their Gram matrix. K is its entrywise magnitude. -/
theorem count_from_kernel (s : Finset ℝ) (N T U G C : ℝ) (K : ℝ → ℝ → ℝ)
    (hn : 0<N) (ht : 0≤T) (hu : 0<U) (hg : 1≤G) (hc : 1≤C)
    (sep : separated s) (box : ∀ t ∈ s, |t|≤T)
    (gram : ∀ f ⊆ s, ((f.card:ℝ)*U)^2 ≤ G*∑ x ∈ f, ∑ y ∈ f, K x y)
    (near : ∀ x ∈ s, ∀ y ∈ s, |x-y|≤N/2 → K x y ≤ C*(N/(1+|x-y|)))
    (kernel : ∀ x ∈ s, ∀ y ∈ s, K x y ≤ C*(N/(1+|x-y|)+Real.sqrt |x-y|)) :
    (s.card:ℝ) ≤ 16*(C*G)^3*logWeight T * EqualBudget.tail N T U := by
  classical
  let A := C*G
  have ha : 1≤A := one_le_mul_of_one_le_of_one_le hc hg
  have ap := zero_lt_one.trans_le ha
  have cp := zero_lt_one.trans_le hc
  have gp := zero_lt_one.trans_le hg
  let H := logWeight T
  have hh : 0≤H := weight_nonneg
  have loc (f : Finset ℝ) (fs : f ⊆ s) (b : ℝ) (_hb : 0≤b)
      (ker : ∀ x ∈ f, ∀ y ∈ f, K x y ≤ C*(N/(1+|x-y|)+b)) :
      (f.card:ℝ)*U^2 ≤ A*(N*H+(f.card:ℝ)*b) := by
    have row (x : ℝ) (hx : x ∈ f) : ∑ y ∈ f, K x y ≤ C*(N*H+(f.card:ℝ)*b) := by
      have harmonic := reciprocal_row f x T (fun a h b h' ne => sep a (fs h) b (fs h') ne)
        (fun y hy => (abs_sub x y).trans (by linarith [box x (fs hx), box y (fs hy)]))
      calc _ ≤ ∑ y ∈ f, C*(N*(1/(1+|x-y|))+b) := by
             apply sum_le_sum; intro y hy; simpa [div_eq_mul_inv] using ker x hx y hy
           _ = C*(N*(∑ y ∈ f, 1/(1+|x-y|))+(f.card:ℝ)*b) := by
             rw [←mul_sum, sum_add_distrib, ←mul_sum]; simp
           _ ≤ _ := by gcongr
    have g := (gram f fs).trans (mul_le_mul_of_nonneg_left (sum_le_sum row) gp.le)
    simp only [sum_const, nsmul_eq_mul] at g
    by_cases h : f.card=0
    · simp [h]; positivity
    · have pos : 0 < (f.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      apply (mul_le_mul_iff_right₀ pos).mp
      calc (f.card:ℝ)*((f.card:ℝ)*U^2) = ((f.card:ℝ)*U)^2 := by ring
           _ ≤ _ := g
           _ = _ := by dsimp [A]; ring
  let D := (U^2/(2*A))^2
  have dp : 0<D := by dsimp [D]; positivity
  have sr : Real.sqrt D = U^2/(2*A) := Real.sqrt_sq (by positivity)
  have ordinary : (s.card:ℝ) ≤ (1+2*T/(N/2))*(A*N*H/U^2) := by
    apply partition_count _ _ _ _ ht (by positivity) (by positivity) box
    intro f fs diam
    have h := loc f fs 0 le_rfl (fun x hx y hy => by
      simpa using near x (fs hx) y (fs hy) (diam x hx y hy))
    apply (le_div_iff₀ (sq_pos_of_pos hu)).2
    simpa [mul_assoc] using h
  have sixth : (s.card:ℝ) ≤ (1+2*T/D)*(2*A*N*H/U^2) := by
    apply partition_count _ _ _ _ ht dp (by positivity) box
    intro f fs diam
    have h := loc f fs (Real.sqrt D) (Real.sqrt_nonneg _) (fun x hx y hy =>
      (kernel x (fs hx) y (fs hy)).trans (by gcongr; exact diam x hx y hy))
    rw [sr] at h
    have id : A*(N*H+(f.card:ℝ)*(U^2/(2*A))) = A*N*H+(f.card:ℝ)*U^2/2 := by
      field_simp
    rw [id] at h
    apply (le_div_iff₀ (sq_pos_of_pos hu)).2; linarith
  have pow3 : A ≤ A^3 := by
    simpa using (pow_le_pow_right₀ ha (by decide : 1 ≤ 3))
  let B := 16*A^3*H
  have b2 : 2*A*H ≤ B := by dsimp [B]; gcongr; linarith
  have b4 : 4*A*H ≤ B := by dsimp [B]; gcongr; linarith
  have b1 : A*H ≤ B := by dsimp [B]; gcongr; linarith
  change (s.card:ℝ) ≤ B*(N/U^2+T*min (1/U^2) (N/U^6))
  rcases le_total (1/U^2) (N/U^6) with less | less
  · rw [min_eq_left less, mul_add]
    apply ordinary.trans
    calc _ = (A*H)*(N/U^2)+(4*A*H)*(T*(1/U^2)) := by field_simp; ring
         _ ≤ _ := by gcongr
  · rw [min_eq_right less, mul_add]
    apply sixth.trans
    calc _ = (2*A*H)*(N/U^2)+B*(T*(N/U^6)) := by dsimp [D,B]; field_simp; ring
         _ ≤ _ := by gcongr

end
end AtlasLog.Huxley
