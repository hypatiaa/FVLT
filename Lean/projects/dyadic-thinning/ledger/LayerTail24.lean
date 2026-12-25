import Layers24
open Finset Disp23
namespace Disp24
theorem multiples (g X : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) (inj : Function.Injective f)
    (h : ∀ i ∈ s, 0 < f i ∧ f i ≤ X ∧ g ∣ f i) : s.card ≤ X/g := by
  have sub : s.image f ⊆ (Icc 1 (X/g)).image (fun k => g*k) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨a,b,c⟩ := h i hi
    have hg : 0 < g := Nat.pos_of_dvd_of_pos c a
    exact mem_image.mpr ⟨f i/g, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd a c) hg,
      Nat.div_le_div_right b⟩,Nat.mul_div_cancel' c⟩
  simpa [card_image_of_injective _ inj] using (card_le_card sub).trans card_image_le
theorem layerBound (X r g : ℕ) : |layer X r g| ≤ ((X/g:ℕ):ℤ) := by
  unfold layer
  rw [← sum_filter]
  let s := (range (X-X/2-r)).filter fun i => (X/2+1+i).gcd r = g
  have hc := multiples g X s (fun i => X/2+1+i) (by intro a b; simp) (by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have l := mem_range.mp a
    exact ⟨by omega,by omega,b ▸ Nat.gcd_dvd_left _ _⟩)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ s, (1:ℤ) := by
      apply sum_le_sum
      intro i _
      unfold band
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (unitC _)).trans (unitC _)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact Int.ofNat_le.mpr hc
theorem energyBound (X H g : ℕ) (hh : 0 < H) :
    energy X H g ≤ ((2*H/g:ℕ):ℤ) * ((X/g:ℕ):ℤ)^2 := by
  let s := (shifts H).filter fun r => g ∣ r
  have hc := multiples g (2*H) s id Function.injective_id (by
    intro r hr
    obtain ⟨a,b⟩ := mem_filter.mp hr
    have t := mem_Ico.mp (mem_filter.mp a).1
    exact ⟨hh.trans_le t.1,t.2.le,b⟩)
  unfold energy
  rw [← sum_subset (show s ⊆ shifts H from filter_subset _ _) (by
    intro r hr nr
    have nd : ¬ g ∣ r := fun h => nr (mem_filter.mpr ⟨hr,h⟩)
    have e : layer X r g = 0 := by
      apply sum_eq_zero
      intro i _
      have b : (X/2+1+i).gcd r ≠ g := by intro he; apply nd; rw [← he]; exact Nat.gcd_dvd_right _ _
      simp [b]
    rw [e]; norm_num)]
  calc
    _ ≤ ∑ _ ∈ s, ((X/g:ℕ):ℤ)^2 := by
      apply sum_le_sum
      intro r _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (layerBound X r g) _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
theorem tail (X H T : ℕ) (hh : 0 < H) (ht : 0 < T) (hb : T ≤ 2*H) :
    ∑ g ∈ Ioc T (2*H), (energy X H g : ℝ) ≤ 2*(H:ℝ)*X^2/T^2 := by
  calc
    _ ≤ ∑ g ∈ Ioc T (2*H), (2*(H:ℝ)*X^2/T)*(1/(g:ℝ)^2) := by
      apply sum_le_sum
      intro g hg
      have h := (mem_Ioc.mp hg).1
      have hp := ht.trans h
      have k (m : ℕ) : ((m/g:ℕ):ℝ) ≤ (m:ℝ)/g := by
        apply (le_div_iff₀ (by positivity : (0:ℝ)<g)).mpr
        exact_mod_cast Nat.div_mul_le_self m g
      have e := (Int.cast_le (R:=ℝ)).mpr (energyBound X H g hh)
      push_cast at e
      refine e.trans ?_
      have a := (k (2*H)).trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity : (0:ℝ)<T) (by exact_mod_cast h.le : (T:ℝ) ≤ g))
      refine (mul_le_mul a (pow_le_pow_left₀ (by positivity) (k X) 2) (sq_nonneg _) (by positivity)).trans ?_
      push_cast; exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      have z := (telescoping T _ ht hb).trans (sub_le_self _ (by positivity))
      exact (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*(H:ℝ)*X^2/T)).trans (by exact le_of_eq (by ring))
#print axioms multiples
#print axioms layerBound
#print axioms energyBound
#print axioms tail
end Disp24
