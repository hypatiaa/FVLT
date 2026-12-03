import DualCRT

namespace FVLT.DualCRT
noncomputable section
open Finset DualFock
variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Sum of two signals pulled back from the separate CRT coordinates. -/
def additiveSignal (h : m.Coprime n) (f : ZMod m → ℂ) (g : ZMod n → ℂ) (t : ZMod (m*n)) :=
  f (ZMod.chineseRemainder h t).1 + g (ZMod.chineseRemainder h t).2

private lemma dft_one_off_zero {d : ℕ} [NeZero d] {k : ZMod d} (hk : k≠0) :
    ZMod.dft (fun _ : ZMod d => (1:ℂ)) k = 0 := by
  simp only [ZMod.dft_apply,smul_eq_mul,mul_one]
  simpa only [AddChar.mulShift_apply,neg_mul,mul_comm k] using
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d (neg_ne_zero.mpr hk))

/-- The Fourier transform of an additive pullback is supported on the two dual axes. -/
theorem dft_additive_off_axes (h : m.Coprime n) (f : ZMod m → ℂ) (g : ZMod n → ℂ)
    {i : ZMod m} {j : ZMod n} (hi : i≠0) (hj : j≠0) :
    ZMod.dft (additiveSignal h f g) (dualBin i j) = 0 := by
  have decomp : additiveSignal h f g =
      productSignal h f (fun _ => 1) + productSignal h (fun _ => 1) g := by
    funext t
    simp [additiveSignal,productSignal]
  rw [decomp,map_add,Pi.add_apply,dft_product,dft_product,dft_one_off_zero hi,
    dft_one_off_zero hj,mul_zero,zero_mul,add_zero]

private lemma primitive_ne_zero {d : ℕ} [NeZero d] (hd : 1<d) {k : ZMod d}
    (hk : k.val.Coprime d) : k≠0 := by
  rintro rfl
  simp at hk
  omega

/-- When each local period exceeds one, every primitive global amplitude vanishes. -/
theorem dft_additive_primitive (h : m.Coprime n) (hm : 1<m) (hn : 1<n)
    (f : ZMod m → ℂ) (g : ZMod n → ℂ) (k : ZMod (m*n)) (hk : k ∈ primitive (m*n)) :
    ZMod.dft (additiveSignal h f g) k = 0 := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (dualEquiv h).surjective k
  rw [dualEquiv_apply] at hk ⊢
  have ij := (primitive_dualBin h i j).mp (mem_filter.mp hk).2
  exact dft_additive_off_axes h f g (primitive_ne_zero hm ij.1) (primitive_ne_zero hn ij.2)

theorem topProjection_additive (h : m.Coprime n) (hm : 1<m) (hn : 1<n)
    (f : ZMod m → ℂ) (g : ZMod n → ℂ) : topProjection (additiveSignal h f g) = 0 := by
  unfold topProjection projection
  have mask : (fun k : ZMod (m*n) => if k∈primitive (m*n) then
      ZMod.dft (additiveSignal h f g) k else 0) = 0 := by
    funext k
    split_ifs with hk
    · exact dft_additive_primitive h hm hn f g k hk
    · rfl
  rw [mask,map_zero]

theorem fullEnergy_additive (h : m.Coprime n) (hm : 1<m) (hn : 1<n)
    (f : ZMod m → ℂ) (g : ZMod n → ℂ) : fullEnergy (additiveSignal h f g) = 0 := by
  simp [fullEnergy,topProjection_additive h hm hn]

end
end FVLT.DualCRT
