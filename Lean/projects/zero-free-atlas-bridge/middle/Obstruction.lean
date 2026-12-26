import Band
import Count
namespace PrimitiveAtlas
open Finset DirichletCharacter Ratioque.CrystalBridge

theorem saturation (X B : ℕ) :
    ∃ q > B, ∃ _ : NeZero q, ∃ χ : DirichletCharacter ℂ q,
      q.Prime ∧ χ.IsPrimitive ∧ χ ≠ 1 ∧
      twistedV χ (X : ℝ) = ((live X).card : ℂ) := by
  classical
  obtain ⟨q,hq,hz,χ,hpr,hp,hne,hχ⟩ := align X B
  refine ⟨q,hq,hz,χ,hpr,hp,hne,?_⟩
  unfold twistedV
  have hf := Nat.floor_div_natCast (a := (X : ℝ)) (n := 2)
  norm_num at hf
  rw [Nat.floor_natCast,hf]
  change ∑ n ∈ band X, twistedCoeff χ n = _
  calc
    _ = ∑ n ∈ band X, if Squarefree n then (1 : ℂ) else 0 := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨h,c⟩ := mem_filter.mp hn
      exact aligned_coeff χ hχ n (mem_Ioc.mp h).2 c
    _ = _ := by rw [← sum_filter]; simp [live]

theorem linear (m B : ℕ) :
    ∃ q > B, ∃ _ : NeZero q, ∃ χ : DirichletCharacter ℂ q,
      q.Prime ∧ χ.IsPrimitive ∧ χ ≠ 1 ∧
      (12*m : ℝ)/24 ≤ ‖twistedV χ (12*m : ℝ)‖ := by
  obtain ⟨q,hq,hz,χ,hpr,hp,hne,he⟩ := saturation (12*m) B
  refine ⟨q,hq,hz,χ,hpr,hp,hne,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  rw [he,Complex.norm_natCast]
  exact density m
#print axioms linear
end PrimitiveAtlas
