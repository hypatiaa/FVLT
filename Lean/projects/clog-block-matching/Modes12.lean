import PrincipalPrefix

namespace AtlasLog
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

/-- Rows 1 and 2 lift the real characters of conductors 3 and 4 by zero
off the units modulo 12. Row 3 is their product. -/
def modeWeight (k : Fin 4) (a : ZMod 12) : ℤ :=
  if a.val=1 then 1 else
  if a.val=5 then (if k=1 ∨ k=3 then -1 else 1) else
  if a.val=7 then (if k=2 ∨ k=3 then -1 else 1) else
  if a.val=11 then (if k=1 ∨ k=2 then -1 else 1) else 0

def mode (k : Fin 4) : Char12 where
  toFun a := (modeWeight k a : ℂ)
  map_one' := by exact_mod_cast (show ∀ j : Fin 4, modeWeight j 1=1 by decide) k
  map_mul' := by
    intro a b
    exact_mod_cast (show ∀ (j : Fin 4) (u v : ZMod 12), modeWeight j (u*v)=modeWeight j u*modeWeight j v by decide) k a b
  map_nonunit' := by
    intro a ha
    have h : ¬a.val.Coprime 12 := by
      intro hc; apply ha; simpa using (ZMod.isUnit_iff_coprime a.val 12).2 hc
    exact_mod_cast (show ∀ (j : Fin 4) (u : ZMod 12), ¬u.val.Coprime 12 → modeWeight j u=0 by decide) k a h

theorem mode_bijective : Function.Bijective mode := by
  classical
  have inj : Function.Injective mode := by
    intro i j eqv
    have h5 : (modeWeight i 5:ℂ) = modeWeight j 5 := congrArg (fun χ : Char12 => χ 5) eqv
    have h7 : (modeWeight i 7:ℂ) = modeWeight j 7 := congrArg (fun χ : Char12 => χ 7) eqv
    have H : ∀ i j : Fin 4, modeWeight i 5=modeWeight j 5 → modeWeight i 7=modeWeight j 7 → i=j := by decide
    exact H i j (by exact_mod_cast h5) (by exact_mod_cast h7)
  let e : Char12 ≃ Fin 4 := Fintype.equivOfCardEq (by simp [card_char12])
  have onto := (Finite.injective_iff_surjective (f:=e ∘ mode)).mp (e.injective.comp inj)
  refine ⟨inj,fun χ => ?_⟩
  obtain ⟨j,h⟩ := onto (e χ)
  exact ⟨j,e.injective h⟩

theorem mode_zero : mode 0 = 1 := by
  apply DFunLike.ext; intro a
  by_cases h : IsUnit a
  · rw [MulChar.one_apply h]
    have hc : a.val.Coprime 12 := (ZMod.isUnit_iff_coprime a.val 12).1 (by simpa)
    change (modeWeight 0 a:ℂ)=1
    exact_mod_cast (show ∀ u : ZMod 12, u.val.Coprime 12 → modeWeight 0 u=1 by decide) a hc
  · rw [(mode 0).map_nonunit h,(1:Char12).map_nonunit h]

/-- Forward transform. Each twist is the signed sum of its four residue prefixes. -/
theorem mode_from_residues (j : Fin 4) (y : ℝ) :
    twistPrefix (mode j) y = ∑ r ∈ residues, (modeWeight j (r:ZMod 12):ℂ)*(residuePrefix r y:ℂ) := by
  unfold twistPrefix residuePrefix
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro n _
  change (modeWeight j (n:ZMod 12):ℂ)*_ = _
  have castmod : (n:ZMod 12) = ((n%12:ℕ):ZMod 12) := by simp
  rw [castmod]
  have kl := Nat.mod_lt n (by decide : 0<12)
  generalize n%12=k at kl ⊢
  by_cases hk : k ∈ residues
  · rw [Finset.sum_eq_single_of_mem k hk]
    · simp
    · intro r _ ne; simp [Ne.symm ne]
  · have hz : modeWeight j (k:ZMod 12)=0 := by
      have Z : ∀ (i : Fin 4) (k : Fin 12), k.val ∉ residues → modeWeight i (k.val:ZMod 12)=0 := by decide
      exact Z j ⟨k,kl⟩ hk
    rw [hz]; simp only [Int.cast_zero,zero_mul]
    symm; apply sum_eq_zero; intro r hr; have : k≠r := by rintro rfl; exact hk hr
    simp [this]

theorem mode_bound_of_prefix (H : Prefix21) (j : Fin 4) : Twist21 (mode j) := by
  obtain ⟨B,b,Y,h⟩ := H
  refine ⟨4*B,by positivity,Y,?_⟩
  intro y hy
  rw [mode_from_residues]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _r ∈ residues, B*y/(Real.log y)^21 := by
          apply sum_le_sum; intro r hr; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          have w : ‖(modeWeight j (r:ZMod 12):ℂ)‖ ≤ 1 := (mode j).norm_le_one _
          exact ((mul_le_mul_of_nonneg_right w (abs_nonneg _)).trans_eq (one_mul _)).trans (h y hy r hr)
       _ = _ := by simp [show residues.card=4 by decide]; ring

theorem prefix21_iff_three_twists : Prefix21 ↔
    Twist21 (mode 1) ∧ Twist21 (mode 2) ∧ Twist21 (mode 3) := by
  constructor
  · intro h; exact ⟨mode_bound_of_prefix h 1,mode_bound_of_prefix h 2,mode_bound_of_prefix h 3⟩
  · rintro ⟨h1,h2,h3⟩; apply prefix_of_character_bounds
    intro χ; obtain ⟨j,rfl⟩ := mode_bijective.2 χ
    fin_cases j
    · simpa [mode_zero] using principal_twist21
    · exact h1
    · exact h2
    · exact h3

end
end AtlasLog
