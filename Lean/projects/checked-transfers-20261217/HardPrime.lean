import SectorInterference

namespace FareyComposite
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {q : ℕ} [NeZero q]

/-- Disjoint support of f and its reflection places exactly half its energy in odd modes. -/
theorem odd_energy_of_disjoint (f : (ZMod q)ˣ → ℂ)
    (hd : ∀ a, f a = 0 ∨ f ((-1)*a) = 0) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter DirichletCharacter.Odd,
      ‖coefficient f χ‖^2) =
      (q.totient : ℝ)⁻¹ * ((∑ a, ‖f a‖^2)/2) := by
  have hsum : (∑ a : (ZMod q)ˣ, ‖f ((-1)*a)‖^2) = ∑ a, ‖f a‖^2 :=
    Fintype.sum_equiv (Equiv.mulLeft (-1)) _ _ (fun _ => rfl)
  have hpoint (a : (ZMod q)ˣ) : ‖oddPart f a‖^2 =
      (‖f a‖^2 + ‖f ((-1)*a)‖^2)/4 := by
    rcases hd a with h|h <;> unfold oddPart <;> rw [h] <;> simp <;> ring
  calc
    _ = ∑ χ, ‖coefficient (oddPart f) χ‖^2 := by
      simp only [sum_filter, coefficient_oddPart]
      apply sum_congr rfl
      intro χ _
      split_ifs <;> simp
    _ = _ := by
      rw [parseval]
      simp_rw [hpoint]
      rw [← sum_div, sum_add_distrib, hsum]
      ring

variable {p : ℕ} [Fact p.Prime]

def shortInput (H : ℕ) (a : ℕ → ℝ) (u : (ZMod p)ˣ) : ℂ :=
  if (u : ZMod p).val ≤ H then (a (u : ZMod p).val : ℂ) else 0

theorem shortInput_disjoint (H : ℕ) (hH : 2*H < p) (a : ℕ → ℝ) (u : (ZMod p)ˣ) :
    shortInput H a u = 0 ∨ shortInput H a ((-1)*u) = 0 := by
  by_cases h : (u : ZMod p).val ≤ H
  · right
    have hv : (((-1)*(u) : (ZMod p)ˣ) : ZMod p).val = p-(u : ZMod p).val := by
      rw [neg_one_mul, Units.val_neg, ZMod.neg_val, ite_eq_right (by exact u.ne_zero)]
    unfold shortInput
    rw [hv, ite_eq_right (by omega)]
  · exact Or.inl (by simp [shortInput,h])

private theorem reindex_prefix {V : Type*} [AddCommMonoid V]
    (H : ℕ) (hH : H < p) (v : ℕ → V) :
    (∑ u ∈ (univ : Finset (ZMod p)ˣ).filter (fun u : (ZMod p)ˣ => (u : ZMod p).val ≤ H),
      v (u : ZMod p).val) = ∑ h ∈ Icc 1 H, v h := by
  apply sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p).val)
  · intro u hu
    have hn : (u : ZMod p).val ≠ 0 := by
      intro hz
      exact u.ne_zero (by simpa [hz] using (ZMod.natCast_zmod_val (u : ZMod p)).symm)
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn,(mem_filter.mp hu).2⟩
  · intro u _ v _ huv
    exact Units.ext (ZMod.val_injective p huv)
  · intro h hh
    obtain ⟨hp,hmem⟩ := mem_Icc.mp hh
    have hv : (h : ZMod p).val = h := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hn : (h : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, ZMod.val_zero] at hv
      omega
    let u := (isUnit_iff_ne_zero.mpr hn).unit
    have hu : (u : ZMod p) = h := IsUnit.unit_spec _
    exact ⟨u, mem_filter.mpr ⟨mem_univ _,by simpa [hu,hv] using hmem⟩,by simp [hu,hv]⟩
  · intros; rfl

/-- Raw positive-character twist. The real coefficients permit conjugation. -/
def hardTwist (p H : ℕ) (a : ℕ → ℝ) (χ : DirichletCharacter ℂ p) : ℂ :=
  ∑ h ∈ Icc 1 H, (a h : ℂ) * χ h

theorem short_fourier_is_twist (H : ℕ) (hH : H < p) (a : ℕ → ℝ)
    (χ : DirichletCharacter ℂ p) :
    (p.totient : ℂ) * coefficient (shortInput H a) χ = conj (hardTwist p H a χ) := by
  have ht : (p.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Fact.out : p.Prime).pos).ne'
  rw [coefficient, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]
  simp only [hardTwist, map_sum, map_mul, Complex.conj_ofReal]
  convert reindex_prefix H hH (fun h => (a h : ℂ) * conj (χ h)) using 1
  rw [sum_filter]
  apply sum_congr rfl
  intro u _
  simp [shortInput, ite_mul]

theorem hard_odd_parseval (H : ℕ) (hH : 2*H < p) (a : ℕ → ℝ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).filter DirichletCharacter.Odd,
      ‖hardTwist p H a χ‖^2) = (p.totient : ℝ)/2 * ∑ h ∈ Icc 1 H, (a h)^2 := by
  have hp : H < p := by omega
  have hc (χ : DirichletCharacter ℂ p) :
      ‖hardTwist p H a χ‖^2 = (p.totient : ℝ)^2 * ‖coefficient (shortInput H a) χ‖^2 := by
    rw [← mul_pow, ← Complex.norm_natCast, ← norm_mul, short_fourier_is_twist H hp, RCLike.norm_conj]
  have hs : (∑ u : (ZMod p)ˣ, ‖shortInput H a u‖^2) = ∑ h ∈ Icc 1 H, (a h)^2 := by
    rw [← reindex_prefix H hp, sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases h : (u : ZMod p).val ≤ H <;> simp [shortInput,h,sq_abs]
  simp_rw [hc]
  rw [← mul_sum,odd_energy_of_disjoint _ (shortInput_disjoint H hH a), hs]
  have ht : (p.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Fact.out : p.Prime).pos).ne'
  field_simp

end
end FareyComposite
