import Band
open DirichletCharacter ArithmeticFunction Ratioque.CrystalBridge
namespace PrimitiveAtlas

theorem fixed_negative {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p.Coprime 6 ∧ twistedCoeff χ p = -1 := by
  obtain ⟨p,hp,hpr,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B 6)
    (NeZero.ne q) (Nat.coprime_one_left q)
  have h6 : 6 < p := lt_of_le_of_lt (le_max_right _ _) hp
  have hcop : p.Coprime 6 := hpr.coprime_iff_not_dvd.mpr
    (fun h => (not_le.mpr h6) (Nat.le_of_dvd (by decide) h))
  refine ⟨p,lt_of_le_of_lt (le_max_left _ _) hp,hpr,hcop,?_⟩
  have he := (ZMod.natCast_eq_natCast_iff p 1 q).mpr hm
  simp [twistedCoeff,he,moebius_apply_prime hpr]

#print axioms fixed_negative
end PrimitiveAtlas
