import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! One-digit lifting for a regular scalar equation on a dyadic vector box. -/

open scoped BigOperators

namespace DyadicNormLift

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bitLinear (a d : ι → ZMod 2) : ZMod 2 := ∑ i, a i * d i

omit [DecidableEq ι] in
theorem bitLinear_add (a d e : ι → ZMod 2) :
    bitLinear a (d + e) = bitLinear a d + bitLinear a e := by
  simp only [bitLinear, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem bitLinear_sub (a d e : ι → ZMod 2) :
    bitLinear a (d - e) = bitLinear a d - bitLinear a e := by
  simp only [bitLinear, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem bitLinear_single (a : ι → ZMod 2) (i : ι) (t : ZMod 2) :
    bitLinear a (Pi.single i t) = a i * t := by
  classical
  simp [bitLinear, Pi.single_apply, Finset.sum_ite_eq']

abbrev ParityFibre (a : ι → ZMod 2) (b : ZMod 2) := {d : ι → ZMod 2 // bitLinear a d = b}

/-- A nonzero digit coefficient makes each affine fibre exactly half the
space of possible digit corrections. The equivalence uses an explicit pivot. -/
def parityEquiv (a : ι → ZMod 2) (b : ZMod 2) (i : ι) (hi : a i = 1) :
    (ZMod 2 × ParityFibre a b) ≃ (ι → ZMod 2) where
  toFun p := p.2.1 + Pi.single i p.1
  invFun d := (bitLinear a d - b,
    ⟨d - Pi.single i (bitLinear a d - b), by
      rw [bitLinear_sub, bitLinear_single, hi, one_mul, sub_sub_cancel]⟩)
  left_inv p := by
    rcases p with ⟨t, d⟩
    have h : bitLinear a (d.1 + Pi.single i t) - b = t := by
      rw [bitLinear_add, bitLinear_single, hi, one_mul, d.2]
      abel
    apply Prod.ext h
    apply Subtype.ext
    change d.1 + Pi.single i t - Pi.single i (bitLinear a (d.1 + Pi.single i t) - b) = d.1
    rw [h, add_sub_cancel_right]
  right_inv d := sub_add_cancel _ _

theorem twice_card_parityFibre (a : ι → ZMod 2) (b : ZMod 2) (i : ι) (hi : a i = 1) :
    2 * Fintype.card (ParityFibre a b) = 2 ^ Fintype.card ι := by
  have h := Fintype.card_congr (parityEquiv a b i hi)
  simpa [Fintype.card_fun] using h

private def digitEquiv (m : ℕ) (hm : 0 < m) : Fin m × ZMod 2 ≃ Fin (m * 2) where
  toFun p := ⟨p.1.val + m * p.2.val, by
    have hd : p.2.val < 2 := ZMod.val_lt _
    have hb := p.1.isLt
    have hd' : p.2.val = 0 ∨ p.2.val = 1 := by omega
    rcases hd' with h | h <;> simp [h] <;> omega⟩
  invFun p := (⟨p.val % m, Nat.mod_lt _ hm⟩, ((p.val / m : ℕ) : ZMod 2))
  left_inv p := by
    apply Prod.ext
    · apply Fin.ext
      change (p.1.val + m * p.2.val) % m = p.1.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
    · change (((p.1.val + m * p.2.val) / m : ℕ) : ZMod 2) = p.2
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt p.1.isLt, zero_add]
      exact ZMod.natCast_zmod_val _
  right_inv p := by
    apply Fin.ext
    change p.val % m + m * (((p.val / m : ℕ) : ZMod 2).val) = p.val
    have hd : p.val / m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by simp [Nat.mul_comm])
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd, Nat.mod_add_div]

private def pointLift (ι : Type*) (m : ℕ) (hm : 0 < m) :
    ((ι → Fin m) × (ι → ZMod 2)) ≃ (ι → Fin (m * 2)) where
  toFun p i := digitEquiv m hm (p.1 i, p.2 i)
  invFun y := (fun i => ((digitEquiv m hm).symm (y i)).1,
    fun i => ((digitEquiv m hm).symm (y i)).2)
  left_inv p := by
    apply Prod.ext <;> funext i <;> simp
  right_inv y := by
    funext i
    exact (digitEquiv m hm).apply_symm_apply (y i)

private theorem mod_mul_two_iff (a b m : ℕ) :
    a % (m * 2) = b % (m * 2) ↔ a % m = b % m ∧ a / m % 2 = b / m % 2 := by
  constructor
  · intro h
    exact ⟨by simpa [Nat.mod_mul_right_mod] using congrArg (· % m) h,
      by simpa [Nat.mod_mul_right_div_self] using congrArg (· / m) h⟩
  · rintro ⟨h₁, h₂⟩
    rw [Nat.mod_mul, Nat.mod_mul, h₁, h₂]

abbrev NormFibre (Q : (ι → ℕ) → ℕ) (m β : ℕ) :=
  {x : ι → Fin m // Q (fun i => (x i).val) % m = β % m}

def digitCoefficients (A : (ι → ℕ) → ι → ℕ) (x : ι → Fin m) : ι → ZMod 2 :=
  fun i => (A (fun j => (x j).val) i : ZMod 2)

def digitTarget (Q : (ι → ℕ) → ℕ) (x : ι → Fin m) (β : ℕ) : ZMod 2 :=
  ((β / m : ℕ) : ZMod 2) - ((Q (fun i => (x i).val) / m : ℕ) : ZMod 2)

variable (Q : (ι → ℕ) → ℕ) (A : (ι → ℕ) → ι → ℕ)

def DigitExpansion : Prop :=
  ∀ (x d : ι → ℕ) (m : ℕ),
    Q (fun i => x i + m * d i) = Q x + m * (∑ i, A x i * d i) + m ^ 2 * Q d

def UnitRegular : Prop :=
  ∀ x : ι → ℕ, Q x % 2 = 1 → ∃ i, A x i % 2 = 1

omit [DecidableEq ι] in
private theorem normFibre_lift_iff (hQ : DigitExpansion Q A) {m β : ℕ}
    (hm : 0 < m) (heven : 2 ∣ m) (x : ι → Fin m) (d : ι → ZMod 2) :
    Q (fun i => (pointLift ι m hm (x, d) i).val) % (m * 2) = β % (m * 2) ↔
      Q (fun i => (x i).val) % m = β % m ∧
        bitLinear (digitCoefficients A x) d = digitTarget Q x β := by
  let x₀ : ι → ℕ := fun i => (x i).val
  let d₀ : ι → ℕ := fun i => (d i).val
  let S : ℕ := ∑ i, A x₀ i * d₀ i
  change Q (fun i => x₀ i + m * d₀ i) % (m * 2) = β % (m * 2) ↔ _
  rw [hQ, show Q x₀ + m * S + m ^ 2 * Q d₀ = Q x₀ + m * (S + m * Q d₀) by ring,
    mod_mul_two_iff, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hm,
    ← ZMod.natCast_eq_natCast_iff' _ _ 2]
  have hm2 : (m : ZMod 2) = 0 := by
    exact (ZMod.natCast_eq_natCast_iff' m 0 2).mpr (by simpa using Nat.mod_eq_zero_of_dvd heven)
  have hcast : (S : ZMod 2) = bitLinear (digitCoefficients A x) d := by
    simp [S, d₀, x₀, bitLinear, digitCoefficients, Nat.cast_sum]
  simp only [digitTarget, Nat.cast_add, Nat.cast_mul, hm2, zero_mul, add_zero, hcast]
  rw [eq_sub_iff_add_eq, add_comm]

/-- The whole refined fibre is a disjoint union of its digit fibres. -/
noncomputable def refineEquiv (hQ : DigitExpansion Q A)
    {m β : ℕ} (hm : 0 < m) (heven : 2 ∣ m) :
    (Σ x : NormFibre Q m β, ParityFibre (digitCoefficients A x.1) (digitTarget Q x.1 β)) ≃
      NormFibre Q (m * 2) β := by
  let e := pointLift ι m hm
  let f : (Σ x : NormFibre Q m β, ParityFibre (digitCoefficients A x.1) (digitTarget Q x.1 β)) →
      NormFibre Q (m * 2) β := fun ⟨x, d⟩ =>
    ⟨e (x.1, d.1), (normFibre_lift_iff Q A hQ hm heven x.1 d.1).mpr ⟨x.2, d.2⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨x, d⟩ ⟨y, ϵ⟩ h
    have hxy : (x.1, d.1) = (y.1, ϵ.1) := e.injective (congrArg Subtype.val h)
    have heq : x = y := Subtype.ext (congrArg Prod.fst hxy)
    subst y
    exact congrArg (Sigma.mk x) (Subtype.ext (congrArg Prod.snd hxy))
  · intro y
    let p := e.symm y.1
    have h : e (p.1, p.2) = y.1 := e.apply_symm_apply y.1
    have hmem : Q (fun i => (e (p.1, p.2) i).val) % (m * 2) = β % (m * 2) := by
      rw [h]
      exact y.2
    obtain ⟨hx, hd⟩ := (normFibre_lift_iff Q A hQ hm heven p.1 p.2).mp hmem
    exact ⟨⟨⟨p.1, hx⟩, ⟨p.2, hd⟩⟩, Subtype.ext h⟩

/-- In each occupied parent of an odd norm value, exactly half the digit
vectors lift to the requested child. -/
theorem twice_card_regular_digits (hReg : UnitRegular Q A)
    {m β : ℕ} (heven : 2 ∣ m) (hβ : β % 2 = 1) (x : NormFibre Q m β) :
    2 * Fintype.card (ParityFibre (digitCoefficients A x.1) (digitTarget Q x.1 β)) =
      2 ^ Fintype.card ι := by
  have hodd : Q (fun i => (x.1 i).val) % 2 = 1 := by
    have hh := congrArg (· % 2) x.2
    simpa [Nat.mod_mod_of_dvd _ heven, hβ] using hh
  obtain ⟨i, hi⟩ := hReg _ hodd
  apply twice_card_parityFibre _ _ i
  exact (ZMod.natCast_eq_natCast_iff' _ 1 2).mpr (by simpa using hi)

theorem twice_card_refined (hQ : DigitExpansion Q A) (hReg : UnitRegular Q A)
    {m β : ℕ} (hm : 0 < m) (heven : 2 ∣ m) (hβ : β % 2 = 1) :
    2 * Fintype.card (NormFibre Q (m * 2) β) =
      Fintype.card (NormFibre Q m β) * 2 ^ Fintype.card ι := by
  classical
  rw [← Fintype.card_congr (refineEquiv Q A hQ hm heven), Fintype.card_sigma, Finset.mul_sum]
  simp [twice_card_regular_digits Q A hReg heven hβ]

/-- Reduce each vector coordinate modulo the previous depth. -/
def reduceBox {m : ℕ} (hm : 0 < m) (y : ι → Fin (m * 2)) : ι → Fin m :=
  ((pointLift ι m hm).symm y).1

/-- The weight sum on a refined fibre multiplies by the number of admissible
digit corrections per parent. Weights can be signed. -/
theorem twice_weight_sum_refined (hQ : DigitExpansion Q A) (hReg : UnitRegular Q A)
    {m β : ℕ} (hm : 0 < m) (heven : 2 ∣ m) (hβ : β % 2 = 1)
    (w : (ι → Fin m) → ℚ) :
    2 * (∑ y : NormFibre Q (m * 2) β, w (reduceBox hm y.1)) =
      (2 : ℚ) ^ Fintype.card ι * ∑ x : NormFibre Q m β, w x.1 := by
  classical
  let e := refineEquiv Q A hQ hm heven (β := β)
  have hs :
      (∑ y : NormFibre Q (m * 2) β, w (reduceBox hm y.1)) =
        ∑ z : Σ x : NormFibre Q m β, ParityFibre (digitCoefficients A x.1) (digitTarget Q x.1 β),
          w z.1.1 := by
    symm
    apply Fintype.sum_equiv e
    intro z
    change w z.1.1 = w (((pointLift ι m hm).symm (pointLift ι m hm (z.1.1, z.2.1))).1)
    rw [Equiv.symm_apply_apply]
  rw [hs, Fintype.sum_sigma, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc]
  congr 1
  exact_mod_cast twice_card_regular_digits Q A hReg heven hβ x

/-- Mass of the residue fibre for a unit-mass vector box, divided by the
value-cylinder mass for a unit-mass integral frequency box. -/
def density (m β : ℕ) : ℚ :=
  (m : ℚ) * Fintype.card (NormFibre Q m β) / (m : ℚ) ^ Fintype.card ι

private theorem normalized_refinement {m old new : ℚ} (hm : m ≠ 0) (r : ℕ)
    (h : 2 * new = old * (2 : ℚ) ^ r) :
    m * 2 * new / (m * 2) ^ r = m * old / m ^ r := by
  rw [mul_pow]
  calc
    _ = m * (2 * new) / (m ^ r * (2 : ℚ) ^ r) := by ring
    _ = _ := by
      rw [h]
      field_simp

theorem density_refined (hQ : DigitExpansion Q A) (hReg : UnitRegular Q A)
    {m β : ℕ} (hm : 0 < m) (heven : 2 ∣ m) (hβ : β % 2 = 1) :
    density Q (m * 2) β = density Q m β := by
  have hcount : 2 * (Fintype.card (NormFibre Q (m * 2) β) : ℚ) =
      (Fintype.card (NormFibre Q m β) : ℚ) * (2 : ℚ) ^ Fintype.card ι := by
    exact_mod_cast twice_card_refined Q A hQ hReg hm heven hβ
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast [density]
  exact normalized_refinement hm' _ hcount

/-- Unit Haar-box density for a rational compact-open test on the vector
coordinates. Finer cells inherit the weight of their reduced parent. -/
def weightedDensity (m β : ℕ) (w : (ι → Fin m) → ℚ) : ℚ :=
  (m : ℚ) * (∑ x : NormFibre Q m β, w x.1) / (m : ℚ) ^ Fintype.card ι

theorem weightedDensity_refined (hQ : DigitExpansion Q A) (hReg : UnitRegular Q A)
    {m β : ℕ} (hm : 0 < m) (heven : 2 ∣ m) (hβ : β % 2 = 1)
    (w : (ι → Fin m) → ℚ) :
    weightedDensity Q (m * 2) β (w ∘ reduceBox hm) = weightedDensity Q m β w := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast [weightedDensity, Function.comp_apply]
  exact normalized_refinement hm' _
    (by simpa [mul_comm] using twice_weight_sum_refined Q A hQ hReg hm heven hβ w)

theorem density_two_pow (hQ : DigitExpansion Q A) (hReg : UnitRegular Q A)
    {β : ℕ} (hβ : β % 2 = 1) (j : ℕ) :
    density Q (2 ^ (j + 1)) β = density Q 2 β := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ (2 : ℕ) (j + 1), density_refined Q A hQ hReg (by positivity) _ hβ, ih]
    exact ⟨2 ^ j, by rw [pow_succ, Nat.mul_comm]⟩

end DyadicNormLift

#print axioms DyadicNormLift.twice_card_parityFibre
#print axioms DyadicNormLift.refineEquiv
#print axioms DyadicNormLift.twice_card_refined
#print axioms DyadicNormLift.twice_weight_sum_refined
#print axioms DyadicNormLift.weightedDensity_refined
#print axioms DyadicNormLift.density_two_pow
