import Mathlib

open WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors
noncomputable section
namespace FVLT.Geometry

def E : WeierstrassCurve.Affine (ZMod 2) := ⟨0,0,1,0,0⟩

theorem elliptic : E.IsElliptic := by
  have h : E.Δ = 1 := by decide
  constructor
  rw [h]
  exact isUnit_one

theorem pReg : E.Nonsingular 0 0 := by
  rw [nonsingular_iff, equation_iff]
  decide

theorem qReg : E.Nonsingular 0 1 := by
  rw [nonsingular_iff, equation_iff]
  decide

def P : E.Point := .some 0 0 pReg
def Q : E.Point := .some 0 1 qReg

theorem pNe : P ≠ 0 := Point.some_ne_zero pReg
theorem qNe : Q ≠ 0 := Point.some_ne_zero qReg

theorem negP : -P = Q := by
  have aux : ∀ y : ZMod 2, ∀ h : E.Nonsingular 0 y,
      y = 1 → Point.some 0 y h = Q := by
    rintro y h rfl
    rfl
  unfold P
  rw [Point.neg_some]
  apply aux
  decide

theorem allPoints (T : E.Point) : T = 0 ∨ T = P ∨ T = Q := by
  cases T with
  | zero => exact Or.inl rfl
  | some x y h =>
    have eqn := (nonsingular_iff ..).mp h
    have hx : x = 0 := by
      have test : ∀ i j : ZMod 2, E.Equation i j → i = 0 := by
        intro i j
        rw [equation_iff]
        revert i j; decide
      exact test x y eqn.1
    subst x
    have hy : y = 0 ∨ y = 1 := by exact (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) y
    rcases hy with hy | hy
    · subst y
      exact Or.inr (Or.inl rfl)
    · subst y
      exact Or.inr (Or.inr rfl)

theorem twiceP : P + P = Q := by
  rcases allPoints (P+P) with h | h | h
  · have hne : (0 : ZMod 2) ≠ E.negY 0 0 := by decide
    unfold P at h
    rw [Point.add_self_of_Y_ne hne] at h
    exact (Point.some_ne_zero _ h).elim
  · exact (pNe (add_left_cancel (h.trans (add_zero P).symm))).elim
  · exact h

theorem threeP : (3 : ℤ) • P = 0 := by
  calc
    _ = (P+P)+P := by
      rw [show (3 : ℤ) = (1+1)+1 by decide, add_zsmul, add_zsmul, one_zsmul]
    _ = 0 := by rw [twiceP, ← negP, neg_add_cancel]

theorem period (k : ℤ) : k • P = 0 ↔ k % 3 = 0 := by
  have red : k • P = (k%3) • P := by
    calc
      _ = (k%3 + (k/3)*3) • P := by
        exact congrArg (fun z : ℤ => z • P) (show k = k%3 + (k/3)*3 by omega)
      _ = _ := by rw [add_zsmul, mul_zsmul, threeP, zsmul_zero, add_zero]
  rw [red]
  have cases3 : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
  rcases cases3 with h | h | h
  · simp [h]
  · simp [h, pNe]
  · have h2 : (2 : ℤ) • P = Q := by
      calc
        _ = P + P := by rw [show (2 : ℤ) = 1+1 by decide, add_zsmul, one_zsmul]
        _ = Q := twiceP
    simp [h, h2, qNe]

def markedIdeal (b c : ℤ) :
    (FractionalIdeal E.CoordinateRing⁰ E.FunctionField)ˣ :=
  (CoordinateRing.XYIdeal' pReg) ^ b * (CoordinateRing.XYIdeal' qReg) ^ c

-- The affine ideal includes signed exponents. Degree fixes the omitted point O.
def Principal (a b c : ℤ) : Prop :=
  a+b+c = 0 ∧ (markedIdeal b c : Submodule E.CoordinateRing E.FunctionField).IsPrincipal

theorem classCalc (b c : ℤ) :
    ClassGroup.mk E.FunctionField (markedIdeal b c) =
      (Point.toClass ((b-c) • P)).toMul := by
  have eq : (b-c) • P = b • P + c • Q := by
    rw [← negP, zsmul_neg, sub_zsmul]
  rw [eq, map_add, map_zsmul, map_zsmul]
  unfold markedIdeal
  rw [map_mul, map_zpow, map_zpow]
  rfl

theorem principal_iff (a b c : ℤ) :
    Principal a b c ↔ a+b+c = 0 ∧ (b-c)%3 = 0 := by
  unfold Principal
  rw [← ClassGroup.mk_eq_one_iff (I := markedIdeal b c), classCalc]
  change (a+b+c = 0 ∧ Point.toClass ((b-c) • P) = 0) ↔ _
  rw [Point.toClass_eq_zero, period]

theorem basis_iff (a b c : ℤ) :
    Principal a b c ↔ ∃ m n : ℤ, a = -2*m+n ∧ b = m-2*n ∧ c = m+n := by
  rw [principal_iff]
  constructor
  · intro h
    exact ⟨c-(c-b)/3,(c-b)/3, by omega⟩
  · rintro ⟨m,n,h⟩
    omega

end FVLT.Geometry
end
