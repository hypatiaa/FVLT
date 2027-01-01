import Mathlib

namespace FVLT.Marked

def Rel (a b c : ℤ) : Prop := a + b + c = 0 ∧ (b - c) % 3 = 0

def Coords (a b c m n : ℤ) : Prop :=
  a = -2*m+n ∧ b = m-2*n ∧ c = m+n

theorem basis (a b c : ℤ) :
    Rel a b c ↔ ∃ m n : ℤ, Coords a b c m n := by
  unfold Rel Coords
  constructor
  · intro h
    refine ⟨c - (c-b)/3, (c-b)/3, ?_⟩
    omega
  · rintro ⟨m,n,h⟩
    omega

theorem unique {a b c m n p q : ℤ} (h : Coords a b c m n)
    (k : Coords a b c p q) : m = p ∧ n = q := by
  unfold Coords at *
  omega

theorem principalBasis (principal : ℤ → ℤ → ℤ → Prop)
    (pic : ∀ a b c, principal a b c ↔ Rel a b c) (a b c : ℤ) :
    principal a b c ↔ ∃ m n : ℤ, Coords a b c m n :=
  (pic a b c).trans (basis a b c)

def Step (a b c : ℤ) : Prop :=
  (a = -2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = -2 ∧ c = 1)

theorem box720 {a b c : ℤ} (_ha : -4 ≤ a ∧ a ≤ 4)
    (hb : -2 ≤ b ∧ b ≤ 2) (hc : -1 ≤ c ∧ c ≤ 1) :
    Rel a b c ↔ (a = 0 ∧ b = 0 ∧ c = 0) ∨ Step a b c ∨ Step (-a) (-b) (-c) := by
  unfold Rel Step
  obtain ⟨hl,hu⟩ := hc
  interval_cases c <;> omega

theorem thirdMove : Rel 1 1 (-2) ∧ ¬ Step 1 1 (-2) ∧ ¬ Step (-1) (-1) 2 := by
  unfold Rel Step
  omega

theorem clock (a b c : ℤ) :
    (3*(a+b+c)+2*(b-c)) % 6 = 0 ↔
      (a+b+c) % 2 = 0 ∧ (b-c) % 3 = 0 := by
  omega

theorem clockAtDegreeZero {a b c : ℤ} (h : a+b+c = 0) :
    (3*(a+b+c)+2*(b-c)) % 6 = 0 ↔ Rel a b c := by
  rw [clock]
  unfold Rel
  omega

-- Inverse marked classes of order t. Coordinates in the basis
-- (-2,1,1), (-t,t,0). No positivity needed for the integer identity.
theorem inverseMarks (t a b c : ℤ) :
    (a+b+c = 0 ∧ t ∣ b-c) ↔
    ∃ m n : ℤ, a = -2*m-t*n ∧ b = m+t*n ∧ c = m := by
  constructor
  · rintro ⟨h, n, hn⟩
    refine ⟨c,n,?_,?_,rfl⟩ <;> omega
  · rintro ⟨m,n,h₁,h₂,h₃⟩
    exact ⟨by omega, n, by omega⟩

section
variable {A G : Type*} [AddCommGroup A] [AddCommGroup G]

-- A represents degree-zero divisors on the marks. G represents Pic⁰.
theorem sameFiber (φ : A →+ G) (x y : A) :
    φ x = φ y ↔ x - y ∈ φ.ker := by
  change φ x = φ y ↔ φ (x - y) = 0
  rw [map_sub, sub_eq_zero]

theorem quotientImage (φ : A →+ G) :
    Nonempty ((A ⧸ φ.ker) ≃+ φ.range) :=
  ⟨QuotientAddGroup.quotientKerEquivRange φ⟩

theorem descends {B : Type*} (φ : A →+ G) (f : A → B) :
    (∀ x y, φ x = φ y → f x = f y) ↔
    (∀ x k, k ∈ φ.ker → f (x + k) = f x) := by
  constructor
  · intro h x k hk
    change φ k = 0 at hk
    apply h
    rw [map_add, hk, add_zero]
  · intro h x y hxy
    have e := h y (x-y) ((sameFiber φ x y).mp hxy)
    rw [add_comm y, sub_add_cancel] at e
    exact e
end
end FVLT.Marked

namespace FVLT.Marked
theorem recover720 {a b c : ℤ} (hb : -2 ≤ b ∧ b ≤ 2)
    (h : Rel a b c) (seat : c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  unfold Rel at h
  omega

theorem recoverHidden {a b c : ℤ} (h : Rel a b c)
    (seat : c = 0) : ∃ k : ℤ, a = -3*k ∧ b = 3*k := by
  unfold Rel at h
  exact ⟨b/3, by omega, by omega⟩
end FVLT.Marked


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


namespace FVLT.Poles

-- L is the pullback of the principal subgroup to the three marked places.
abbrev Trip := ℤ × ℤ × ℤ
def moveA : Trip := (-2,1,1)
def moveB : Trip := (1,-2,1)

def Supported (L : AddSubgroup Trip) (n : ℕ) : Prop :=
  ∃ b c : ℤ, 0 ≤ b ∧ 0 ≤ c ∧ (-(n : ℤ),b,c) ∈ L

theorem orderThree (L : AddSubgroup Trip) (h : moveA ∈ L) (k : moveB ∈ L) :
    ((-3,3,0) : Trip) ∈ L := by
  have e : ((-3,3,0) : Trip) = moveA - moveB := by decide
  rw [e]
  exact L.sub_mem h k

theorem allOrders (L : AddSubgroup Trip) (h : moveA ∈ L) (k : moveB ∈ L)
    (n : ℕ) (hn : 2 ≤ n) : Supported L n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n = 2
    · subst n
      exact ⟨1,1,by decide,by decide, h⟩
    by_cases h3 : n = 3
    · subst n
      exact ⟨3,0,by decide,by decide, orderThree L h k⟩
    obtain ⟨b,c,hb,hc,hm⟩ := ih (n-2) (by omega) (by omega)
    refine ⟨b+1,c+1,by omega,by omega,?_⟩
    have eq : (-(n : ℤ),b+1,c+1) =
        ((-((n-2 : ℕ) : ℤ),b,c) : Trip) + moveA := by
      change (-(n : ℤ),b+1,c+1) = (-((n-2 : ℕ) : ℤ) + (-2),b+1,c+1)
      congr 1
      omega
    rw [eq]
    exact L.add_mem hm h

-- S may also contain pole orders witnessed by functions with zeros off the marks.
theorem gaps (L : AddSubgroup Trip) (h : moveA ∈ L) (k : moveB ∈ L)
    (S : Set ℕ) (inc : ∀ n, Supported L n → n ∈ S) :
    {n : ℕ | 0 < n ∧ n ∉ S} ⊆ ({1} : Set ℕ) := by
  intro n hn
  change 0 < n ∧ n ∉ S at hn
  change n = 1
  by_contra ne
  exact hn.2 (inc n (allOrders L h k n (by omega)))

theorem gapGenus (L : AddSubgroup Trip) (h : moveA ∈ L) (k : moveB ∈ L)
    (S : Set ℕ) (inc : ∀ n, Supported L n → n ∈ S) :
    {n : ℕ | 0 < n ∧ n ∉ S}.ncard ≤ 1 := by
  have ub := Set.ncard_le_ncard (gaps L h k S inc) (Set.finite_singleton 1)
  simpa using ub

-- A moveB interface avoids assuming the gap theorem. Only one large
-- Riemann-Roch evaluation and strict growth at supported orders are used.
theorem genusBound (L : AddSubgroup Trip) (h : moveA ∈ L) (k : moveB ∈ L)
    (ell : ℕ → ℕ) (base : 1 ≤ ell 1)
    (jump : ∀ n, Supported L (n+1) → ell n < ell (n+1))
    (g N : ℕ) (pos : 1 ≤ N) (rr : ell N + g = N + 1) : g ≤ 1 := by
  have lower : ∀ n : ℕ, n+1 ≤ ell (n+1) := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      have step := jump (n+1) (allOrders L h k _ (by omega))
      omega
  have bound := lower (N-1)
  rw [Nat.sub_add_cancel pos] at bound
  omega

end FVLT.Poles

namespace FVLT.Geometry
open FVLT.Poles

def markedRelations : AddSubgroup Trip where
  carrier := {t | Principal t.1 t.2.1 t.2.2}
  zero_mem' := by
    change Principal 0 0 0
    rw [principal_iff]
    decide
  add_mem' := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h k
    change Principal a b c at h
    change Principal d e f at k
    change Principal (a+d) (b+e) (c+f)
    rw [principal_iff] at h k ⊢
    omega
  neg_mem' := by
    rintro ⟨a,b,c⟩ h
    change Principal a b c at h
    change Principal (-a) (-b) (-c)
    rw [principal_iff] at h ⊢
    omega

theorem firstPrincipal : moveA ∈ markedRelations := by
  change Principal (-2) 1 1
  rw [principal_iff]
  decide

theorem secondPrincipal : moveB ∈ markedRelations := by
  change Principal 1 (-2) 1
  rw [principal_iff]
  decide

theorem concreteBasis (a b c : ℤ) :
    Principal a b c ↔ ∃ m n : ℤ, FVLT.Marked.Coords a b c m n := by
  refine FVLT.Marked.principalBasis Principal ?_ a b c
  exact principal_iff

theorem markedGaps :
    {n : ℕ | 0 < n ∧ ¬ Supported markedRelations n} = {1} := by
  apply Set.Subset.antisymm
  · exact gaps markedRelations firstPrincipal secondPrincipal
      {n | Supported markedRelations n} (fun _ h => h)
  · intro n hn
    change n = 1 at hn
    subst n
    refine ⟨by decide, ?_⟩
    rintro ⟨b,c,hb,hc,hm⟩
    change Principal (-1) b c at hm
    rw [principal_iff] at hm
    omega

end FVLT.Geometry
