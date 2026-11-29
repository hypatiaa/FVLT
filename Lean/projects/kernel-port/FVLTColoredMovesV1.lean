module
public import Std
@[expose] public section

/-! General capped coordinate moves for FVLT's commuting product-chain reading.
No primality assumption is needed for the coordinate laws. Relating coordinates
to actual prime divisors is a separate atlas theorem. -/
namespace FVLT.ColoredMovesV1
universe u
variable {I : Type u} [DecidableEq I]

structure Vertex (cap : I → Nat) where
  value : I → Nat
  bounded : ∀ i, value i ≤ cap i

omit [DecidableEq I] in
theorem vertex_ext {cap : I → Nat} {x y : Vertex cap}
    (h : ∀ i, x.value i = y.value i) : x = y := by
  cases x with
  | mk xv hx =>
    cases y with
    | mk yv hy =>
      have he : xv = yv := funext h
      cases he
      rfl

def rawRaise (x : I → Nat) (i : I) : I → Nat :=
  fun j => if j=i then x j+1 else x j

def rawLower (x : I → Nat) (i : I) : I → Nat :=
  fun j => if j=i then x j-1 else x j

def CanRaise {cap : I → Nat} (x : Vertex cap) (i : I) : Prop := x.value i < cap i
def CanLower {cap : I → Nat} (x : Vertex cap) (i : I) : Prop := 0 < x.value i

def raise {cap : I → Nat} (x : Vertex cap) (i : I) (h : CanRaise x i) : Vertex cap :=
  ⟨rawRaise x.value i, by
    intro j
    by_cases hj : j=i
    · subst j; simp [rawRaise]; exact h
    · simp [rawRaise,hj]; exact x.bounded j⟩

def lower {cap : I → Nat} (x : Vertex cap) (i : I) (_h : CanLower x i) : Vertex cap :=
  ⟨rawLower x.value i, by
    intro j
    by_cases hj : j=i
    · subst j; simp [rawLower]; have hb := x.bounded i; omega
    · simp [rawLower,hj]; exact x.bounded j⟩

def raise? {cap : I → Nat} (x : Vertex cap) (i : I) : Option (Vertex cap) :=
  if h : x.value i < cap i then some (raise x i h) else none

def lower? {cap : I → Nat} (x : Vertex cap) (i : I) : Option (Vertex cap) :=
  if h : 0 < x.value i then some (lower x i h) else none

theorem raise?_eq_none_iff {cap : I → Nat} (x : Vertex cap) (i : I) :
    raise? x i = none ↔ x.value i = cap i := by
  unfold raise?
  have hb := x.bounded i
  split <;> simp_all <;> omega

theorem lower?_eq_none_iff {cap : I → Nat} (x : Vertex cap) (i : I) :
    lower? x i = none ↔ x.value i = 0 := by
  unfold lower?
  split <;> simp_all <;> omega

theorem raise_value_same {cap : I → Nat} (x : Vertex cap) (i : I) (h : CanRaise x i) :
    (raise x i h).value i = x.value i+1 := by simp [raise,rawRaise]

theorem lower_value_same {cap : I → Nat} (x : Vertex cap) (i : I) (h : CanLower x i) :
    (lower x i h).value i = x.value i-1 := by simp [lower,rawLower]

theorem rawLower_rawRaise (x : I → Nat) (i : I) :
    rawLower (rawRaise x i) i = x := by
  funext j
  by_cases h : j=i <;> simp [rawLower,rawRaise,h]

theorem rawRaise_rawLower (x : I → Nat) (i : I) (hi : 0 < x i) :
    rawRaise (rawLower x i) i = x := by
  funext j
  by_cases h : j=i
  · subst j; simp [rawLower,rawRaise]; omega
  · simp [rawLower,rawRaise,h]

theorem lower_after_raise {cap : I → Nat} (x : Vertex cap) (i : I) (hi : CanRaise x i) :
    lower (raise x i hi) i (by simp [CanLower,raise,rawRaise]) = x := by
  apply vertex_ext
  intro j
  exact congrFun (rawLower_rawRaise x.value i) j

theorem raise_after_lower {cap : I → Nat} (x : Vertex cap) (i : I) (hi : CanLower x i) :
    raise (lower x i hi) i (by
      simp only [CanRaise,lower,rawLower,ite_true]
      have hb := x.bounded i
      unfold CanLower at hi
      omega) = x := by
  apply vertex_ext
  intro j
  exact congrFun (rawRaise_rawLower x.value i hi) j

theorem rawRaise_commute (x : I → Nat) (i j : I) (hij : i ≠ j) :
    rawRaise (rawRaise x i) j = rawRaise (rawRaise x j) i := by
  funext k
  by_cases hki : k=i <;> by_cases hkj : k=j <;>
    simp_all [rawRaise]

theorem rawLower_commute (x : I → Nat) (i j : I) (hij : i ≠ j) :
    rawLower (rawLower x i) j = rawLower (rawLower x j) i := by
  funext k
  by_cases hki : k=i <;> by_cases hkj : k=j <;>
    simp_all [rawLower]

theorem rawRaise_rawLower_commute (x : I → Nat) (i j : I) (hij : i ≠ j) :
    rawRaise (rawLower x i) j = rawLower (rawRaise x j) i := by
  funext k
  by_cases hki : k=i <;> by_cases hkj : k=j <;>
    simp_all [rawRaise,rawLower]

theorem raise_other_admissible {cap : I → Nat} (x : Vertex cap) (i j : I)
    (hi : CanRaise x i) (hj : CanRaise x j) (hij : i ≠ j) :
    CanRaise (raise x i hi) j := by
  simpa [CanRaise,raise,rawRaise,Ne.symm hij] using hj

theorem lower_other_admissible {cap : I → Nat} (x : Vertex cap) (i j : I)
    (hi : CanLower x i) (hj : CanLower x j) (hij : i ≠ j) :
    CanLower (lower x i hi) j := by
  simpa [CanLower,lower,rawLower,Ne.symm hij] using hj

theorem raise_commute {cap : I → Nat} (x : Vertex cap) (i j : I)
    (hi : CanRaise x i) (hj : CanRaise x j) (hij : i ≠ j) :
    raise (raise x i hi) j (raise_other_admissible x i j hi hj hij) =
      raise (raise x j hj) i (raise_other_admissible x j i hj hi (Ne.symm hij)) := by
  apply vertex_ext
  intro k
  exact congrFun (rawRaise_commute x.value i j hij) k

theorem lower_commute {cap : I → Nat} (x : Vertex cap) (i j : I)
    (hi : CanLower x i) (hj : CanLower x j) (hij : i ≠ j) :
    lower (lower x i hi) j (lower_other_admissible x i j hi hj hij) =
      lower (lower x j hj) i (lower_other_admissible x j i hj hi (Ne.symm hij)) := by
  apply vertex_ext
  intro k
  exact congrFun (rawLower_commute x.value i j hij) k

#print axioms lower_after_raise
#print axioms raise_after_lower
#print axioms raise_commute
#print axioms lower_commute
end FVLT.ColoredMovesV1
