/-
Formal Independence of Euclid's Postulate 4 (Equality of All Right Angles)
and Zeno of Sidon's Critique of Unproved Geometric Assumptions

Pure Lean 4.35.0 (no Mathlib imports, zero `sorry`, standard axioms only).

Historical note:
  Zeno of Sidon (c. 150–75 BCE, preserved by Proclus in *In Euclidem*) critiqued
  Euclid's *Elements* Book I, Proposition 1 for relying on unproved assumptions
  (including that two straight lines cannot share a common sub-segment, and more
  broadly that metric/angle properties are taken for granted). Euclid's Postulate 4
  ("all right angles are equal to one another") is itself an explicit postulate
  assumed without proof from Postulates 1–3, Definition 10, and the Common Notions.

What this module proves formally:
  1. `EuclidWithoutP4`: an abstract plane of rays and angles satisfying Euclid's
     Common Notions (congruence is an equivalence relation + leg symmetry) with
     Euclid's Definition 10 of a right angle, WITHOUT Postulate 4.
  2. `euclideanModel`: standard Euclidean plane on `ℤ²` rays where `Postulate4` HOLDS.
  3. `taxicabModel`: translation-invariant taxicab (`ℓ₁`) rigid-motion plane on `ℤ²`
     rays, where angle congruence is ray-level equivalence (`SameRay`, invariant under
     positive scaling) under the `ℓ₁`-isometry group `D₄`. Both the axis-aligned angle
     `∠(e₁, e₂)` and the diagonal angle `∠(d₁, d₂)` satisfy Euclid Def. 10 via exact
     `ℓ₁`-reflections, yet NO `ℓ₁`-isometry maps one to the other — so `¬ Postulate4`.
  4. `postulate4_independent` & `postulate4_unprovable`:
     Postulate 4 is logically independent of `EuclidWithoutP4` and CANNOT be
     proved without assuming it.
  5. `zeno_segment_sharing_unprovable`: companion Y-junction model showing that
     Euclid's unstated "two straight lines cannot share a common sub-segment"
     (Zeno of Sidon's direct critique of Book I, Prop. 1) is likewise unprovable
     from line-existence and nontriviality alone.
-/

namespace ZenoOfSidon

/-! ### 0. Elementary Integer Square Lemmas (Pure Core) -/

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg] using hmul

private theorem int_sq_pos {a : Int} (h : a ≠ 0) : 0 < a * a := by
  by_cases hp : 0 < a
  · exact Int.mul_pos hp hp
  · have hn : 0 < -a := by omega
    have hmul : 0 < (-a) * (-a) := Int.mul_pos hn hn
    simpa [Int.neg_mul, Int.mul_neg] using hmul

/-! ### 1. Abstract Angle Plane Without Postulate 4 -/

/-- An abstract plane of rays and angles satisfying Euclid's Common Notions
    (congruence is an equivalence relation and symmetric in the two rays of an angle),
    with Euclid's Definition 10 of a right angle, but WITHOUT Postulate 4. -/
structure EuclidWithoutP4 where
  Ray : Type
  neg : Ray → Ray
  neg_neg : ∀ r, neg (neg r) = r
  Cong : (Ray × Ray) → (Ray × Ray) → Prop
  cong_refl : ∀ a, Cong a a
  cong_symm : ∀ {a b}, Cong a b → Cong b a
  cong_trans : ∀ {a b c}, Cong a b → Cong b c → Cong a c
  cong_swap : ∀ r₁ r₂, Cong (r₁, r₂) (r₂, r₁)

namespace EuclidWithoutP4

/-- Supplementary angle of `∠(r₁, r₂)` obtained by extending `r₁` to its opposite ray `neg r₁`. -/
def supp (M : EuclidWithoutP4) (a : M.Ray × M.Ray) : M.Ray × M.Ray :=
  (a.2, M.neg a.1)

/-- Euclid, Book I, Definition 10: an angle is a *right angle* iff it is congruent
    to its own supplementary angle. -/
def IsRightAngle (M : EuclidWithoutP4) (a : M.Ray × M.Ray) : Prop :=
  M.Cong a (M.supp a)

/-- Euclid, Book I, Postulate 4: all right angles are equal (congruent) to one another. -/
def Postulate4 (M : EuclidWithoutP4) : Prop :=
  ∀ a b, M.IsRightAngle a → M.IsRightAngle b → M.Cong a b

end EuclidWithoutP4

/-! ### 2. Exact Integer Plane Vectors & Positive Ray Equivalence -/

/-- Nonzero integer vectors in `ℤ²`, representing rays from a vertex. -/
structure Vec2 where
  x : Int
  y : Int
  nonzero : x ≠ 0 ∨ y ≠ 0

def Vec2.neg (v : Vec2) : Vec2 :=
  ⟨-v.x, -v.y, by
    rcases v.nonzero with hx | hy
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)⟩

theorem Vec2.neg_neg (v : Vec2) : v.neg.neg = v := by
  cases v with
  | mk x y h =>
    simp [Vec2.neg]

/-- Dot product and squared Euclidean norm on `ℤ²`. -/
def dot (u v : Vec2) : Int := u.x * v.x + u.y * v.y
def normSq (u : Vec2) : Int := u.x * u.x + u.y * u.y

theorem normSq_pos (u : Vec2) : 0 < normSq u := by
  unfold normSq
  rcases u.nonzero with hx | hy
  · have h1 : 0 < u.x * u.x := int_sq_pos hx
    have h2 : 0 ≤ u.y * u.y := int_sq_nonneg u.y
    omega
  · have h1 : 0 ≤ u.x * u.x := int_sq_nonneg u.x
    have h2 : 0 < u.y * u.y := int_sq_pos hy
    omega

/-- Two vectors point along the same positive ray iff they are positive rational
    multiples of each other: `u.x * v.y = u.y * v.x ∧ dot u v > 0`. -/
def SameRay (u v : Vec2) : Prop :=
  u.x * v.y = u.y * v.x ∧ 0 < dot u v

theorem sameRay_refl (u : Vec2) : SameRay u u :=
  ⟨Int.mul_comm u.x u.y, normSq_pos u⟩

theorem sameRay_symm {u v : Vec2} (h : SameRay u v) : SameRay v u := by
  refine ⟨?_, ?_⟩
  · have := h.1
    rw [Int.mul_comm v.x u.y, Int.mul_comm v.y u.x]
    exact this.symm
  · have := h.2
    unfold dot at *
    rw [Int.mul_comm v.x u.x, Int.mul_comm v.y u.y]
    exact this

theorem sameRay_trans {u v w : Vec2} (huv : SameRay u v) (hvw : SameRay v w) : SameRay u w := by
  rcases huv with ⟨h1, hd1⟩
  rcases hvw with ⟨h2, hd2⟩
  unfold dot at hd1 hd2
  by_cases hvx : v.x = 0
  · have hvy : v.y ≠ 0 := by rcases v.nonzero with h | h; exact absurd hvx h; exact h
    have hux : u.x = 0 := by
      have : u.x * v.y = 0 := by rw [h1, hvx, Int.mul_zero]
      exact (Int.mul_eq_zero.mp this).resolve_right hvy
    have hwx : w.x = 0 := by
      have : v.y * w.x = 0 := by rw [← h2, hvx, Int.zero_mul]
      exact (Int.mul_eq_zero.mp this).resolve_left hvy
    rw [hux, hvx, Int.zero_mul, Int.zero_add] at hd1
    rw [hvx, hwx, Int.zero_mul, Int.zero_add] at hd2
    refine ⟨by rw [hux, hwx, Int.zero_mul, Int.mul_zero], ?_⟩
    unfold dot
    rw [hux, hwx, Int.zero_mul, Int.zero_add]
    have hmul : 0 < (u.y * v.y) * (v.y * w.y) := Int.mul_pos hd1 hd2
    have hvy2 : 0 < v.y * v.y := int_sq_pos hvy
    have heq : (u.y * v.y) * (v.y * w.y) = (u.y * w.y) * (v.y * v.y) := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    rw [heq] at hmul
    by_cases huw : 0 < u.y * w.y
    · exact huw
    · have hle : u.y * w.y ≤ 0 := by omega
      have : (u.y * w.y) * (v.y * v.y) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
      omega
  · have hcol : (u.x * w.y) * v.x = (u.y * w.x) * v.x := by
      calc
        (u.x * w.y) * v.x = u.x * (v.x * w.y) := by simp only [Int.mul_left_comm, Int.mul_comm]
        _ = u.x * (v.y * w.x) := by rw [h2]
        _ = (u.x * v.y) * w.x := by rw [Int.mul_assoc]
        _ = (u.y * v.x) * w.x := by rw [h1]
        _ = (u.y * w.x) * v.x := by simp only [Int.mul_left_comm, Int.mul_comm]
    have hcol' : u.x * w.y = u.y * w.x := Int.eq_of_mul_eq_mul_right hvx hcol
    refine ⟨hcol', ?_⟩
    unfold dot
    have hnorm : 0 < v.x * v.x + v.y * v.y := normSq_pos v
    have hid : (u.x * v.x + u.y * v.y) * (v.x * w.x + v.y * w.y) =
               (u.x * w.x + u.y * w.y) * (v.x * v.x + v.y * v.y) := by
      have ha : u.x * v.x * (v.y * w.y) = u.y * w.y * (v.x * v.x) := by
        calc
          u.x * v.x * (v.y * w.y) = (u.x * v.y) * (w.y * v.x) := by
            simp only [Int.mul_left_comm, Int.mul_comm]
          _ = (u.y * v.x) * (w.y * v.x) := by rw [h1]
          _ = u.y * w.y * (v.x * v.x) := by simp only [Int.mul_left_comm, Int.mul_comm]
      have hb : u.y * v.y * (v.x * w.x) = u.x * w.x * (v.y * v.y) := by
        calc
          u.y * v.y * (v.x * w.x) = (u.y * v.x) * (w.x * v.y) := by
            simp only [Int.mul_left_comm, Int.mul_comm]
          _ = (u.x * v.y) * (w.x * v.y) := by rw [← h1]
          _ = u.x * w.x * (v.y * v.y) := by simp only [Int.mul_left_comm, Int.mul_comm]
      have hterm1 : u.x * v.x * (v.x * w.x) = u.x * w.x * (v.x * v.x) := by
        simp only [Int.mul_left_comm, Int.mul_comm]
      have hterm4 : u.y * v.y * (v.y * w.y) = u.y * w.y * (v.y * v.y) := by
        simp only [Int.mul_left_comm, Int.mul_comm]
      simp only [Int.mul_add, Int.add_mul]
      omega
    have hmul : 0 < (u.x * v.x + u.y * v.y) * (v.x * w.x + v.y * w.y) := Int.mul_pos hd1 hd2
    rw [hid] at hmul
    by_cases huw : 0 < u.x * w.x + u.y * w.y
    · exact huw
    · have hle : u.x * w.x + u.y * w.y ≤ 0 := by omega
      have : (u.x * w.x + u.y * w.y) * (v.x * v.x + v.y * v.y) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
      omega

/-! ### 3. Model A: The Standard Euclidean Plane (Postulate 4 HOLDS) -/

/-- Exact Euclidean angle congruence on `ℤ²` rays: equal signed cosine squared. -/
def EucCong (a b : Vec2 × Vec2) : Prop :=
  let (u, v) := a
  let (u', v') := b
  (dot u v) * (dot u v) * normSq u' * normSq v' =
    (dot u' v') * (dot u' v') * normSq u * normSq v ∧
  ((0 < dot u v ↔ 0 < dot u' v') ∧ (dot u v < 0 ↔ dot u' v' < 0))

theorem eucCong_refl (a : Vec2 × Vec2) : EucCong a a := by
  rcases a with ⟨u, v⟩
  exact ⟨rfl, ⟨Iff.rfl, Iff.rfl⟩⟩

theorem eucCong_symm {a b : Vec2 × Vec2} (h : EucCong a b) : EucCong b a := by
  rcases a with ⟨u, v⟩
  rcases b with ⟨u', v'⟩
  exact ⟨h.1.symm, ⟨h.2.1.symm, h.2.2.symm⟩⟩

theorem eucCong_trans {a b c : Vec2 × Vec2} (hab : EucCong a b) (hbc : EucCong b c) :
    EucCong a c := by
  rcases a with ⟨u, v⟩
  rcases b with ⟨u', v'⟩
  rcases c with ⟨u'', v''⟩
  refine ⟨?_, ⟨hab.2.1.trans hbc.2.1, hab.2.2.trans hbc.2.2⟩⟩
  have h1 : dot u v * dot u v * normSq u' * normSq v' * (normSq u'' * normSq v'') =
            dot u' v' * dot u' v' * normSq u * normSq v * (normSq u'' * normSq v'') :=
    congrArg (· * (normSq u'' * normSq v'')) hab.1
  have h2 : dot u' v' * dot u' v' * normSq u'' * normSq v'' * (normSq u * normSq v) =
            dot u'' v'' * dot u'' v'' * normSq u' * normSq v' * (normSq u * normSq v) :=
    congrArg (· * (normSq u * normSq v)) hbc.1
  have hpos : normSq u' * normSq v' ≠ 0 := by
    have hmul : 0 < normSq u' * normSq v' := Int.mul_pos (normSq_pos u') (normSq_pos v')
    omega
  have hcomb :
      (dot u v * dot u v * normSq u'' * normSq v'') * (normSq u' * normSq v') =
      (dot u'' v'' * dot u'' v'' * normSq u * normSq v) * (normSq u' * normSq v') := by
    calc
      (dot u v * dot u v * normSq u'' * normSq v'') * (normSq u' * normSq v')
          = dot u v * dot u v * normSq u' * normSq v' * (normSq u'' * normSq v'') := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = dot u' v' * dot u' v' * normSq u * normSq v * (normSq u'' * normSq v'') := h1
      _ = dot u' v' * dot u' v' * normSq u'' * normSq v'' * (normSq u * normSq v) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = dot u'' v'' * dot u'' v'' * normSq u' * normSq v' * (normSq u * normSq v) := h2
      _ = (dot u'' v'' * dot u'' v'' * normSq u * normSq v) * (normSq u' * normSq v') := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  exact Int.eq_of_mul_eq_mul_right hpos hcomb

theorem eucCong_swap (u v : Vec2) : EucCong (u, v) (v, u) := by
  have hd : dot u v = dot v u := by
    unfold dot
    rw [Int.mul_comm u.x v.x, Int.mul_comm u.y v.y]
  refine ⟨?_, ⟨by rw [hd], by rw [hd]⟩⟩
  rw [hd]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

def euclideanModel : EuclidWithoutP4 where
  Ray := Vec2
  neg := Vec2.neg
  neg_neg := Vec2.neg_neg
  Cong := EucCong
  cong_refl := eucCong_refl
  cong_symm := eucCong_symm
  cong_trans := eucCong_trans
  cong_swap := eucCong_swap

theorem dot_neg_right (u v : Vec2) : dot v u.neg = -(dot u v) := by
  unfold dot Vec2.neg
  dsimp
  have h1 : v.x * (-u.x) = -(u.x * v.x) := by rw [Int.mul_neg, Int.mul_comm]
  have h2 : v.y * (-u.y) = -(u.y * v.y) := by rw [Int.mul_neg, Int.mul_comm]
  rw [h1, h2]
  omega

theorem euclidean_right_iff_dot_zero (a : Vec2 × Vec2) :
    euclideanModel.IsRightAngle a ↔ dot a.1 a.2 = 0 := by
  rcases a with ⟨u, v⟩
  dsimp
  constructor
  · intro h
    have hpos : 0 < dot u v ↔ 0 < dot v u.neg := h.2.1
    have hneg : dot u v < 0 ↔ dot v u.neg < 0 := h.2.2
    rw [dot_neg_right] at hpos hneg
    have h1 : ¬ (0 < dot u v) := fun hp => by have := hpos.mp hp; omega
    have h2 : ¬ (dot u v < 0) := fun hn => by have := hneg.mp hn; omega
    omega
  · intro hz
    change EucCong (u, v) (v, u.neg)
    have hz' : dot v u.neg = 0 := by rw [dot_neg_right, hz]; rfl
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · rw [hz, hz']; simp
    · rw [hz, hz']
    · rw [hz, hz']

/-- In the standard Euclidean plane, Euclid's Postulate 4 HOLDS. -/
theorem euclidean_postulate4 : euclideanModel.Postulate4 := by
  intro a b ha hb
  have ha0 : dot a.1 a.2 = 0 := (euclidean_right_iff_dot_zero a).mp ha
  have hb0 : dot b.1 b.2 = 0 := (euclidean_right_iff_dot_zero b).mp hb
  rcases a with ⟨u, v⟩
  rcases b with ⟨u', v'⟩
  dsimp at ha0 hb0
  change EucCong (u, v) (u', v')
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · rw [ha0, hb0]; simp
  · rw [ha0, hb0]
  · rw [ha0, hb0]

/-! ### 4. Model B: The Taxicab (`ℓ₁`) Rigid-Motion Plane (Postulate 4 FAILS!) -/

/-- The 8 linear `ℓ₁`-isometries of `ℤ²` (the dihedral group `D₄` of signed
    coordinate permutations). Every element preserves the taxicab metric
    `d₁(p, q) = |p.x - q.x| + |p.y - q.y|` exactly. -/
inductive D4 where
  | id | rot1 | rot2 | rot3
  | refX | refY | refDiag | refAnti
  deriving DecidableEq

def D4.act (g : D4) (v : Vec2) : Vec2 :=
  match g with
  | .id      => ⟨ v.x,  v.y, v.nonzero⟩
  | .rot1    => ⟨-v.y,  v.x, by rcases v.nonzero with h | h; exact Or.inr h; exact Or.inl (by omega)⟩
  | .rot2    => ⟨-v.x, -v.y, by rcases v.nonzero with h | h; exact Or.inl (by omega); exact Or.inr (by omega)⟩
  | .rot3    => ⟨ v.y, -v.x, by rcases v.nonzero with h | h; exact Or.inr (by omega); exact Or.inl h⟩
  | .refX    => ⟨ v.x, -v.y, by rcases v.nonzero with h | h; exact Or.inl h; exact Or.inr (by omega)⟩
  | .refY    => ⟨-v.x,  v.y, by rcases v.nonzero with h | h; exact Or.inl (by omega); exact Or.inr h⟩
  | .refDiag => ⟨ v.y,  v.x, by rcases v.nonzero with h | h; exact Or.inr h; exact Or.inl h⟩
  | .refAnti => ⟨-v.y, -v.x, by rcases v.nonzero with h | h; exact Or.inr (by omega); exact Or.inl (by omega)⟩

def D4.inv : D4 → D4
  | .id      => .id
  | .rot1    => .rot3
  | .rot2    => .rot2
  | .rot3    => .rot1
  | .refX    => .refX
  | .refY    => .refY
  | .refDiag => .refDiag
  | .refAnti => .refAnti

def D4.mul : D4 → D4 → D4
  | .id,      h => h
  | .rot1,    .id      => .rot1
  | .rot1,    .rot1    => .rot2
  | .rot1,    .rot2    => .rot3
  | .rot1,    .rot3    => .id
  | .rot1,    .refX    => .refDiag
  | .rot1,    .refY    => .refAnti
  | .rot1,    .refDiag => .refY
  | .rot1,    .refAnti => .refX
  | .rot2,    .id      => .rot2
  | .rot2,    .rot1    => .rot3
  | .rot2,    .rot2    => .id
  | .rot2,    .rot3    => .rot1
  | .rot2,    .refX    => .refY
  | .rot2,    .refY    => .refX
  | .rot2,    .refDiag => .refAnti
  | .rot2,    .refAnti => .refDiag
  | .rot3,    .id      => .rot3
  | .rot3,    .rot1    => .id
  | .rot3,    .rot2    => .rot1
  | .rot3,    .rot3    => .rot2
  | .rot3,    .refX    => .refAnti
  | .rot3,    .refY    => .refDiag
  | .rot3,    .refDiag => .refX
  | .rot3,    .refAnti => .refY
  | .refX,    .id      => .refX
  | .refX,    .rot1    => .refAnti
  | .refX,    .rot2    => .refY
  | .refX,    .rot3    => .refDiag
  | .refX,    .refX    => .id
  | .refX,    .refY    => .rot2
  | .refX,    .refDiag => .rot3
  | .refX,    .refAnti => .rot1
  | .refY,    .id      => .refY
  | .refY,    .rot1    => .refDiag
  | .refY,    .rot2    => .refX
  | .refY,    .rot3    => .refAnti
  | .refY,    .refX    => .rot2
  | .refY,    .refY    => .id
  | .refY,    .refDiag => .rot1
  | .refY,    .refAnti => .rot3
  | .refDiag, .id      => .refDiag
  | .refDiag, .rot1    => .refX
  | .refDiag, .rot2    => .refAnti
  | .refDiag, .rot3    => .refY
  | .refDiag, .refX    => .rot1
  | .refDiag, .refY    => .rot3
  | .refDiag, .refDiag => .id
  | .refDiag, .refAnti => .rot2
  | .refAnti, .id      => .refAnti
  | .refAnti, .rot1    => .refY
  | .refAnti, .rot2    => .refDiag
  | .refAnti, .rot3    => .refX
  | .refAnti, .refX    => .rot3
  | .refAnti, .refY    => .rot1
  | .refAnti, .refDiag => .rot2
  | .refAnti, .refAnti => .id

theorem D4.act_id (v : Vec2) : D4.id.act v = v := by
  cases v; rfl

theorem D4.act_inv (g : D4) (v : Vec2) : g.inv.act (g.act v) = v := by
  cases g <;> cases v <;> simp [D4.inv, D4.act]

theorem D4.act_mul (g h : D4) (v : Vec2) : (g.mul h).act v = g.act (h.act v) := by
  cases g <;> cases h <;> cases v <;> simp [D4.mul, D4.act]

/-- Every element of `D₄` preserves the taxicab norm `|x| + |y|`. -/
theorem D4.preserves_l1 (g : D4) (v : Vec2) :
    (g.act v).x.natAbs + (g.act v).y.natAbs = v.x.natAbs + v.y.natAbs := by
  cases g <;> cases v <;> simp [D4.act, Int.natAbs_neg, Nat.add_comm]

/-- Every element of `D₄` preserves positive ray equivalence `SameRay`. -/
theorem D4.preserves_sameRay (g : D4) {u v : Vec2} (h : SameRay u v) :
    SameRay (g.act u) (g.act v) := by
  rcases h with ⟨hcol, hdot⟩
  unfold dot at hdot
  cases u with
  | mk ux uy _ =>
    cases v with
    | mk vx vy _ =>
      dsimp at hcol hdot
      cases g <;> simp only [SameRay, D4.act, dot]
      · exact ⟨hcol, hdot⟩
      · exact ⟨by simp only [Int.neg_mul, Int.mul_neg]; exact congrArg (- ·) hcol.symm,
               by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; rw [Int.add_comm]; exact hdot⟩
      · exact ⟨by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; exact hcol,
               by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; exact hdot⟩
      · exact ⟨by simp only [Int.neg_mul, Int.mul_neg]; exact congrArg (- ·) hcol.symm,
               by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; rw [Int.add_comm]; exact hdot⟩
      · exact ⟨by simp only [Int.neg_mul, Int.mul_neg]; exact congrArg (- ·) hcol,
               by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; exact hdot⟩
      · exact ⟨by simp only [Int.neg_mul, Int.mul_neg]; exact congrArg (- ·) hcol,
               by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; exact hdot⟩
      · exact ⟨hcol.symm,
               by rw [Int.add_comm]; exact hdot⟩
      · exact ⟨by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; exact hcol.symm,
               by simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]; rw [Int.add_comm]; exact hdot⟩

/-- Axis-aligned rays (`x = 0 ∨ y = 0`) are preserved by `D₄` and by `SameRay`. -/
theorem D4.preserves_axis (g : D4) (v : Vec2) (h : v.x = 0 ∨ v.y = 0) :
    (g.act v).x = 0 ∨ (g.act v).y = 0 := by
  cases v with
  | mk vx vy _ =>
    dsimp at h
    cases g <;> simp only [D4.act] <;> rcases h with hx | hy
    · exact Or.inl hx
    · exact Or.inr hy
    · exact Or.inr hx
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl hy
    · exact Or.inl hx
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr hy
    · exact Or.inr hx
    · exact Or.inl hy
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

theorem sameRay_preserves_axis {u v : Vec2} (h : SameRay u v) (ha : u.x = 0 ∨ u.y = 0) :
    v.x = 0 ∨ v.y = 0 := by
  rcases h with ⟨hcol, _⟩
  rcases ha with hx | hy
  · have huy : u.y ≠ 0 := by rcases u.nonzero with h' | h'; exact absurd hx h'; exact h'
    have : u.y * v.x = 0 := by rw [← hcol, hx, Int.zero_mul]
    exact Or.inl ((Int.mul_eq_zero.mp this).resolve_left huy)
  · have hux : u.x ≠ 0 := by rcases u.nonzero with h' | h'; exact h'; exact absurd hy h'
    have : u.x * v.y = 0 := by rw [hcol, hy, Int.zero_mul]
    exact Or.inr ((Int.mul_eq_zero.mp this).resolve_left hux)

/-- Taxicab (`ℓ₁`) ray-level angle congruence: two angles at a vertex are congruent iff
    some `ℓ₁`-isometry `g ∈ D₄` maps the unordered pair of positive rays of the first
    to the unordered pair of positive rays of the second (invariant under positive scaling!). -/
def TaxicabCong (a b : Vec2 × Vec2) : Prop :=
  ∃ g : D4,
    (SameRay (g.act a.1) b.1 ∧ SameRay (g.act a.2) b.2) ∨
    (SameRay (g.act a.1) b.2 ∧ SameRay (g.act a.2) b.1)

theorem taxicabCong_refl (a : Vec2 × Vec2) : TaxicabCong a a :=
  ⟨.id, Or.inl ⟨by rw [D4.act_id]; exact sameRay_refl a.1,
                by rw [D4.act_id]; exact sameRay_refl a.2⟩⟩

theorem taxicabCong_symm {a b : Vec2 × Vec2} (h : TaxicabCong a b) : TaxicabCong b a := by
  rcases h with ⟨g, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · refine ⟨g.inv, Or.inl ⟨?_, ?_⟩⟩
    · have := D4.preserves_sameRay g.inv h1; rw [D4.act_inv] at this; exact sameRay_symm this
    · have := D4.preserves_sameRay g.inv h2; rw [D4.act_inv] at this; exact sameRay_symm this
  · refine ⟨g.inv, Or.inr ⟨?_, ?_⟩⟩
    · have := D4.preserves_sameRay g.inv h2; rw [D4.act_inv] at this; exact sameRay_symm this
    · have := D4.preserves_sameRay g.inv h1; rw [D4.act_inv] at this; exact sameRay_symm this

theorem taxicabCong_trans {a b c : Vec2 × Vec2} (hab : TaxicabCong a b) (hbc : TaxicabCong b c) :
    TaxicabCong a c := by
  rcases hab with ⟨g, ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩⟩
  · rcases hbc with ⟨h, ⟨hh1, hh2⟩ | ⟨hh1, hh2⟩⟩
    · refine ⟨h.mul g, Or.inl ⟨?_, ?_⟩⟩
      · rw [D4.act_mul]; exact sameRay_trans (D4.preserves_sameRay h hg1) hh1
      · rw [D4.act_mul]; exact sameRay_trans (D4.preserves_sameRay h hg2) hh2
    · refine ⟨h.mul g, Or.inr ⟨?_, ?_⟩⟩
      · rw [D4.act_mul]; exact sameRay_trans (D4.preserves_sameRay h hg1) hh1
      · rw [D4.act_mul]; exact sameRay_trans (D4.preserves_sameRay h hg2) hh2
  · rcases hbc with ⟨h, ⟨hh1, hh2⟩ | ⟨hh1, hh2⟩⟩
    · refine ⟨h.mul g, Or.inr ⟨?_, ?_⟩⟩
      · rw [D4.act_mul]; exact sameRay_trans (D4.preserves_sameRay h hg1) hh2
      · rw [D4.act_mul]; exact sameRay_trans (D4.preserves_sameRay h hg2) hh1
    · refine ⟨h.mul g, Or.inl ⟨?_, ?_⟩⟩
      · rw [D4.act_mul]; exact sameRay_trans (D4.preserves_sameRay h hg1) hh2
      · rw [D4.act_mul]; exact sameRay_trans (D4.preserves_sameRay h hg2) hh1

theorem taxicabCong_swap (u v : Vec2) : TaxicabCong (u, v) (v, u) :=
  ⟨.id, Or.inr ⟨by rw [D4.act_id]; exact sameRay_refl u,
                by rw [D4.act_id]; exact sameRay_refl v⟩⟩

def taxicabModel : EuclidWithoutP4 where
  Ray := Vec2
  neg := Vec2.neg
  neg_neg := Vec2.neg_neg
  Cong := TaxicabCong
  cong_refl := taxicabCong_refl
  cong_symm := taxicabCong_symm
  cong_trans := taxicabCong_trans
  cong_swap := taxicabCong_swap

/-- Axis-aligned rays `e₁ = (1, 0)` and `e₂ = (0, 1)`. -/
def e1 : Vec2 := ⟨1, 0, Or.inl (by decide)⟩
def e2 : Vec2 := ⟨0, 1, Or.inr (by decide)⟩

/-- Diagonal rays `d₁ = (1, 1)` and `d₂ = (-1, 1)`. -/
def d1 : Vec2 := ⟨1, 1, Or.inl (by decide)⟩
def d2 : Vec2 := ⟨-1, 1, Or.inl (by decide)⟩

/-- Witness 1: the axis-aligned angle `∠(e₁, e₂)` is a right angle (Euclid Def. 10)
    in the taxicab plane, via the exact `ℓ₁`-reflection `refY : (x, y) ↦ (-x, y)`. -/
theorem axis_is_right : taxicabModel.IsRightAngle (e1, e2) := by
  refine ⟨.refY, Or.inr ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩⟩

/-- Witness 2: the diagonal angle `∠(d₁, d₂)` is ALSO a right angle (Euclid Def. 10)
    in the taxicab plane, via the exact `ℓ₁`-reflection `refAnti : (x, y) ↦ (-y, -x)`. -/
theorem diag_is_right : taxicabModel.IsRightAngle (d1, d2) := by
  refine ⟨.refAnti, Or.inr ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩⟩

/-- Obstruction (ray-level, invariant under positive scaling!):
    Every `ℓ₁`-isometry `g ∈ D₄` maps axis-aligned rays (`x = 0 ∨ y = 0`) only to
    axis-aligned rays, whereas both `d₁ = (1, 1)` and `d₂ = (-1, 1)` have both
    coordinates nonzero. Hence NO `ℓ₁`-isometry maps `∠(e₁, e₂)` to `∠(d₁, d₂)`. -/
theorem axis_not_cong_diag : ¬ taxicabModel.Cong (e1, e2) (d1, d2) := by
  rintro ⟨g, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · have hax : (g.act e1).x = 0 ∨ (g.act e1).y = 0 := D4.preserves_axis g e1 (Or.inr rfl)
    have hd : d1.x = 0 ∨ d1.y = 0 := sameRay_preserves_axis h1 hax
    rcases hd with h | h <;> simp [d1] at h
  · have hax : (g.act e1).x = 0 ∨ (g.act e1).y = 0 := D4.preserves_axis g e1 (Or.inr rfl)
    have hd : d2.x = 0 ∨ d2.y = 0 := sameRay_preserves_axis h1 hax
    rcases hd with h | h <;> simp [d2] at h

/-- Therefore Euclid's Postulate 4 FAILS in the taxicab rigid-motion plane. -/
theorem taxicab_not_postulate4 : ¬ taxicabModel.Postulate4 := by
  intro hp4
  exact axis_not_cong_diag (hp4 (e1, e2) (d1, d2) axis_is_right diag_is_right)

/-! ### 5. Main Independence Theorems (Right Angle Equality Was Assumed Without Proof) -/

/-- Euclid's Postulate 4 ("all right angles are equal") is logically independent of
    the remaining angle/congruence axioms (`EuclidWithoutP4`): it holds in the
    Euclidean plane and fails in the taxicab rigid-motion plane. -/
theorem postulate4_independent :
    (∃ M : EuclidWithoutP4, M.Postulate4) ∧
    (∃ M : EuclidWithoutP4, ¬ M.Postulate4) :=
  ⟨⟨euclideanModel, euclidean_postulate4⟩, ⟨taxicabModel, taxicab_not_postulate4⟩⟩

/-- Postulate 4 cannot be proved from `EuclidWithoutP4` alone. -/
theorem postulate4_unprovable : ¬ (∀ M : EuclidWithoutP4, M.Postulate4) := by
  intro hall
  exact taxicab_not_postulate4 (hall taxicabModel)

/-! ### 6. Companion: Zeno of Sidon's Segment-Sharing Critique (Book I, Prop. 1) -/

/-- A minimal incidence space with line existence (Postulate 1) and nontrivial lines,
    WITHOUT the unstated assumption that two distinct lines cannot share a sub-segment. -/
structure LineSystem where
  Pt : Type
  Line : Type
  On : Pt → Line → Prop
  postulate1 : ∀ p q : Pt, ∃ l : Line, On p l ∧ On q l
  nontrivial : ∀ l : Line, ∃ p q : Pt, p ≠ q ∧ On p l ∧ On q l

/-- Zeno's missing axiom: two distinct lines share at most one point (cannot share a segment). -/
def LineSystem.NoSegmentSharing (L : LineSystem) : Prop :=
  ∀ l₁ l₂ : L.Line, ∀ p q : L.Pt,
    p ≠ q → L.On p l₁ → L.On q l₁ → L.On p l₂ → L.On q l₂ → l₁ = l₂

/-- Concrete Y-junction countermodel: 4 points `{a, b, c, d}` and two "straight lines"
    that share the common sub-segment `{a, b}` before branching to `c` and `d`. -/
inductive YPt | a | b | c | d deriving DecidableEq
inductive YLine | leftBranch | rightBranch | cross deriving DecidableEq

def yOn : YPt → YLine → Prop
  | .a, .leftBranch  => True
  | .b, .leftBranch  => True
  | .c, .leftBranch  => True
  | .d, .leftBranch  => False
  | .a, .rightBranch => True
  | .b, .rightBranch => True
  | .c, .rightBranch => False
  | .d, .rightBranch => True
  | .a, .cross       => False
  | .b, .cross       => False
  | .c, .cross       => True
  | .d, .cross       => True

def zenoYModel : LineSystem where
  Pt := YPt
  Line := YLine
  On := yOn
  postulate1 := by
    intro p q
    cases p <;> cases q
    · exact ⟨.leftBranch, trivial, trivial⟩
    · exact ⟨.leftBranch, trivial, trivial⟩
    · exact ⟨.leftBranch, trivial, trivial⟩
    · exact ⟨.rightBranch, trivial, trivial⟩
    · exact ⟨.leftBranch, trivial, trivial⟩
    · exact ⟨.leftBranch, trivial, trivial⟩
    · exact ⟨.leftBranch, trivial, trivial⟩
    · exact ⟨.rightBranch, trivial, trivial⟩
    · exact ⟨.leftBranch, trivial, trivial⟩
    · exact ⟨.leftBranch, trivial, trivial⟩
    · exact ⟨.leftBranch, trivial, trivial⟩
    · exact ⟨.cross, trivial, trivial⟩
    · exact ⟨.rightBranch, trivial, trivial⟩
    · exact ⟨.rightBranch, trivial, trivial⟩
    · exact ⟨.cross, trivial, trivial⟩
    · exact ⟨.rightBranch, trivial, trivial⟩
  nontrivial := by
    intro l
    cases l
    · exact ⟨.a, .b, (fun h => by cases h), trivial, trivial⟩
    · exact ⟨.a, .b, (fun h => by cases h), trivial, trivial⟩
    · exact ⟨.c, .d, (fun h => by cases h), trivial, trivial⟩

/-- Zeno of Sidon's Gap 2: `NoSegmentSharing` cannot be proved from `LineSystem` alone. -/
theorem zeno_segment_sharing_unprovable : ¬ (∀ L : LineSystem, L.NoSegmentSharing) := by
  intro hall
  have h := hall zenoYModel .leftBranch .rightBranch .a .b
    (fun h => by cases h) trivial trivial trivial trivial
  cases h

end ZenoOfSidon
