import Mathlib

/-! Finite group-action counts and diagonal Cartan conjugation. -/

namespace FVLT.LocalCartan

/-- Arithmetic input for the local quadratic-square tests for K = ℚ(√−d)
in Liu's progression. These are congruences of the signed discriminant. -/
theorem progression_residues (d : ℤ) (h : d % 18480 = 9239) :
    (-d) % 8 = 1 ∧ (-d) % 3 = 1 ∧ (-d) % 5 = 1 ∧
      (-d) % 7 = 1 ∧ (-d) % 11 = 1 := by
  have hd := Int.emod_add_mul_ediv d 18480
  omega

section Cartan
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- A Cartan diagonal in the fraction field. Exponents may be negative. -/
def cartan (π : k) (e : ι → ℤ) : Matrix ι ι k := Matrix.diagonal (fun i => π ^ e i)

theorem inverse_cartan (π : k) (hπ : π ≠ 0) (e : ι → ℤ) :
    cartan π e * cartan π (-e) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [cartan, zpow_neg, zpow_ne_zero _ hπ]
  · simp [cartan, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- The orientation is a U a⁻¹. The whole matrix, including both signs of
the root shift, is treated before passing to integral reduction. -/
theorem conjugate_entry (π : k) (hπ : π ≠ 0) (e : ι → ℤ)
    (U : Matrix ι ι k) (i j : ι) :
    (cartan π e * U * cartan π (-e)) i j = π ^ (e i - e j) * U i j := by
  simp only [cartan, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.neg_apply]
  rw [sub_eq_add_neg, zpow_add₀ hπ]
  ring

theorem elementary_unipotent (π : k) (hπ : π ≠ 0) (e : ι → ℤ) (i j : ι) (x : k) :
    cartan π e * (1 + Matrix.single i j x) * cartan π (-e) =
      1 + Matrix.single i j (π ^ (e i - e j) * x) := by
  ext a b
  rw [conjugate_entry π hπ]
  by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases hab : a = b <;>
    simp_all [Matrix.single]

/-- Explicit witness for a factor of π in an upper-cut entry: when U(i,j)
is integral, π^(shift-1) U(i,j) is an integral witness as well. -/
theorem positive_cut_witness (π : k) (hπ : π ≠ 0) (e : ι → ℤ)
    (U : Matrix ι ι k) (i j : ι) (h : 1 ≤ e i - e j) :
    ∃ t : ℕ, (t : ℤ) + 1 = e i - e j ∧
      (cartan π e * U * cartan π (-e)) i j = π * (π ^ t * U i j) := by
  let t := (e i - e j - 1).toNat
  refine ⟨t, by dsimp [t]; omega, ?_⟩
  have he : e i - e j = (t : ℤ) + 1 := by dsimp [t]; omega
  rw [conjugate_entry π hπ, show π ^ (e i - e j) = π ^ t * π by
    calc π ^ (e i - e j) = π ^ ((t : ℤ) + 1) := congrArg (π ^ ·) he
         _ = π ^ t * π := by rw [zpow_add₀ hπ, zpow_natCast, zpow_one]]
  ring

/-- Over an integral model, the entire upper cross-block unipotent conjugates
into the principal reduction kernel. The residue may have characteristic two. -/
theorem cut_reduction {O κ : Type*} [CommRing O] [CommRing κ]
    (inc : O →+* k) (red : O →+* κ) (ϖ : O) (hπ : inc ϖ ≠ 0) (hr : red ϖ = 0)
    (e : ι → ℤ) (N : Matrix ι ι O)
    (hs : ∀ i j, N i j ≠ 0 → 1 ≤ e i - e j) :
    ∃ B : Matrix ι ι O,
      cartan (inc ϖ) e * (1 + N.map inc) * cartan (inc ϖ) (-e) = 1 + B.map inc ∧
      1 + B.map red = 1 := by
  let B : Matrix ι ι O := fun i j => ϖ ^ (e i - e j).toNat * N i j
  refine ⟨B, ?_, ?_⟩
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, inverse_cartan _ hπ]
    congr 1
    ext i j
    rw [conjugate_entry _ hπ]
    change inc ϖ ^ (e i - e j) * inc (N i j) = inc (ϖ ^ (e i - e j).toNat * N i j)
    by_cases h : N i j = 0
    · simp [h]
    · have hd := hs i j h
      have hz : ((e i - e j).toNat : ℤ) = e i - e j := by omega
      simp only [map_mul, map_pow]
      rw [← zpow_natCast, hz]
  · suffices B.map red = 0 by rw [this, add_zero]
    ext i j
    by_cases h : N i j = 0
    · change red (ϖ ^ (e i - e j).toNat * N i j) = 0
      simp [h]
    · have hd := hs i j h
      have hp : (e i - e j).toNat ≠ 0 := by omega
      change red (ϖ ^ (e i - e j).toNat * N i j) = 0
      simp [hr, zero_pow hp]

end Cartan

section Orbit
variable {G X : Type*} [Group G] [MulAction G X]

/-- A transporter to y identifies its fibre with the stabilizer at x. -/
def transporterEquiv (x y : X) (t : G) (ht : t • x = y) :
    {g : G // g • x = y} ≃ MulAction.stabilizer G x where
  toFun g := ⟨t⁻¹ * g, by change (t⁻¹ * g.val) • x = x; rw [mul_smul, g.property, ← ht, inv_smul_smul]⟩
  invFun h := ⟨t * h, by rw [mul_smul, h.property, ht]⟩
  left_inv g := Subtype.ext (by simp)
  right_inv h := Subtype.ext (by simp)

/-- Exact orbit test on a finite flag or any other group set. Counting
transporters weights each reachable accepted point by one stabilizer. -/
noncomputable def acceptedEquiv (x : X) (T : Set X) :
    {g : G // g • x ∈ T} ≃
      (y : {y : X // y ∈ MulAction.orbit G x ∧ y ∈ T}) × {g : G // g • x = y.val} where
  toFun g := ⟨⟨g.val • x, ⟨⟨g.val, rfl⟩, g.property⟩⟩, ⟨g.val, rfl⟩⟩
  invFun a := ⟨a.2.val, a.2.property.symm ▸ a.1.property.2⟩
  left_inv _ := rfl
  right_inv a := by
    obtain ⟨⟨y, hy⟩, g, hg⟩ := a
    change g • x = y at hg
    subst y
    rfl

theorem accepted_count [Finite G] [Finite X] (x : X) (T : Set X) :
    Nat.card {g : G // g • x ∈ T} =
      Nat.card {y : X // y ∈ MulAction.orbit G x ∧ y ∈ T} *
        Nat.card (MulAction.stabilizer G x) := by
  classical
  let Y := {y : X // y ∈ MulAction.orbit G x ∧ y ∈ T}
  let f (y : Y) : {g : G // g • x = y.val} ≃ MulAction.stabilizer G x :=
    transporterEquiv x y.val y.property.1.choose y.property.1.choose_spec
  let E := (acceptedEquiv x T).trans (Equiv.sigmaCongrRight f)
  exact (Nat.card_congr (E.trans (Equiv.sigmaEquivProd _ _))).trans (Nat.card_prod _ _)

/-- Finite quotient normalization with total group mass one. -/
theorem normalized_count [Finite G] [Finite X] (x : X) (T : Set X) :
    (Nat.card {g : G // g • x ∈ T} : ℚ) / Nat.card G =
      (Nat.card {y : X // y ∈ MulAction.orbit G x ∧ y ∈ T} : ℚ) /
        Nat.card (MulAction.orbit G x) := by
  classical
  have hg : Nat.card G = Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) :=
    (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x).symm).trans (Nat.card_prod _ _)
  have hs : (Nat.card (MulAction.stabilizer G x) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer G x)).ne'
  rw [accepted_count, hg]
  push_cast
  field_simp

end Orbit
end FVLT.LocalCartan
