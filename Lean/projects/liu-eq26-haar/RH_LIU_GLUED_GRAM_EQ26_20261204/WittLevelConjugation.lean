import OrbitalJointSupport

/-! Liu §13.2: invariance of the consecutive root coordinates under the definite middle block. -/

open LiuOrbitalStep
open scoped Matrix BigOperators

namespace LiuOrbitalSupport

variable {R : Type*} {n m : ℕ} [CommRing R]

abbrev B12 (M : WittMatrix R n m) := M.submatrix Sum.inl (Sum.inr ∘ Sum.inl)

private theorem middle_mul_upper [StarRing R] (L : Matrix (Fin m) (Fin m) R) (u : WittUpper R n m) :
    middleOnly L * u.matrix = block3 u.A u.B u.C 0 L (L*u.D) 0 0 u.E := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [middleOnly, WittUpper.matrix, upperWitt, block3, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']

private theorem mul_middle (L : Matrix (Fin m) (Fin m) R)
    (A C E : Square R n) (B : Matrix (Fin n) (Fin m) R)
    (S : Matrix (Fin m) (Fin m) R) (D : Matrix (Fin m) (Fin n) R) :
    block3 A B C 0 S D 0 0 E * middleOnly L = block3 A (B*L) C 0 (S*L) D 0 0 E := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [middleOnly, block3, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Finset.sum_ite_eq']

theorem middleOnly_headMiddle (L : Matrix (Fin m) (Fin m) R) (P Q : Square R n) :
    middleOnly L * headMiddle P Q 1 = headMiddle P Q L := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [middleOnly, headMiddle, block3, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem middleOnly_commutes_head (L : Matrix (Fin m) (Fin m) R) (P Q : Square R n) :
    Commute (middleOnly L) (headMiddle P Q 1) :=
  (middleOnly_headMiddle L P Q).trans (headMiddle_middleOnly P Q L).symm

section PositiveRank

/-- The simple-root sum on the flag `e₀,…,eᵣ,z`: consecutive isotropic coefficients and the
last coefficient of the middle column `z`. -/
def simpleRootSum (z : Fin m → R) (M : WittMatrix R (n+1) m) : R :=
  (∑ i : Fin n, B11 M i.castSucc i.succ) + (B12 M *ᵥ z) (Fin.last n)

variable [StarRing R]

def WittUpper.middleConjugate (u : WittUpper R n m) (L Linv : Matrix (Fin m) (Fin m) R) :
    WittUpper R n m := {u with B := u.B * Linv, D := L * u.D}

theorem upperWitt_middle_conjugate (u : WittUpper R n m) (L Linv : Matrix (Fin m) (Fin m) R)
    (h : L*Linv = 1) : middleOnly L * u.matrix * middleOnly Linv =
      (u.middleConjugate L Linv).matrix := by
  rw [middle_mul_upper, mul_middle, h]
  rfl

omit [StarRing R] in
theorem simpleRootSum_middle_conjugate (z : Fin m → R) (u : WittUpper R (n+1) m)
    (L Linv : Matrix (Fin m) (Fin m) R) (hz : Linv *ᵥ z = z) :
    simpleRootSum z (u.middleConjugate L Linv).matrix = simpleRootSum z u.matrix := by
  change (∑ i : Fin n, u.A i.castSucc i.succ) + ((u.B * Linv) *ᵥ z) (Fin.last n) =
    (∑ i : Fin n, u.A i.castSucc i.succ) + (u.B *ᵥ z) (Fin.last n)
  rw [← Matrix.mulVec_mulVec, hz]

omit [StarRing R] in
theorem middleOnly_eq_one (L : Matrix (Fin m) (Fin m) R)
    (h : (middleOnly L : WittMatrix R n m) = 1) : L = 1 := by
  have hh := congrArg B22 h
  change L = B22 (1 : WittMatrix R n m) at hh
  rw [hh]
  ext i j
  simp [Matrix.submatrix_apply, B22, Matrix.one_apply]

variable {G : Type*} [Group G]

/-- A middle element and its inverse preserve the literal unitriangular blocks and the
consecutive root functional. `hU` identifies the actual unipotent subgroup in the Witt basis. -/
theorem witt_level_conj (ρ : G →* WittMatrix R (n+1) m) (U : Subgroup G)
    (hU : ∀ u, u ∈ U ↔ ∃ b : WittUpper R (n+1) m,
      ρ u = b.matrix ∧ LowerUnitriangular b.E ∧ UpperUnitriangular b.A)
    (z : Fin m → R) (k : G) (L Linv : Matrix (Fin m) (Fin m) R)
    (hk : ρ k = middleOnly L) (hki : ρ k⁻¹ = middleOnly Linv)
    (hz : L *ᵥ z = z) (hzi : Linv *ᵥ z = z) :
    (∀ u : G, k*u*k⁻¹ ∈ U ↔ u ∈ U) ∧
      ∀ u ∈ U, simpleRootSum z (ρ (k*u*k⁻¹)) = simpleRootSum z (ρ u) := by
  have mulEq (g : G) (X Y : Matrix (Fin m) (Fin m) R)
      (hg : ρ g = middleOnly X) (hgi : ρ g⁻¹ = middleOnly Y) : X*Y = 1 := by
    apply middleOnly_eq_one (n := n+1)
    rw [← middleOnly_mul, ← hg, ← hgi, ← map_mul, mul_inv_cancel, map_one]
  have transport (g : G) (X Y : Matrix (Fin m) (Fin m) R)
      (hg : ρ g = middleOnly X) (hgi : ρ g⁻¹ = middleOnly Y) (hy : Y *ᵥ z = z)
      (u : G) (hu : u ∈ U) : g*u*g⁻¹ ∈ U ∧
      simpleRootSum z (ρ (g*u*g⁻¹)) = simpleRootSum z (ρ u) := by
    obtain ⟨b, hb, hE, hA⟩ := (hU u).mp hu
    have eq : ρ (g*u*g⁻¹) = (b.middleConjugate X Y).matrix := by
      rw [map_mul, map_mul, hg, hb, hgi, upperWitt_middle_conjugate _ _ _ (mulEq g X Y hg hgi)]
    refine ⟨(hU _).mpr ⟨b.middleConjugate X Y, eq, hE, hA⟩, ?_⟩
    rw [eq, hb, simpleRootSum_middle_conjugate _ _ _ _ hy]
  refine ⟨fun u => ⟨?_, fun hu => (transport k L Linv hk hki hzi u hu).1⟩,
    fun u hu => (transport k L Linv hk hki hzi u hu).2⟩
  intro hu
  have eq : ρ (k⁻¹)⁻¹ = middleOnly L := by simpa only [inv_inv] using hk
  have h := (transport k⁻¹ Linv L hki eq hz _ hu).1
  rwa [inv_inv, show k⁻¹ * (k*u*k⁻¹) * k = u by group] at h

#print axioms witt_level_conj

end PositiveRank

end LiuOrbitalSupport
