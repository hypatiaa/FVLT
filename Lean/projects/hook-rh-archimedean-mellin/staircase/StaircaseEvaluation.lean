import QRLeadingMinor
import Mathlib.Algebra.MvPolynomial.Eval

open scoped BigOperators

namespace HookRH.ActualStaircase

variable {K : Type*} [CommRing K]

/-- The height multiplicities of the negative staircase. -/
def multiplicity (q B D h : ℕ) : ℕ :=
  if h = q then B else if h < q then D else 0

/-- The leading square block of the required size. The column number in
the assignment is a natural number, as in the upstream polynomial variables. -/
def activeBlock {N q : ℕ} (A : Fin N → ℕ → K) (hq : q ≤ N) :
    Matrix (Fin q) (Fin q) K :=
  Matrix.of fun i j => A (Fin.castLE hq i) j.val

/-- The determinant read at height `h`. Only heights within the ambient rank enter. -/
noncomputable def siteMinor {N : ℕ} (A : Fin N → ℕ → K) (h : ℕ) : K :=
  if hh : h ≤ N then (activeBlock A hh).det else 1

@[simp]
theorem siteMinor_zero {N : ℕ} (A : Fin N → ℕ → K) : siteMinor A 0 = 1 := by
  simp [siteMinor, Matrix.det_isEmpty]

theorem siteMinor_leadingBlock {N q h : ℕ} (A : Fin N → ℕ → K) (hq : q ≤ N)
    (hh : h ≤ q) :
    siteMinor A h = (Archimedean.leadingBlock (activeBlock A hq) hh).det := by
  have hN : h ≤ N := hh.trans hq
  rw [siteMinor, dite_eq_left hN]
  rfl

/-- Supply the polynomial variables from a square ambient matrix. Columns
outside that matrix can be set to zero because the polynomial never reads them. -/
def squareAssignment {N : ℕ} (M : Matrix (Fin N) (Fin N) K) : Fin N → ℕ → K :=
  fun i j => if hj : j < N then M i ⟨j, hj⟩ else 0

theorem activeBlock_squareAssignment {N q : ℕ} (M : Matrix (Fin N) (Fin N) K) (hq : q ≤ N) :
    activeBlock (squareAssignment M) hq = Archimedean.leadingBlock M hq := by
  ext i j
  have hj : j.val < N := j.isLt.trans_le hq
  simp [activeBlock, squareAssignment, Archimedean.leadingBlock, hj]
  rfl

private theorem properHeights_reindex {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∏ h ∈ Finset.Ioo 0 (n + 1), f h) =
      ∏ j ∈ Finset.Iio (Fin.last n), f (j.val + 1) := by
  refine Finset.prod_bij (fun h hh => ⟨h - 1, ?_⟩) ?_ ?_ ?_ ?_
  · have := (Finset.mem_Ioo.mp hh).2
    omega
  · intro h hh
    have hh' := Finset.mem_Ioo.mp hh
    rw [Finset.mem_Iio]
    change h - 1 < n
    omega
  · intro a ha b hb hab
    have he := congrArg Fin.val hab
    have := (Finset.mem_Ioo.mp ha).1
    have := (Finset.mem_Ioo.mp hb).1
    change a - 1 = b - 1 at he
    omega
  · intro j hj
    have hj' : j < Fin.last n := Finset.mem_Iio.mp hj
    change j.val < n at hj'
    refine ⟨j.val + 1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
    apply Fin.ext
    change j.val + 1 - 1 = j.val
    omega
  · intro h hh
    have := (Finset.mem_Ioo.mp hh).1
    congr 1
    change h = h - 1 + 1
    omega

private theorem heights_split {M : Type*} [CommMonoid M] (N q B D : ℕ) (hq : q < N)
    (f : ℕ → M) (hf : f 0 = 1) :
    (∏ h : Fin N, f h.val ^ multiplicity q B D h.val) =
      f q ^ B * ∏ h ∈ Finset.Ioo 0 q, f h ^ D := by
  rw [← Finset.prod_range (n := N) (fun h => f h ^ multiplicity q B D h)]
  let s : Finset ℕ := insert q (Finset.Ioo 0 q)
  have hsub : s ⊆ Finset.range N := by
    intro h hh
    rcases Finset.mem_insert.mp hh with rfl | hh
    · exact Finset.mem_range.mpr hq
    · exact Finset.mem_range.mpr ((Finset.mem_Ioo.mp hh).2.trans hq)
  have hreduce :
      (∏ h ∈ s, f h ^ multiplicity q B D h) =
        ∏ h ∈ Finset.range N, f h ^ multiplicity q B D h := by
    apply Finset.prod_subset hsub
    intro h _ hh
    by_cases hzero : h = 0
    · simp [hzero, hf]
    · have hneq : h ≠ q := fun he => hh (Finset.mem_insert.mpr (Or.inl he))
      have hnlt : ¬ h < q := fun hlt =>
        hh (Finset.mem_insert.mpr (Or.inr (Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hzero, hlt⟩)))
      simp [multiplicity, hneq, hnlt]
  rw [← hreduce]
  dsimp [s]
  rw [Finset.prod_insert (by simp)]
  simp only [multiplicity]
  congr 1
  apply Finset.prod_congr rfl
  intro h hh
  have hlt := (Finset.mem_Ioo.mp hh).2
  rw [ite_eq_right (Nat.ne_of_lt hlt), ite_eq_left hlt]

theorem siteProduct_eq_staircasePoly {N n : ℕ} (A : Fin N → ℕ → K)
    (hn : n + 1 < N) (B D : ℕ) :
    (∏ h : Fin N, siteMinor A h.val ^ multiplicity (n + 1) B D h.val) =
      Archimedean.staircasePoly (activeBlock A hn.le) B D := by
  rw [heights_split _ _ _ _ hn (siteMinor A) (siteMinor_zero A),
    properHeights_reindex n (fun h => siteMinor A h ^ D)]
  unfold Archimedean.staircasePoly
  have hfull : siteMinor A (n + 1) = (activeBlock A hn.le).det := by
    rw [siteMinor, dite_eq_left hn.le]
  rw [hfull]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [siteMinor_leadingBlock A hn.le j.isLt]

/-- Every height-zero term is the determinant of the empty matrix and is one. -/
theorem siteProduct_at_zero {N : ℕ} (A : Fin N → ℕ → K) (B D : ℕ) :
    (∏ h : Fin N, siteMinor A h.val ^ multiplicity 0 B D h.val) = 1 := by
  apply Finset.prod_eq_one
  intro h _
  by_cases hh : h.val = 0
  · simp [hh]
  · simp [multiplicity, hh]

end HookRH.ActualStaircase
