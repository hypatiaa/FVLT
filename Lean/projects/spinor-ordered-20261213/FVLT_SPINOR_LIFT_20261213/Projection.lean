import WholeBand

/-! The whole-band lift as a genuine idempotent block operator. The tensor
destination already occurs among the indexed cofactors. The column for it
is an identity operator, even though its own signed source signal is zero. -/
namespace FVLT.CofactorLift
open ClippedFaces720720 Windows Finset Matrix SquarefreeBandClip
local notation "μ" => ArithmeticFunction.moebius

theorem carrier_unit {X n : ℕ} (h : X / 2 < n ∧ n ≤ X) :
    carrier X n = 1 := by
  have h0 : divisor 0 = 1 := rfl
  have h1 : ∀ d : Vertex, d ≠ 0 → 5 ≤ divisor d := by decide
  have hu : pull (addFace 0) = 1 := by
    have he : ∀ d : Vertex, addFace 0 d = some d := by decide
    ext i j
    simp [pull, he, Matrix.one_apply]
  rw [carrier, sum_eq_single 0]
  · simp [active,h0,h,hu]
  · intro d _ hd
    have he : ¬ active X n d := by
      intro ha
      have := Nat.mul_le_mul_left n (h1 d hd)
      unfold active at ha
      omega
    simp [he]
  · simp

def project (X n : ℕ) : Blocks ℕ :=
  fun i j => if i = n then carrier X j else 0

theorem project_comm (X n : ℕ) : Comm (project X n) := by
  intro i j c
  by_cases h : i = n <;> simp [project,h,carrier_comm]

theorem project_narrow {X n : ℕ} (hn : X / 2 < n ∧ n ≤ X) :
    Narrow id (project X n) := by
  intro i j u v h
  by_cases e : i = n
  · subst i
    rw [project, ite_eq_left rfl]
    by_contra ha
    exact (carrier_width hn j u v ha).2.not_ge h
  · simp [project,e]

def multiplyOn (S : Finset ℕ) (A B : Blocks ℕ) : Blocks ℕ :=
  fun i j => ∑ k ∈ S, A i k * B k j

theorem project_bit {X n : ℕ} {S : Finset ℕ}
    (hn : X / 2 < n ∧ n ≤ X) (hs : n ∈ S) :
    multiplyOn S (project X n) (project X n) = project X n := by
  funext i j
  rw [multiplyOn, Finset.sum_eq_single n]
  · by_cases h : i = n <;> simp [project,h,carrier_unit hn]
  · intro k _ hk
    simp [project,hk]
  · simp [hs]

theorem project_band (X n : ℕ) :
    (∑ m ∈ coreIndices X 5005, project X n n m * signal X m) 0 15 =
      ∑ q ∈ band X, μ q := by
  simpa only [project, ↓reduceIte] using read_whole_band X

theorem square_bit :
    multiplyOn (coreIndices 720720 5005) (project 720720 (601^2))
      (project 720720 (601^2)) = project 720720 (601^2) ∧
    signal 720720 (601^2) = 0 ∧
    (project 720720 (601^2) (601^2) 60013 * signal 720720 60013) 0 15 = 2 := by
  obtain ⟨h1,h2,h3,_,h5⟩ := square_sink
  have hs : (601:ℕ)^2 ∈ coreIndices 720720 5005 := by
    rw [coreIndices, mem_filter, mem_range]
    decide
  exact ⟨project_bit ⟨h1,h2⟩ hs, by rw [signal,h3,zero_smul], by simpa [project] using h5⟩

#print axioms carrier_unit
#print axioms project_comm
#print axioms project_narrow
#print axioms project_bit
#print axioms project_band
#print axioms square_bit
end FVLT.CofactorLift
