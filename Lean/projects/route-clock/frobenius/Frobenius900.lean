import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import Mathlib.FieldTheory.Perfect
noncomputable section
namespace RouteFrobenius
open Matrix Module
variable {K I J L : Type*} [Field K] [Fintype J] [Fintype L]

theorem rank_le (σ : K ≃+* K) (A : Matrix I J K) :
    A.rank ≤ (A.map σ).rank := by
  let R := LinearMap.range A.mulVecLin
  let S := LinearMap.range (A.map σ).mulVecLin
  let b := finBasis K R
  have hb (i : Fin (finrank K R)) : (fun j => σ ((b i).val j)) ∈ S := by
    obtain ⟨x,hx⟩ := (b i).property
    refine ⟨σ ∘ x, ?_⟩
    rw [← hx]
    funext j
    exact (σ.toRingHom.map_mulVec A x j).symm
  let v : Fin (finrank K R) → S := fun i => ⟨_,hb i⟩
  have h : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have e : ∑ i, σ.symm (g i) • b i = 0 := by
      apply Subtype.ext
      funext j
      apply σ.injective
      have he := congrArg (fun y : S => y.val j) hg
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, map_sum, map_mul, map_zero,
        RingEquiv.apply_symm_apply] at he ⊢
      exact he
    simpa using (Fintype.linearIndependent_iff.mp b.linearIndependent _ e i)
  have hle := h.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  exact hle

theorem rank_map (σ : K ≃+* K) (A : Matrix I J K) :
    (A.map σ).rank = A.rank := by
  have h := rank_le σ.symm (A.map σ)
  rw [show (A.map σ).map σ.symm = A by ext; simp] at h
  exact le_antisymm h (rank_le σ A)

theorem fixed_generators (p : ℕ) [ExpChar K p] [PerfectRing K p]
    (t : Matrix I J K) (B : Matrix J L K) (hB : ∀ i j, (B i j)^p = B i j) :
    (t.map (fun x => x^p) * B).rank = (t * B).rank := by
  let σ := frobeniusEquiv K p
  have h : B.map σ = B := by ext i j; exact hB i j
  have e := rank_map σ (t * B)
  rw [Matrix.map_mul,h] at e
  exact e


abbrev Axis := Fin 3 × Fin 2
def active (d : ℕ) (i : Axis) : Prop :=
  (![2,3,5] i.1 : ℕ) ^ (i.2.val+1) ∣ d

def mask (K : Type*) [Field K] (d : ℕ) : Matrix Axis Axis K :=
  diagonal fun i => if decide ((![2,3,5] i.1 : ℕ) ^ (i.2.val+1) ∣ d) then 1 else 0

theorem room (p : ℕ) [ExpChar K p] [PerfectRing K p] (hp : 0 < p)
    (t : Matrix I Axis K) (d : ℕ) :
    (t.map (fun x => x^p) * mask K d).rank = (t * mask K d).rank := by
  apply fixed_generators
  intro i j
  simp only [mask,diagonal_apply]
  split_ifs <;> simp [hp.ne']

def testRow (a : K) : Matrix (Fin 1) (Fin 2) K := !![-a,1]
def generator (a : K) : Matrix (Fin 2) (Fin 1) K := !![1; a]

theorem unstable [CharP K 2] (a : K) (ha : a^2+a+1=0) :
    (testRow a * generator a).rank = 0 ∧
    ((testRow a).map (fun x => x^2) * generator a).rank = 1 := by
  have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have h : a^2+a = 1 := by linear_combination ha - h2
  have e : testRow a * generator a = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply,Fin.sum_univ_two,testRow,generator]
  have e' : (testRow a).map (fun x => x^2) * generator a = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simpa [Matrix.mul_apply,Fin.sum_univ_two,testRow,generator] using h
  rw [e,e',Matrix.rank_zero, Matrix.rank_one]
  simp
end RouteFrobenius
