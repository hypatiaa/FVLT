import PrimeBridge
import Mathlib
open PrimeBridge
noncomputable section
namespace RowMirror

theorem uncross (a b c d : ℝ) (h : a ≤ b) (k : c ≤ d) :
    |a-c| + |b-d| ≤ |a-d| + |b-c| := by
  simp only [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

theorem sharp {ι : Type} (S : Finset ι) (d : ι → ℝ) :
    ∃ t : ι → ℝ, (∀ i, |t i| = 1) ∧ (∑ i ∈ S, t i * d i) = ∑ i ∈ S, |d i| := by
  refine ⟨fun i => if 0 ≤ d i then 1 else -1, ?_, ?_⟩
  · intro i
    dsimp only
    split <;> norm_num
  · apply Finset.sum_congr rfl
    intro i _
    dsimp only
    split
    · next h => simp [abs_of_nonneg h]
    · next h => simp [abs_of_neg (lt_of_not_ge h)]

def response (R : Finset ℕ) (e : ℕ → ℕ → ℂ) (b : ℕ) := ∑ r ∈ R, e r b

theorem exchange (S R : Finset ℕ) (L H : ℕ → ℕ) (e : ℕ → ℕ → ℂ)
    (hl : Set.InjOn L S) (hh : Set.InjOn H S) :
    (∑ r ∈ R, ((∑ b ∈ S.image L, e r b) - ∑ b ∈ S.image H, e r b)) =
    ∑ i ∈ S, (response R e (L i) - response R e (H i)) := by
  simp only [response, Finset.sum_image hl, Finset.sum_image hh, ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

theorem ownership (S : Finset ℕ) (L H : ℕ → ℕ)
    (hl : Set.InjOn L S) (hh : Set.InjOn H S) (hd : Disjoint (S.image L) (S.image H)) :
    (S.image L ∪ S.image H).card = 2*S.card := by
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hl,
    Finset.card_image_of_injOn hh, two_mul]

def budget (S R : Finset ℕ) (L H : ℕ → ℕ) (e : ℕ → ℕ → ℂ) :=
  ∑ i ∈ S, ‖response R e (L i) - response R e (H i)‖

theorem signed (V T R S : Finset ℕ) (n : ℕ) (owner L H : ℕ → ℕ)
    (ht : ∀ a ∈ V, ∀ b ∈ V, a*b ∈ T) (hr : T.image owner ⊆ R)
    (hl : Set.InjOn L S) (hh : Set.InjOn H S) (hd : Disjoint (S.image L) (S.image H))
    (B : ℕ → ℂ) (e : ℕ → ℕ → ℂ)
    (decomp : ∀ r ∈ R, row V T n owner r - B r =
      (∑ b ∈ S.image L, e r b) - ∑ b ∈ S.image H, e r b) :
    (S.image L ∪ S.image H).card = 2*S.card ∧
    ‖AxisDepth.mass V n - ∑ r ∈ R, B r‖ ≤ budget S R L H e := by
  refine ⟨ownership S L H hl hh hd, ?_⟩
  rw [← padded V T R n owner ht hr, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl decomp, exchange S R L H e hl hh]
  exact norm_sum_le _ _

theorem finish (W B : ℂ) (n C D : ℝ)
    (main : ‖B‖ ≤ C*n) (err : ‖W-B‖ ≤ D*n) : ‖W‖ ≤ (C+D)*n := by
  have h := (norm_add_le _ _).trans (add_le_add main err)
  rwa [add_sub_cancel, ← add_mul] at h

theorem paired (u v : ℝ) :
    Real.cos (u-v) - Real.cos (u+v) = 2*Real.sin u*Real.sin v := by
  rw [Real.cos_sub, Real.cos_add]
  ring

theorem diagonal (u v : ℝ) :
    Real.cos (u-v) = Real.cos (u+v) ↔ Real.sin u = 0 ∨ Real.sin v = 0 := by
  rw [← sub_eq_zero, paired]
  simp

theorem rotated (a b : ℤ) : (a+b)^2 - (a-b)^2 = 4*a*b := by
  ring

theorem distance (x y : ℝ) :
    (x-(x+y)/2)^2 + (y-(x+y)/2)^2 = (x-y)^2/2 := by
  ring

theorem squareCost (S R : Finset ℕ) (L H : ℕ → ℕ) (e : ℕ → ℕ → ℂ) :
    2 * budget S R L H e ≤ (S.card : ℝ) +
      ∑ i ∈ S, ‖response R e (L i) - response R e (H i)‖^2 := by
  unfold budget
  rw [Finset.mul_sum]
  have h : (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp
  rw [h, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (‖response R e (L i) - response R e (H i)‖ - 1)]

theorem winding (g p q : ℤ) :
    (g*(p-q))*(g*(p+q)) = g^2*(p^2-q^2) := by ring

theorem decode (g p q D M : ℤ) (hits : D = 2*p+2*q-2) (meet : M = 2*q) :
    2*(g*(p-q)) = g*(D+2-2*M) ∧ 2*(g*(p+q)) = g*(D+2) ∧
    4*((g*(p-q))*(g*(p+q))) = g^2*((D+2-2*M)*(D+2)) := by
  rw [winding, hits, meet]
  constructor
  · ring
  constructor <;> ring

theorem tip (u v : ℝ) (h : Real.sin v = 0) : Real.cos (u-v) = Real.cos (u+v) := by
  exact (diagonal u v).mpr (Or.inr h)

theorem extra (u v : ℝ) (h : Real.sin v ≠ 0) :
    Real.cos (u-v) = Real.cos (u+v) ↔ Real.sin u = 0 := by
  rw [diagonal, or_iff_left h]

theorem example40 : 51-4 = (47 : ℤ) ∧ 51+4 = (55 : ℤ) ∧
    2*51+2*4-2 = (108 : ℤ) ∧ 2*51*4 = (408 : ℤ) ∧
    3*(40 : ℤ)^2 < 2*47*55 ∧ 2*47*55 ≤ 4*(40 : ℤ)^2 := by
  norm_num

end RowMirror
#print axioms RowMirror.winding
#print axioms RowMirror.decode
#print axioms RowMirror.tip
#print axioms RowMirror.extra
#print axioms RowMirror.example40
#print axioms RowMirror.paired
#print axioms RowMirror.diagonal
#print axioms RowMirror.rotated
#print axioms RowMirror.distance
#print axioms RowMirror.squareCost
#print axioms RowMirror.uncross
#print axioms RowMirror.sharp
#print axioms RowMirror.exchange
#print axioms RowMirror.ownership
#print axioms RowMirror.signed
#print axioms RowMirror.finish
