import FilteredPrefixInvolution
import Rematch47
import Exponent47
open Finset Dilation46 FilteredPrefixInvolution Boundary45 Power46 PrimePairSwap
namespace Rewire48
noncomputable section

def weight (x : ℕ) : ℤ := ArithmeticFunction.moebius x * chi.val x

structure Packing (n : ℕ) where
  left : Finset ℕ
  mate : ℕ → ℕ
  rest : Finset ℕ
  inj : Set.InjOn mate ↑left
  dis : Disjoint left (left.image mate)
  fresh : Disjoint (left ∪ left.image mate) rest
  partition : (left ∪ left.image mate) ∪ rest = okSet n
  opposite : ∀ x ∈ left, weight (mate x) = -weight x
  swap : ∀ x ∈ left, ∃ a p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ x = a*p ∧ mate x = a*q

variable {n : ℕ} (P : Packing n)
theorem weighted (g : ℕ → ℤ) (h : ∀ x ∈ P.left, g (P.mate x) = g x) :
    ∑ x ∈ okSet n, weight x * g x = ∑ x ∈ P.rest, weight x * g x := by
  rw [← P.partition]
  apply Rematch47.signedResidual _ _ _ _ P.inj P.dis P.fresh
  intro x hx
  rw [P.opposite x hx,h x hx,neg_mul]

theorem prefixExact (P : Packing n) :
    F n = ↑(∑ x ∈ P.rest, weight x) := by
  have he := weighted P (fun _ => 1) (by intros; rfl)
  simp only [mul_one] at he
  rw [← he, Int.cast_sum]
  unfold F okSet
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : ok x
  · have h6 : Nat.Coprime x 6 := hx.2.coprime_dvd_right (by decide)
    simp [f, hx, term, h6, weight]
  · simp [f,hx]

theorem cost (P : Packing n) : |F n| ≤ (P.rest.card : ℝ) := by
  rw [prefixExact P, Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ P.rest, (1 : ℝ) := by
      apply sum_le_sum
      intro x hx
      have ho : x ∈ okSet n := P.partition ▸ mem_union_right _ hx
      have hs := (mem_filter.mp ho).2.1
      unfold weight
      rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
      push_cast
      rw [abs_mul,abs_pow]
      rcases chi.val_cases x with h|h|h <;> simp [h]
    _ = _ := by simp

theorem boundary (pack : ∀ n, Packing n) (h : ∀ n, ((pack n).rest.card : ℝ) ≤ Real.sqrt n) :
    Bound (1/2) T ∧ Bound (1/2) (Filter47.S 1) := by
  have b : Bound (1/2) F := by
    refine ⟨1,by norm_num,fun k => ?_⟩
    rw [one_mul,← Real.sqrt_eq_rpow]
    exact (cost (pack k)).trans (h k)
  exact ⟨(power_iff (by norm_num : (0:ℝ)<1/2)).mpr b,
    (Exponent47.stripFilters (by norm_num : (0:ℝ)<1/2)).mp b⟩

def layer (x : ℕ) := ArithmeticFunction.cardFactors x

theorem sameLayer (x : ℕ) (hx : x ∈ P.left) : layer (P.mate x) = layer x := by
  obtain ⟨a,p,q,hp,hq,hx',hy⟩ := P.swap x hx
  rw [hy,hx']
  by_cases ha : a = 0
  · simp [ha]
  simp [layer, ArithmeticFunction.cardFactors_mul ha hp.ne_zero, ArithmeticFunction.cardFactors_mul ha hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]

theorem layerBill (P : Packing n) (g : ℕ → ℤ) (hg : ∀ j, |g j| ≤ 1) :
    |∑ x ∈ okSet n, weight x * g (layer x)| ≤ (P.rest.card : ℤ) := by
  rw [weighted P (fun x => g (layer x)) (fun x hx => congrArg g (sameLayer P x hx))]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ P.rest, (1 : ℤ) := by
      apply sum_le_sum
      intro x hx
      have ho : x ∈ okSet n := P.partition ▸ mem_union_right _ hx
      have hs := (mem_filter.mp ho).2.1
      unfold weight
      rw [abs_mul,abs_mul,ArithmeticFunction.moebius_apply_of_squarefree hs, abs_pow]
      rcases chi.val_cases x with h|h|h <;> simp [h, hg]
    _ = _ := by simp

#print axioms sameLayer
#print axioms layerBill

#print axioms weighted
#print axioms prefixExact
#print axioms cost
#print axioms boundary
end
end Rewire48
