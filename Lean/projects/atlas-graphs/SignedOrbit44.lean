import SwapCube44
open PrimePairSwap LayerBalance Finset
namespace SwapCube44
theorem window (X : ℕ) : (∀ u : Bits, X / 2 < site u ∧ site u ≤ X) ↔
    1729 ≤ X ∧ X < 1870 := by
  constructor
  · intro h
    have lo : X / 2 < 935 := (h (false,false,false)).1
    have hi : 1729 ≤ X := (h (true,true,true)).2
    omega
  · intro h u
    have bounds : ∀ t : Bits, 935 ≤ site t ∧ site t ≤ 1729 := by decide +kernel
    have := bounds u
    omega

theorem flip (u : Bits) : term chi (site (flipA u)) = -term chi (site u) ∧
    layerOf (site (flipA u)) = layerOf (site u) := by
  have hit : ∀ t : Bits, firstHit [a,b,c] (site t) = some a := by decide +kernel
  have eq : ∀ t : Bits, site (flipA t) = swapPair a (site t) := by decide +kernel
  rw [eq]
  exact ⟨(firstHit_swap_props valid (live u).1 (hit u)).2.2.2.2,
    firstHit_swap_preserves_layer valid (live u).1 (hit u)⟩

theorem weightedZero (w : ℕ → ℝ) :
    ∑ u : Bits, term chi (site u) * w (layerOf (site u)) = 0 := by
  let e : Equiv.Perm Bits := ⟨flipA,flipA,by intro x; simp [flipA],by intro x; simp [flipA]⟩
  let f := fun u => term chi (site u) * w (layerOf (site u))
  have hf (u : Bits) : f (e u) = -f u := by
    change f (flipA u) = -f u
    unfold f
    rw [(flip u).1,(flip u).2,neg_mul]
  have h := Equiv.sum_comp e f
  simp only [hf, Finset.sum_neg_distrib] at h
  change ∑ u : Bits, f u = 0
  linarith

theorem halving (χ : QuadChar) (X k : ℕ) :
    Mchi χ X = (∑ i ∈ range k, Vchi χ (X / 2^i)) + Mchi χ (X / 2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Vchi_eq_Mchi_sub, Nat.div_div_eq_div_mul, ← pow_succ]
    linarith
#print axioms window
#print axioms flip
#print axioms weightedZero
#print axioms halving
end SwapCube44
