import Mathlib

namespace NormGain
open Finset

-- A finite atom is a squarefree prime support. Shared primes disappear in pairs.
theorem parity (s t : Finset ℕ) :
    (-1 : ℤ)^((s \ t).card + (t \ s).card) = (-1 : ℤ)^s.card * (-1 : ℤ)^t.card := by
  have h : (s \ t).card + (t \ s).card + 2 * (s ∩ t).card = s.card + t.card := by
    have a := card_sdiff_add_card_inter s t
    have b := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at b
    omega
  rw [← pow_add, ← h, pow_add _ _ (2 * (s ∩ t).card), pow_mul]
  simp

theorem coefficient (S : Finset ℕ) (p : ℕ → Finset ℕ) (w : ℕ → ℤ)
    (K : ℕ → ℕ → ℤ) (hw : ∀ d ∈ S, w d = (-1 : ℤ)^(p d).card) :
    (∑ d ∈ S, ∑ e ∈ S, w d * w e * K d e) =
    ∑ d ∈ S, ∑ e ∈ S, (-1 : ℤ)^((p d \ p e).card + (p e \ p d).card) * K d e := by
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  rw [parity, hw d hd, hw e he]

-- Scalar accounting in the chain, before and after the rational factor.
theorem regroup (m k P Q J C G : ℝ) (h : 2*G = m*P + m*k*Q) :
    m*k*(J-Q) - m*(P-C) + 2*G = m*C + m*k*J := by
  linear_combination h

theorem normalize (A m R G E b X L raw c : ℝ)
    (h : raw ≤ A - m*R + 2*G + X + 2*E)
    (hc : c ≤ -G + E + b) (hl : X + 4*E + 2*b ≤ L) :
    raw + 2*c ≤ A - m*R + L := by
  linarith

-- One row selected just above z and a column just above the reciprocal threshold.
theorem outside (n z d e : ℕ) (hz : z < d) (he : 2*n^2 < z*e) :
    2*n^2 < d*e := by
  exact lt_of_lt_of_le he (Nat.mul_le_mul_right e hz.le)

theorem earlier (n z B d e : ℕ) (hd : d+2*B ≤ z) (hz : z ≤ 2*n)
    (he : z*e ≤ 2*n^2+z*B) (hl : n ≤ e) :
    d*e ≤ 2*n^2 := by
  nlinarith [Nat.mul_le_mul_right e hd, Nat.mul_le_mul_right B hz,
    Nat.mul_le_mul_left B hl]

theorem lower (n d e : ℕ) (hn : 0 < n) (hd : 5*n ≤ 4*d) (he : 5*n ≤ 4*e) :
    3*n^2 < 2*d*e := by
  nlinarith [Nat.mul_le_mul hd he, Nat.mul_pos hn hn]

variable {r : ℕ} {R : Type} [CommRing R]

def stair (x : Fin (r+1) → R) (i : Fin (r+1)) : R :=
  ∑ j, if i < j then x j + x j else x j

theorem adjacent (x : Fin (r+1) → R) (i : Fin r) :
    stair x i.castSucc - stair x i.succ = x i.succ := by
  unfold stair
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin (r+1), if j = i.succ then x j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j = i.succ
      · subst j
        simp
      · have he : i.castSucc < j ↔ i.succ < j := by
          have hn : j.val ≠ i.val + 1 := fun e => h (Fin.ext e)
          change i.val < j.val ↔ i.val + 1 < j.val
          omega
        simp [he,h]
    _ = _ := by simp

theorem pivot (x : Fin (r+1) → R) :
    stair x (Fin.last r) + stair x (Fin.last r) - stair x 0 = x 0 := by
  unfold stair
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j : Fin (r+1), if j = 0 then x j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : ¬ Fin.last r < j := not_lt.mpr (Fin.le_last j)
      by_cases h : j = 0
      · simp [h]
      · have h0 : 0 < j := lt_of_le_of_ne (Fin.zero_le j) (Ne.symm h)
        simp [hj,h,h0]
    _ = _ := by simp

theorem recover : Function.Injective (stair (r := r) (R := R)) := by
  intro x y h
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [← pivot x,← pivot y,h]
  · rw [← adjacent x i,← adjacent y i,h]

def signed (a b x : Fin (r+1) → R) (i : Fin (r+1)) : R :=
  a i * stair (fun j => b j * x j) i

theorem signed_recover (a b : Fin (r+1) → R)
    (ha : ∀ i, a i * a i = 1) (hb : ∀ i, b i * b i = 1) :
    Function.Injective (signed a b) := by
  intro x y h
  have H : stair (fun j => b j * x j) = stair (fun j => b j * y j) := by
    funext i
    have e := congrArg (fun v => a i * v) (congrFun h i)
    simpa only [signed, ← mul_assoc, ha, one_mul] using e
  funext j
  have e := congrArg (fun v => b j * v) (congrFun (recover H) j)
  simpa only [← mul_assoc,hb,one_mul] using e

theorem all_residues (q : ℕ) [NeZero q] (a b : Fin (r+1) → ZMod q)
    (ha : ∀ i, a i * a i = 1) (hb : ∀ i, b i * b i = 1) :
    Function.Surjective (signed a b) := by
  exact Finite.surjective_of_injective (signed_recover a b ha hb)

theorem cost (q : ℕ) [NeZero q] (a b : Fin (r+1) → ZMod q)
    (ha : ∀ i, a i * a i = 1) (hb : ∀ i, b i * b i = 1) :
    (Finset.univ.image (signed a b)).card = q^(r+1) := by
  have he : Finset.univ.image (signed a b) = Finset.univ := by
    ext y
    obtain ⟨x,hx⟩ := all_residues q a b ha hb y
    exact iff_of_true (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩) (Finset.mem_univ _)
  rw [he, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem local_loss (r D g e : ℝ) (hr : 0 ≤ r) (hD : 0 < D)
    (h : r*(g-e) ≤ D*e) :
    r*g/(D+r) ≤ e := by
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem aggregate_loss (r D G E c : ℝ) (hr : c*D ≤ r) (hD : 0 < D)
    (hc : 0 ≤ c) (h : r*(G-E) ≤ D*E) (hE : 0 ≤ E) :
    c*G ≤ (1+c)*E := by
  by_cases hm : G ≤ E
  · nlinarith
  · apply le_of_mul_le_mul_left _ hD
    nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ G-E by linarith)]

end NormGain

#print axioms NormGain.parity
#print axioms NormGain.coefficient

#print axioms NormGain.regroup
#print axioms NormGain.normalize
#print axioms NormGain.outside
#print axioms NormGain.earlier
#print axioms NormGain.lower
#print axioms NormGain.adjacent
#print axioms NormGain.pivot
#print axioms NormGain.recover
#print axioms NormGain.signed_recover
#print axioms NormGain.all_residues
#print axioms NormGain.cost
#print axioms NormGain.local_loss
#print axioms NormGain.aggregate_loss
