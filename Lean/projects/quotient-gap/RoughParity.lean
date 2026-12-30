import Mathlib

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace RoughParity
open Finset

def evenK : List ℕ := [1,35,55,65,77,91,143,5005]
def oddK : List ℕ := [5,7,11,13,385,455,715,1001]

theorem cover :
    ((List.range 5006).filter fun k => decide (k ∣ 5005)) =
      [1,5,7,11,13,35,55,65,77,91,143,385,455,715,1001,5005] := by
  decide +kernel

theorem gap (a b : ℕ) (ha : a ∈ evenK) (hb : b ∈ oddK) :
    35*a ≤ 13*b ∨ 35*b ≤ 13*a := by
  have h : evenK.all (fun i => oddK.all (fun j => decide (35*i ≤ 13*j ∨ 35*j ≤ 13*i))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb)

theorem ratio (a b r s : ℕ) (hb : 0 < b) (hs : 0 < s)
    (hg : 35*a ≤ 13*b) (h : 4*(b*s) ≤ 7*(a*r)) : 3*s < 2*r := by
  have l := Nat.mul_le_mul_right r hg
  have p : 0 < b*s := Nat.mul_pos hb hs
  refine lt_of_mul_lt_mul_left ?_ (Nat.zero_le b)
  nlinarith

theorem band (a b n r s : ℕ) (ha : a ∈ evenK) (hb : b ∈ oddK)
    (lo : n < a*r) (hi : (a*r)^2 ≤ 3*n^2)
    (lo' : n < b*s) (hi' : (b*s)^2 ≤ 3*n^2) :
    3*s < 2*r ∨ 3*r < 2*s := by
  have u : 4*(b*s) ≤ 7*(a*r) := by nlinarith
  have v : 4*(a*r) ≤ 7*(b*s) := by nlinarith
  have pa : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at lo)
  have pb : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at lo')
  have pr : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [h] at lo)
  have ps : 0 < s := Nat.pos_of_ne_zero (by intro h; simp [h] at lo')
  rcases gap a b ha hb with h|h
  · exact Or.inl (ratio a b r s pb ps h u)
  · exact Or.inr (ratio b a s r pa pr h v)

theorem close (d e n : ℕ) (hn : 0 < n) (hd : n < d) (he : n < e)
    (h : 16*(d-n)/n = 16*(e-n)/n) : 16*e < 17*d := by
  have v := Nat.mod_lt (16*(e-n)) hn
  have u := Nat.mod_add_div (16*(e-n)) n
  have w := Nat.mod_add_div (16*(d-n)) n
  rw [← h] at u
  omega

theorem localRatio (a b r s : ℕ)
    (hg : 35*a ≤ 13*b) (h : 16*(b*s) < 17*(a*r)) : 5*s < 2*r := by
  have l := Nat.mul_le_mul_right r hg
  refine lt_of_mul_lt_mul_left ?_ (Nat.zero_le b)
  nlinarith

theorem binGap (a b n r s : ℕ) (ha : a ∈ evenK) (hb : b ∈ oddK)
    (hn : 0 < n) (lo : n < a*r) (lo' : n < b*s)
    (h : 16*(a*r-n)/n = 16*(b*s-n)/n) :
    5*s < 2*r ∨ 5*r < 2*s := by
  rcases gap a b ha hb with g|g
  · exact Or.inl (localRatio a b r s g (close _ _ n hn lo lo' h))
  · exact Or.inr (localRatio b a s r g (close _ _ n hn lo' lo h.symm))

theorem separated (a b n r : ℕ) (ha : a ∈ evenK) (hb : b ∈ oddK)
    (lo : n < a*r) (hi : (a*r)^2 ≤ 3*n^2)
    (lo' : n < b*r) (hi' : (b*r)^2 ≤ 3*n^2) : False := by
  have h := band a b n r r ha hb lo hi lo' hi'
  omega

theorem mixed (s t : Finset ℕ) (u v : ℕ → ℤ) :
    (∑ i ∈ s, u i)*(∑ j ∈ t, v j) = ∑ i ∈ s, ∑ j ∈ t, u i * v j := by
  simp_rw [sum_mul, mul_sum]

theorem injectiveBin (a b r n : ℕ) (ha : a ∈ evenK ++ oddK) (hb : b ∈ evenK ++ oddK)
    (hn : 0 < n) (lo : n < a*r) (lo' : n < b*r)
    (h : 16*(a*r-n)/n = 16*(b*r-n)/n) : a = b := by
  have test : (evenK ++ oddK).all (fun i => (evenK ++ oddK).all (fun j =>
      decide (i = j ∨ 17*i ≤ 16*j ∨ 17*j ≤ 16*i))) = true := by decide +kernel
  have g := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test a ha) b hb)
  rcases g with e|u|v
  · exact e
  · nlinarith [Nat.mul_le_mul_right r u, close _ _ n hn lo lo' h]
  · nlinarith [Nat.mul_le_mul_right r v, close _ _ n hn lo' lo h.symm]

theorem cell (x y : ℤ) :
    3*(x+y) - (x-y)^2 = 6*min x y + |x-y| * (3-|x-y|) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

end RoughParity

#print axioms RoughParity.cover
#print axioms RoughParity.gap
#print axioms RoughParity.ratio
#print axioms RoughParity.band
#print axioms RoughParity.close
#print axioms RoughParity.localRatio
#print axioms RoughParity.binGap
#print axioms RoughParity.separated
#print axioms RoughParity.mixed
#print axioms RoughParity.injectiveBin
#print axioms RoughParity.cell
