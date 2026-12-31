import LaneSwap
import PrimeReturn
open Finset CutTwin LaneSwap
namespace HiddenCuts

theorem tile (n : ℕ) (V : Finset ℕ) (d e x y : ℕ → ℤ) (c r k l : ℤ)
    (h : ∀ a ∈ V, ∀ b ∈ V, d a ≠ 0 → e b ≠ 0 → K n a b = c-r*x a*y b)
    (hd : ∑ a ∈ V, d a = 0)
    (hu : ∑ a ∈ V, d a*x a = -2*k) (hv : ∑ a ∈ V, e a*y a = -2*l) :
    cross n V d e = -4*r*k*l := by
  calc
    _ = ∑ b ∈ V, ∑ a ∈ V, (d a * (e b*c) - d a*x a*(r*(e b*y b))) := by
      apply sum_congr rfl
      intro b hb
      apply sum_congr rfl
      intro a ha
      by_cases u : d a = 0
      · simp [u]
      by_cases v : e b = 0
      · simp [v]
      rw [h a ha b hb u v]
      ring
    _ = _ := by
      simp only [sum_sub_distrib,← sum_mul,hd,hu,zero_mul,zero_sub,sum_neg_distrib]
      rw [← mul_sum,← mul_sum,hv]
      ring

theorem expand (n : ℕ) (V I : Finset ℕ) (d e : ℕ → ℕ → ℤ) :
    cross n V (∑ i ∈ I, d i) (∑ j ∈ I, e j) =
      ∑ i ∈ I, ∑ j ∈ I, cross n V (d i) (e j) := by
  unfold cross
  simp only [sum_apply,sum_mul,mul_sum]
  conv_lhs =>
    arg 2
    ext b
    rw [sum_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2
    ext b
    rw [sum_comm]
  rw [sum_comm]

theorem cascade (n : ℕ) (V I : Finset ℕ) (f : ℕ → ℤ) (d e : ℕ → ℕ → ℤ)
    (k l : ℕ → ℤ) (h : ∀ i ∈ I, ∀ j ∈ I,
      cross n V (d i) (e j) = if i=j then -4*k i*l i else 0) :
    let D := ∑ i ∈ I, d i
    let E := ∑ i ∈ I, e i
    W n (f+D+E) V - W n (f+D) V - W n (f+E) V + W n f V =
      -8 * ∑ i ∈ I, k i*l i := by
  dsimp only
  rw [mixed,expand,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_congr rfl (h i hi)]
  simp [hi]
  ring

theorem distance (a b c d p : ℤ) (h : a-b-c+d = -8*p) :
    8*p ≤ 3*max |a-d| (max |b-d| |c-d|) := by
  have ha := neg_le_abs (a-d)
  have hb := le_abs_self (b-d)
  have hc := le_abs_self (c-d)
  omega

theorem mesh (n : ℕ) (V : Finset ℕ) (f g : ℕ → ℤ) (H : ℤ) (hn : 0 ≤ H)
    (hf : ∀ i ∈ V, |f i| ≤ 1) (hg : ∀ i ∈ V, |g i| ≤ 1)
    (ht : ∑ i ∈ V, f i = ∑ i ∈ V, g i)
    (hp : ∀ a ∈ V, ∀ t, |PrimeReturn.prefixSum V (f-g) a t| ≤ H) :
    |W n f V - W n g V| ≤ 2*(V.card*(3*H)) := by
  have bound (s : ℕ → ℤ) (hs : ∀ i ∈ V, |s i| ≤ 1) :
      |PrimeReturn.form n V V s (f-g)| ≤ V.card*(3*H) := by
    apply PrimeReturn.error n V V s (f-g) H hs _ hp
    simp only [Pi.sub_apply,sum_sub_distrib,ht,sub_self,abs_zero]
    exact hn
  have eq : W n f V - W n g V = PrimeReturn.form n V V f (f-g) +
      PrimeReturn.form n V V g (f-g) := by
    simp only [W,PrimeReturn.form,row,Pi.sub_apply,sub_mul,sum_sub_distrib,mul_sub]
    have ex : (∑ b ∈ V, f b * ∑ a ∈ V, g a*K n a b) =
        ∑ b ∈ V, g b * ∑ a ∈ V, f a*K n a b := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rw [symmetry n a b]
      ring
    rw [ex]
    ring
  rw [eq,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (bound f hf) (bound g hg))

end HiddenCuts

#print axioms HiddenCuts.tile
#print axioms HiddenCuts.expand
#print axioms HiddenCuts.cascade
#print axioms HiddenCuts.distance
#print axioms HiddenCuts.mesh
