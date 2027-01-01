import Mathlib
namespace HitLens
open Finset

def lens (l a b : ℕ) := (Ico (max a (l-b)) (min b (l-a))).card
def ramp (l r : ℕ) := min (2*r) (l-2*r)
def weight (l r : ℕ) := 2*lens l r (3*r) + lens l (2*r) (4*r)

theorem locate (l a b i : ℕ)  :
    i ∈ Ico (max a (l-b)) (min b (l-a)) ↔
    a ≤ i ∧ i < b ∧ i+a < l ∧ l ≤ i+b := by
  rw [mem_Ico]
  omega

theorem piece (l r : ℕ) :
    weight l r + ramp l (2*r) = 2*ramp l r := by
  simp only [weight, lens, Nat.card_Ico, ramp]
  omega

theorem cap (l r : ℕ) : weight l r ≤ 4*r := by
  have := piece l r
  unfold ramp at *
  omega

theorem rangeBound (l r s : ℕ) (w : 2*s ≤ r) (v : 0 < weight (l+s) r) :
    3*r < 2*l ∧ l < 8*r := by
  have := piece (l+s) r
  unfold ramp at *
  omega

theorem lower (l r s : ℕ) (a : 3*r ≤ l) (b : l ≤ 6*r) (c : 2*s ≤ r) :
    3*r ≤ 2*weight (l+s) r := by
  have := piece (l+s) r
  unfold ramp at *
  omega

noncomputable def phi (l r : ℕ) : ℝ := (ramp l r : ℝ)/(2*r)
theorem increment (l r : ℕ) (p : 0 < r) :
    (weight l r : ℝ)/(4*r) = phi l r - phi l (2*r) := by
  have e := congrArg (fun n : ℕ => (n : ℝ)) (piece l r)
  unfold phi
  push_cast at *
  field_simp
  linarith

theorem partition (l m : ℕ) (a : 4 ≤ l) (b : l ≤ 2*2^m) :
    (∑ j ∈ range m, (weight l (2^j) : ℝ)/(4*(↑(2^j : ℕ) : ℝ))) = 1 := by
  have t : ∀ k : ℕ, (∑ j ∈ range k, (weight l (2^j) : ℝ)/(4*(↑(2^j : ℕ) : ℝ))) =
      phi l 1 - phi l (2^k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, increment l (2^k) (by positivity), pow_succ', sub_add_sub_cancel]
  rw [t]
  have u : ramp l 1 = 2 := by unfold ramp; omega
  have v : ramp l (2^m) = 0 := by unfold ramp; omega
  unfold phi
  rw [u,v]
  norm_num

theorem overlap (t u v r a b : ℤ)
    (x : a+r ≤ t+u) (y : t-v+r < b) (z : u+v ≤ r)
    : a ≤ t-v ∧ t+u < b := by omega

theorem shift (a b t u v r R : ℤ) :
    (r ≤ t+u-a ∧ t+u-a < R ∧ r < b-(t-v) ∧ b-(t-v) ≤ R) ↔
    (r ≤ t+u-a ∧ t+u-a < R ∧ t+u-a+r < b-a+(u+v) ∧ b-a+(u+v) ≤ t+u-a+R) := by omega

theorem phase (x y : ℝ) (a : x^2=1) (b : y^2=1) :
    ((1+x)/2)*((1-y)/2)+((1-x)/2)*((1+y)/2) = (x-y)^2/4 := by
  nlinarith

theorem support (m k r : ℕ) (p : 4*k*(m-1) ≤ r) (u v : ℕ)
    (hu : u ≤ k*(m-1)) (hv : v ≤ k*(m-1)) : 2*(u+v) ≤ r := by
  rw [mul_assoc] at p
  omega

theorem attenuate (x m : ℝ) (p : 1 ≤ m*x) : 1/(2*m*x) ≤ 1/2 := by
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem tail (h k : ℕ) (hh : 0 < h) (hk : h ≤ 2^k) :
    (1/2:ℝ)^k * (1/2:ℝ)^k ≤ 1/(h:ℝ)^2 := by
  rw [div_pow, one_pow, ← pow_two, div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by gcongr; exact_mod_cast hk)

theorem transfer (p v low err : ℝ) (lo : 3*p ≤ 8*v) (hi : v ≤ 3*p)
    (e : |v-low| ≤ err) : 3*p ≤ 8*(low+err) ∧ low ≤ 3*p+err := by
  rw [abs_le] at e
  constructor <;> linarith
theorem noThird (l r s : ℕ) (w : 2*s ≤ r) (v : 0 < weight (l+s) r)
    (t : ℕ) (z : 2*t ≤ 8*r) : weight (l+t) (8*r) = 0 := by
  by_contra! e
  have a := rangeBound l r s w v
  have b := rangeBound l (8*r) t z (by omega)
  omega

theorem geometric (r : ℝ) (n : ℕ) (p : 0 < r) :
    (∑ j ∈ range n, 1 / (r*2^j)) ≤ 2/r := by
  have e : ∀ m : ℕ, (∑ j ∈ range m, 1 / (r*2^j)) = 2/r - 2/(r*2^m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, pow_succ]
      field_simp
      ring
  rw [e]
  exact sub_le_self _ (by positivity)

theorem aggregate {ι : Type} (s : Finset ι) (w e : ι → ℝ) (M h : ℝ)
    (hp : 0 < h) (hm : 0 ≤ M) (t : ∑ i ∈ s, w i ≤ 16/h)
    (b : ∀ i ∈ s, |e i| ≤ (3*M/(2*h^2))*w i) :
    |∑ i ∈ s, e i| ≤ 24*M/h^3 := by
  calc
    _ ≤ ∑ i ∈ s, |e i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (3*M/(2*h^2))*w i := sum_le_sum b
    _ ≤ _ := by
      rw [← mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left t (by positivity)) ?_
      apply le_of_eq
      field_simp
      ring

theorem energy (p v low N h : ℝ) (a : 0 < h) (l : 3*p ≤ 8*v)
    (u : v ≤ 3*p) (e : |v-low| ≤ 24*N/h^3) :
    3*p*h^2 ≤ 8*low*h^2 + 192*N/h ∧ low*h^2 ≤ 3*p*h^2 + 24*N/h := by
  obtain ⟨x,y⟩ := transfer p v low _ l u e
  constructor
  · field_simp at x ⊢
    linarith
  · field_simp at y ⊢
    linarith
end HitLens
#print axioms HitLens.locate
#print axioms HitLens.piece
#print axioms HitLens.cap
#print axioms HitLens.rangeBound
#print axioms HitLens.lower
#print axioms HitLens.increment
#print axioms HitLens.partition
#print axioms HitLens.overlap
#print axioms HitLens.shift
#print axioms HitLens.phase
#print axioms HitLens.support
#print axioms HitLens.attenuate
#print axioms HitLens.tail
#print axioms HitLens.transfer
#print axioms HitLens.noThird
#print axioms HitLens.geometric
#print axioms HitLens.aggregate
#print axioms HitLens.energy
