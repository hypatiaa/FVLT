import PrimeGram
open Finset CutTwin
namespace LaneSwap

theorem layout (n a b : ℕ) (x y : ℤ)
    (ha : (101*n < 100*a ∧ 100*a ≤ 105*n ∧ x=0) ∨
      (125*n < 100*a ∧ 100*a ≤ 130*n ∧ x=1))
    (hb : (101*n < 100*b ∧ 100*b ≤ 105*n ∧ y=0) ∨
      (125*n < 100*b ∧ 100*b ≤ 130*n ∧ y=1)) :
    K n a b = 1+x*y := by
  rcases ha with ⟨l,u,rfl⟩|⟨l,u,rfl⟩ <;> rcases hb with ⟨v,w,rfl⟩|⟨v,w,rfl⟩
  · rw [PrimeGram.block n a b 101 105 101 105 ⟨l,u⟩ ⟨v,w⟩ (by decide)]
    decide
  · rw [PrimeGram.block n a b 101 105 125 130 ⟨l,u⟩ ⟨v,w⟩ (by decide)]
    decide
  · rw [PrimeGram.block n a b 125 130 101 105 ⟨l,u⟩ ⟨v,w⟩ (by decide)]
    decide
  · rw [PrimeGram.block n a b 125 130 125 130 ⟨l,u⟩ ⟨v,w⟩ (by decide)]
    decide

theorem blind {F : Type} [CommRing F] (V : Finset ℕ) (f d : ℕ → F)
    (q r : ℕ) (z : F) (h : ∀ i ∈ V, d i ≠ 0 → i%q=r)
    (e : ∑ i ∈ V, d i = 0) :
    ∑ i ∈ V, (f i+d i)*z^(i%q) = ∑ i ∈ V, f i*z^(i%q) := by
  simp only [add_mul,sum_add_distrib]
  have t : ∑ i ∈ V, d i*z^(i%q) = (∑ i ∈ V, d i)*z^r := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    by_cases u : d i = 0
    · simp [u]
    · rw [h i hi u]
  rw [t,e,zero_mul,add_zero]

def cross (n : ℕ) (V : Finset ℕ) (d e : ℕ → ℤ) :=
  ∑ b ∈ V, ∑ a ∈ V, d a * e b * K n a b

theorem mixed (n : ℕ) (V : Finset ℕ) (f d e : ℕ → ℤ) :
    W n (f+d+e) V - W n (f+d) V - W n (f+e) V + W n f V =
      2 * cross n V d e := by
  have h : cross n V e d = cross n V d e := by
    unfold cross
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rw [symmetry n a b]
    ring
  rw [show 2 * cross n V d e = cross n V e d + cross n V d e by rw [h,two_mul]]
  simp only [W,row,cross,Pi.add_apply,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  ring

theorem value (n : ℕ) (V : Finset ℕ) (d e t : ℕ → ℤ) (k : ℤ)
    (h : ∀ a ∈ V, ∀ b ∈ V, d a ≠ 0 → e b ≠ 0 → K n a b = 1+t a*t b)
    (hd : ∑ a ∈ V, d a = 0)
    (hu : ∑ a ∈ V, d a*t a = -2*k) (hv : ∑ a ∈ V, e a*t a = -2*k) :
    cross n V d e = 4*k^2 := by
  calc
    _ = ∑ b ∈ V, ∑ a ∈ V, (d a * e b + d a*t a*(e b*t b)) := by
      apply sum_congr rfl
      intro b hb
      apply sum_congr rfl
      intro a ha
      by_cases x : d a = 0
      · simp [x]
      by_cases y : e b = 0
      · simp [y]
      rw [h a ha b hb x y]
      ring
    _ = _ := by
      simp only [sum_add_distrib,← sum_mul,hd,hu,zero_mul,zero_add]
      rw [← mul_sum,hv]
      ring

theorem lower (a b c d k : ℤ) (h : a-b-c+d=8*k^2) :
    2*k^2 ≤ max (max |a| |b|) (max |c| |d|) := by
  have ha := le_abs_self a
  have hb := neg_le_abs b
  have hc := neg_le_abs c
  have hd := le_abs_self d
  omega

end LaneSwap

#print axioms LaneSwap.layout
#print axioms LaneSwap.blind
#print axioms LaneSwap.mixed
#print axioms LaneSwap.value
#print axioms LaneSwap.lower
