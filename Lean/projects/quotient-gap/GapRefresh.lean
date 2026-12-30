import FirstContact

namespace GapRefresh

theorem scale (h d l : ℤ) (hd : h < d) (hl : l ≤ 2*h) :
    l ≤ 2*d ∧ l ≤ 2*h := by
  exact ⟨FirstContact.span h d l hd hl, hl⟩

theorem spacing (x y h : ℤ) (hx : h < y-x) :
    2*x+h < 2*y-h := by omega

theorem sweepBound (m h n : ℤ)  (hh : h ≤ n)
    (hp : (m-1)*h ≤ n) : m*(2*h) ≤ 4*n := by
  nlinarith

theorem five (s : ℤ) (hs : s = 1 ∨ s = -1) :
    s+s-s+1-1 = s ∧ s + (-s) = 0 ∧ (1:ℤ)+(-1)=0 ∧
    s+1 ≥ 0 ∧ (s+1)+(-s+1)=2 := by omega

theorem near (d e h : ℤ) (h1 : h < d-2*e) (h2 : d+2*e ≤ 2*h)
    (he : 0 ≤ e) : h < d-2*e ∧ d+2*e ≤ 2*h ∧ 2*h < 2*d-2*e := by omega

theorem growth (A : ℕ → ℤ) (n : ℤ)
    (h0 : A 0 = 5*n) (h : ∀ i, A (i+1) = A i + 2*n) (k : ℕ) :
    A k = (5+2*(k:ℤ))*n := by
  induction k with
  | zero => simpa using h0
  | succ k ih => rw [h, ih]; push_cast; ring

theorem many (k m : ℝ) (hk : 0 ≤ k)
    (h : (5+2*k)/1000 ≤ (k+1)*m + (k+1)/10*(1/100)) :
    1/1000 ≤ m := by
  by_contra! he
  nlinarith

theorem stable (z e a t : ℝ) (hd : |z-a| < e) (ht : e < |t-a|) :
    (z ≤ t ↔ a ≤ t) := by
  rw [abs_lt] at hd
  rw [lt_abs] at ht
  rcases ht with h | h <;> constructor <;> intro h' <;> linarith

theorem probe (s p q : ℤ) (h : p+q = 0) :
    2*s*(p + 2*q) = -2*s*p := by
  rw [show q = -p by omega]
  ring

theorem signedCost {α : Type} (I : Finset α) (R : α → ℤ) (s k : ℤ)
    (hs : s = 1 ∨ s = -1) (h : ∀ i ∈ I, k+1 ≤ 10*R i) :
    2*(I.card:ℤ)*(k+1) ≤ 10*|-2*s*(∑ i ∈ I, R i)| := by
  have b := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at b
  rw [abs_mul, abs_mul, show |s| = 1 by rcases hs with rfl | rfl <;> decide,
      show |(-2:ℤ)| = 2 by decide]
  nlinarith [le_abs_self (∑ i ∈ I, R i)]

theorem terminal (m : ℤ) :
    m^2 + 2*(-m)^2 + 2*2*m*(-m) = -m^2 := by ring

end GapRefresh
#print axioms GapRefresh.scale
#print axioms GapRefresh.spacing
#print axioms GapRefresh.sweepBound
#print axioms GapRefresh.five
#print axioms GapRefresh.near
#print axioms GapRefresh.growth
#print axioms GapRefresh.many
#print axioms GapRefresh.stable
#print axioms GapRefresh.probe
#print axioms GapRefresh.signedCost
#print axioms GapRefresh.terminal
