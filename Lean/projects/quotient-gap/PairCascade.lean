import Mathlib

namespace PairCascade

theorem majority (p q k : ℕ) (h : p+q=2*k+1) (hp : q < p) :
    k < p := by omega

theorem tail (s t u : ℤ) (h : s = t + 2*u)
    (same : 0 ≤ s*t) (unit : t = 0 ∨ t = 1 ∨ t = -1) (hz : s = 0 → t = 0) :
    |s| = |t| + 2*|u| := by
  rcases unit with h0 | h1 | hn <;> subst t <;> simp at same hz ⊢ <;>
    simp only [abs_eq_max_neg] <;> omega

theorem count (N P Q R : ℕ) (h : N = 2*(P+Q)+R) :
    2*P ≤ N := by omega

theorem drift (N P Q R b : ℤ) (h : N = 2*(P+Q)+R) :
    (2*b)^2*P - b^2*N = b^2*(2*(P-Q)-R) := by
  rw [h]
  ring

theorem pairing (f g u v : ℤ) :
    f*u+g*v = (f+g)*v+f*(u-v) := by ring

theorem change (a b c d : ℤ) :
    a*b-c*d = (a-c)*b+c*(b-d) := by ring

theorem charge (u v b M : ℤ) (hu : |u| ≤ 2*b*M) (hv : |v| ≤ 2*b*M) :
    |u+v| ≤ 4*b*M := by
  exact (abs_add_le _ _).trans (by linarith)

theorem three (a b c E : ℤ) (ha : |a| ≤ 4*E) (hb : |b| ≤ 4*E)
    (hc : |c| ≤ 4*E) : |a+b+c| ≤ 12*E := by
  simp only [abs_le] at *
  omega

theorem depth (a b E : ℤ) (ha : |a| ≤ 12*E) (hb : |b| ≤ 12*E) :
    |a+b| ≤ 24*E := by
  simp only [abs_le] at *
  omega

theorem telescope (W E : ℕ → ℤ) (m : ℕ)
    (h : ∀ j < m, |W j - W (j+1)| ≤ 24 * E j) :
    |W 0 - W m| ≤ 24 * ∑ j ∈ Finset.range m, E j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (by omega)
    rw [show W 0 - W (k+1) = W 0 - W k + (W k - W (k+1)) by ring]
    exact (abs_add_le _ _).trans (by linarith)

theorem budget (E : ℕ → ℤ) (m : ℕ) (h : ∀ j < m, 2*E (j+1) ≤ E j) :
    (∑ j ∈ Finset.range m, E j) + 2*E m ≤ 2*E 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have := ih (fun j hj => h j (by omega))
    have := h k (by omega)
    omega

theorem critical (m : ℕ) (D : ℤ) :
    (∑ _j ∈ Finset.range m, D) = m*D := by simp

theorem firstExit (i j k : ℕ) :
    ((k ≤ i ∧ k ≤ j) ∧ ¬ (k+1 ≤ i ∧ k+1 ≤ j)) ↔ k = min i j := by
  omega

theorem moment (E : ℕ → ℤ) (m : ℕ) :
    (∑ j ∈ Finset.range m, ((j : ℤ)+1)*(E j-E (j+1))) =
    (∑ j ∈ Finset.range m, E j) - m*E m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    ring

theorem expand (N b : ℤ) : (2*b)^2*N = b^2*(4*N) := by ring

theorem tailCost (b s : ℤ) (h : |s| ≤ 2*b) : s^2 ≤ 4*b^2 := by
  have := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  nlinarith

theorem linear (W E : ℕ → ℤ) (m : ℕ) (D : ℤ) (hz : W m = 0)
    (h : ∀ j < m, |W j - W (j+1)| ≤ 24 * E j)
    (hs : (∑ j ∈ Finset.range m, E j) ≤ D) : |W 0| ≤ 24*D := by
  have := telescope W E m h
  rw [hz, sub_zero] at this
  omega

end PairCascade

#print axioms PairCascade.majority
#print axioms PairCascade.tail
#print axioms PairCascade.count
#print axioms PairCascade.drift
#print axioms PairCascade.pairing
#print axioms PairCascade.change
#print axioms PairCascade.charge
#print axioms PairCascade.three
#print axioms PairCascade.depth
#print axioms PairCascade.telescope
#print axioms PairCascade.budget
#print axioms PairCascade.critical
#print axioms PairCascade.firstExit
#print axioms PairCascade.moment
#print axioms PairCascade.expand
#print axioms PairCascade.tailCost
#print axioms PairCascade.linear
