import Init

namespace MicaPrime31

/-! ### 1. Exact Prime-Direction Invariances (g = p and p | t at g = 1) -/

theorem sign_flip_invariance_both_div (wa wc : Int) :
    (-wa) * (-wc) = wa * wc := by
  simp [Int.neg_mul, Int.mul_neg]

theorem coprime_div_gap_neither_div (a c p : Nat) (hcop : Nat.gcd a c = 1)
    (hle : a ≤ c) (hdvd : p ∣ (c - a)) (hp : 1 < p) :
    ¬ (p ∣ a) ∧ ¬ (p ∣ c) := by
  have hsum : a + (c - a) = c := Nat.add_sub_of_le hle
  constructor
  · intro hpa
    have hpc : p ∣ c := by
      rw [← hsum]
      exact Nat.dvd_add hpa hdvd
    have hg : p ∣ Nat.gcd a c := Nat.dvd_gcd hpa hpc
    rw [hcop] at hg
    have hle1 : p ≤ 1 := Nat.le_of_dvd (by decide) hg
    omega
  · intro hpc
    have hpa : p ∣ a := by
      have hsub : c - (c - a) = a := by omega
      rw [← hsub]
      exact Nat.dvd_sub hpc hdvd
    have hg : p ∣ Nat.gcd a c := Nat.dvd_gcd hpa hpc
    rw [hcop] at hg
    have hle1 : p ≤ 1 := Nat.le_of_dvd (by decide) hg
    omega

/-! ### 2. Order-Independence of Prime Flips -/

def flipAt (p : Nat) (w : Nat → Int) (n : Nat) : Int :=
  if p ∣ n then -w n else w n

theorem prefix_flip_commutes (p q : Nat) (w : Nat → Int) (n : Nat) :
    flipAt p (flipAt q w) n = flipAt q (flipAt p w) n := by
  unfold flipAt
  by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq]

/-! ### 3. Fixed Finite Prime Prefix Periodicity Obstruction -/

theorem fixed_prefix_periodic_all_pos (Q a c : Nat) (w : Nat → Int)
    (hper : ∀ n, w n = w (n % Q))
    (hsgn : ∀ n, w n = 1 ∨ w n = -1)
    (hle : a ≤ c) (hdvd : Q ∣ (c - a)) :
    w a * w c = 1 := by
  rcases hdvd with ⟨k, hk⟩
  have hc : c = a + Q * k := by omega
  have hmod : c % Q = a % Q := by
    rw [hc, Nat.add_mul_mod_self_left]
  rw [hper a, hper c, hmod]
  rcases hsgn (a % Q) with h1 | hm1
  · rw [h1]; decide
  · rw [hm1]; decide

/-! ### 4. Proposition 5.2 Discrete Recurrence Cost Scaling -/

theorem prop52_cost_bound (W b : Int) (hb : 0 ≤ b) (hWb : W * b ≤ 2) :
    W * (b * b) ≤ 2 * b := by
  have h1 : (W * b) * b ≤ 2 * b := Int.mul_le_mul_of_nonneg_right hWb hb
  rw [Int.mul_assoc] at h1
  exact h1

end MicaPrime31

#print axioms MicaPrime31.sign_flip_invariance_both_div
#print axioms MicaPrime31.coprime_div_gap_neither_div
#print axioms MicaPrime31.prefix_flip_commutes
#print axioms MicaPrime31.fixed_prefix_periodic_all_pos
#print axioms MicaPrime31.prop52_cost_bound
