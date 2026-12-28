import Mathlib

namespace Grid18

theorem bridge_bounds (a b y i j : ℤ)
    (left : |y - a| ≤ i) (right : |y - b| ≤ j) :
    max (a-i) (b-j) ≤ y ∧ y ≤ min (a+i) (b+j) := by
  rw [abs_le] at left right
  omega

theorem packet_bounds (a b c d l r : ℤ)
    (hl : a ≤ l ∧ l ≤ b) (hr : c ≤ r ∧ r ≤ d) :
    c-b ≤ r-l ∧ r-l ≤ d-a := by
  omega

theorem magnitude_bounds (a b p : ℤ) (hp : a ≤ p ∧ p ≤ b) :
    max 0 (max a (-b)) ≤ |p| ∧ |p| ≤ max (-a) b := by
  rw [abs_eq_max_neg]
  omega

theorem step_energy (u v : ℤ) :
    (u+v)^2 + (u-v)^2 = 2*(u^2+v^2) := by
  ring

theorem paired_exchange (s u v : ℤ) (cancel : u+v=0) :
    s+u+v = s ∧ s+v+u = s ∧ (s+u)-(s+v) = 2*u := by
  omega

theorem ordered_bounds {α β : Type} [DecidableEq β] (rows : Finset α)
    (lo actual hi : α → Finset β)
    (bounds : ∀ d ∈ rows, lo d ⊆ actual d ∧ actual d ⊆ hi d) :
    (∑ d ∈ rows, (lo d).card^2) ≤ (∑ d ∈ rows, (actual d).card^2) ∧
    (∑ d ∈ rows, (actual d).card^2) ≤ (∑ d ∈ rows, (hi d).card^2) := by
  constructor
  · exact Finset.sum_le_sum fun d hd => Nat.pow_le_pow_left
      (Finset.card_le_card (bounds d hd).1) 2
  · exact Finset.sum_le_sum fun d hd => Nat.pow_le_pow_left
      (Finset.card_le_card (bounds d hd).2) 2

theorem robust_charge (j q base upper lower : ℕ)
    (cover : q ≤ upper) (supply : lower ≤ base)
    (test : 4^(j-4)*upper ≤ lower) :
    4^(j-4)*q ≤ base := by
  exact (Nat.mul_le_mul_left _ cover).trans (test.trans supply)

theorem walk_lipschitz (f : ℕ → ℤ)
    (step : ∀ i, |f (i+1) - f i| ≤ 1)
    (i k : ℕ) : |f (i+k) - f i| ≤ (k:ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := step (i+k)
    rw [Nat.add_succ, Nat.succ_eq_add_one (i+k)]
    rw [abs_le] at h ih ⊢
    omega

theorem common_grid (f g : ℕ → ℤ)
    (step : ∀ i, |f (i+1) - f i| ≤ 1)
    (i j k : ℕ) (left : f i = g i) (right : f (i+j+k) = g (i+j+k)) :
    max (g i - j) (g (i+j+k) - k) ≤ f (i+j) ∧
    f (i+j) ≤ min (g i + j) (g (i+j+k) + k) := by
  apply bridge_bounds
  · rw [← left]
    exact walk_lipschitz f step i j
  · rw [← right, abs_sub_comm]
    exact walk_lipschitz f step (i+j) k

theorem row_certificate {α β : Type} [DecidableEq β] (rows : Finset α)
    (base demand certain possible : α → Finset β) (j : ℕ)
    (hb : ∀ d ∈ rows, certain d ⊆ base d)
    (hd : ∀ d ∈ rows, demand d ⊆ possible d)
    (test : 4^(j-4)*(∑ d ∈ rows, (possible d).card^2) ≤
      ∑ d ∈ rows, (certain d).card^2) :
    4^(j-4)*(∑ d ∈ rows, (demand d).card^2) ≤
      ∑ d ∈ rows, (base d).card^2 := by
  have b := ordered_bounds rows certain base base
    (fun d h => ⟨hb d h, Finset.Subset.refl _⟩)
  have e := ordered_bounds rows demand demand possible
    (fun d h => ⟨Finset.Subset.refl _, hd d h⟩)
  exact robust_charge j _ _ _ _ e.2 b.1 test

theorem row_credit (c u a b : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : b ≤ u) :
    c^2 - 4*u^2 + (2*c+1)*a + 4*u*b ≤ (c+a)^2 - 4*(u-b)^2 := by
  have t : a ≤ a^2 := by
    by_cases h : a = 0
    · simp [h]
    · have : 1 ≤ a := by omega
      nlinarith
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hu)]

theorem shared_choice (s : Finset ℕ) (left right : ℕ → ℤ) (flag : ℕ → Bool) :
    (∑ i ∈ s, min (left i) (right i)) ≤
    ∑ i ∈ s, if flag i then left i else right i := by
  apply Finset.sum_le_sum
  intro i _
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem stronger_credit (c u a b v : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : v ≤ u-b) :
    c^2 - 4*u^2 + (2*c+1)*a + 4*(u+v)*b ≤ (c+a)^2 - 4*(u-b)^2 := by
  have h := row_credit c (u-v) a b ha hb (by omega)
  linarith

theorem shared_imbalance (s : Finset ℕ) (left right : ℕ → ℤ) :
    2 * (∑ i ∈ s, min (left i) (right i)) =
    (∑ i ∈ s, (left i + right i)) - ∑ i ∈ s, |left i - right i| := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [abs_eq_max_neg]
  omega

end Grid18

#print axioms Grid18.bridge_bounds
#print axioms Grid18.packet_bounds
#print axioms Grid18.magnitude_bounds
#print axioms Grid18.step_energy
#print axioms Grid18.paired_exchange
#print axioms Grid18.ordered_bounds
#print axioms Grid18.robust_charge
#print axioms Grid18.walk_lipschitz
#print axioms Grid18.common_grid
#print axioms Grid18.row_certificate
#print axioms Grid18.row_credit
#print axioms Grid18.shared_choice
#print axioms Grid18.stronger_credit
#print axioms Grid18.shared_imbalance
