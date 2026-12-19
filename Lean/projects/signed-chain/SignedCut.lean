import CoherentEnergyRHBridge

noncomputable section
namespace SignedCut
open RHConnections.ArithmeticFourierInversion RHConnections.CoherentEnergyBounds
open RHConnections.CoherentEnergyMeasure

def w (B : ℕ) : ArithmeticFunction ℝ :=
  (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * h B

theorem inverse (B : ℕ) : w B * (g B * muR) = 1 := by
  unfold w
  rw [mul_assoc, ← mul_assoc (h B), mul_comm (h B) (g B), g_convolution_h, one_mul]
  exact ArithmeticFunction.coe_zeta_mul_coe_moebius

theorem w_one (B : ℕ) : w B 1 = 1 := by
  simp [w, h_apply]

theorem cancel (B n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ioc 0 n, w B k * S B (n/k) = 1 := by
  unfold S
  rw [← ArithmeticFunction.sum_Ioc_mul_eq_sum_sum, inverse]
  simp [ArithmeticFunction.one_apply,hn]

theorem extend_cancel (B n Y : ℕ) (hn : 1 ≤ n) (hy : n ≤ Y) :
    ∑ k ∈ Finset.Ioc 0 Y, w B k * S B (n/k) = 1 := by
  rw [← cancel B n hn]
  symm
  apply Finset.sum_subset (Finset.Ioc_subset_Ioc le_rfl hy)
  intro k hk hkn
  have hl : n < k := by simp only [Finset.mem_Ioc] at hk hkn; omega
  simp [Nat.div_eq_of_lt hl,S]

def cross (B X Y : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.Ioc 0 X, a r * S B (X/r) * S B (Y/r)

theorem collapse (B X Y : ℕ) (a : ℕ → ℝ) (hxy : X ≤ Y) :
    ∑ k ∈ Finset.Ioc 0 Y, w B k * cross B X (Y/k) a =
      ∑ r ∈ Finset.Ioc 0 X, a r * S B (X/r) := by
  unfold cross
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hr,hx⟩ := Finset.mem_Ioc.mp hr
  have eq (k : ℕ) : Y/k/r = Y/r/k := by rw [Nat.div_div_eq_div_mul,Nat.mul_comm,Nat.div_div_eq_div_mul]
  simp_rw [eq,mul_left_comm (w B _) (a r * _)]
  rw [← Finset.mul_sum,extend_cancel B (Y/r) Y ((Nat.le_div_iff_mul_le hr).mpr
    (by simpa using hx.trans hxy)) (Nat.div_le_self _ _),mul_one]

theorem double_collapse (B X Y : ℕ) (hx : 1 ≤ X) (hxy : X ≤ Y) :
    ∑ k ∈ Finset.Ioc 0 Y, w B k * cross B X (Y/k) (w B) = 1 := by
  rw [collapse B X Y _ hxy, cancel B X hx]

theorem tail (B X Y : ℕ) (a : ℕ → ℝ) (hx : 1 ≤ X) (hxy : X ≤ Y) :
    ∑ k ∈ Finset.Ioc 1 Y, w B k * cross B X (Y/k) a =
    (∑ r ∈ Finset.Ioc 0 X, a r * S B (X/r)) - cross B X Y a := by
  have h := collapse B X Y a hxy
  rw [show Finset.Ioc 0 Y = insert 1 (Finset.Ioc 1 Y) by ext i; simp; omega,
    Finset.sum_insert (by simp),w_one,one_mul,Nat.div_one] at h
  exact eq_sub_of_add_eq' h

end SignedCut
