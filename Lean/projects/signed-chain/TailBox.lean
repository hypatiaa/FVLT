import JordanCut
noncomputable section
namespace SignedCut
open RHConnections.ArithmeticFourierInversion RHConnections.CoherentEnergyBounds
open RHConnections.ArithmeticFourierShortBlocks

def L (x y : ℕ) : ℝ := ∑ k ∈ Finset.Ioc 1 y, w 1 k * cross 1 x (y/k) j

def box (a b : ℕ) : ℝ := L b b - L b a - L a b + L a a

def cut (a x y : ℕ) := ∑ r ∈ Finset.Ioc 0 a, j r * S 1 (x/r) * S 1 (y/r)

theorem cut_eq {a x y : ℕ} (ha : a ≤ x) (hy : y ≤ a) :
    cross 1 x y j = cut a x y := by
  symm
  unfold cross cut
  apply Finset.sum_subset (Finset.Ioc_subset_Ioc le_rfl ha)
  intro r hr h
  have h' : y < r := by simp only [Finset.mem_Ioc] at hr h; omega
  simp [Nat.div_eq_of_lt h',S]

theorem short_tail {a x y : ℕ} (ha : 1 ≤ a) (hx : a ≤ x) (lo : a ≤ y) (hi : y ≤ 2*a) :
    L x y = (∑ r ∈ Finset.Ioc 0 a, j r * S 1 (x/r)) - cut a x y := by
  have eq : ∑ k ∈ Finset.Ioc 0 y, w 1 k * cut a x (y/k) =
      ∑ r ∈ Finset.Ioc 0 a, j r * S 1 (x/r) := by
    unfold cut
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr,hr'⟩ := Finset.mem_Ioc.mp hr
    have swap (k : ℕ) : y/k/r = y/r/k := by rw [Nat.div_div_eq_div_mul,Nat.mul_comm,Nat.div_div_eq_div_mul]
    simp_rw [swap,mul_left_comm (w 1 _) (j r * _)]
    rw [← Finset.mul_sum,extend_cancel 1 (y/r) y ((Nat.le_div_iff_mul_le hr).mpr
      (by simpa using hr'.trans lo)) (Nat.div_le_self _ _),mul_one]
  rw [show Finset.Ioc 0 y = insert 1 (Finset.Ioc 1 y) by ext i; simp; omega,
    Finset.sum_insert (by simp),w_one,one_mul,Nat.div_one] at eq
  rw [← eq,add_sub_cancel_left]
  unfold L
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := (Finset.mem_Ioc.mp hk).1
  have hka : y/k ≤ a := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr
    have h := Nat.mul_le_mul_left (a+1) (show 2 ≤ k by omega)
    exact lt_of_lt_of_le (by omega) h
  rw [cut_eq hx hka]

theorem box_identity {a b : ℕ} (ha : 1 ≤ a) (lo : a ≤ b) (hi : b ≤ 2*a) :
    box a b = - ∑ r ∈ Finset.Ioc 0 a, j r * (S 1 (b/r) - S 1 (a/r))^2 := by
  unfold box
  rw [short_tail ha lo lo hi,short_tail ha lo le_rfl (by omega),
      short_tail ha le_rfl lo hi,short_tail ha le_rfl le_rfl (by omega)]
  unfold cut
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem per_site {a b r : ℕ} (lo : a ≤ b) (hr : 1 ≤ r) :
    j r * (S 1 (b/r) - S 1 (a/r))^2 ≤
      4 * ((b:ℝ)-a)^2 * (1/(r:ℝ) - 1/((r:ℝ)+1)) + 2 := by
  have p : (1:ℝ) ≤ r := by exact_mod_cast hr
  have rp : (0:ℝ) < r := by linarith
  have d : (↑(b/r):ℝ) - (↑(a/r):ℝ) ≤ ((b:ℝ)-a)/r + 1 := by
    have l : a < (a/r+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (by omega)
    have m := Nat.div_mul_le_self b r
    have u : (a:ℝ) < (↑(a/r)+1)*(r:ℝ) := by exact_mod_cast l
    have v : (↑(b/r):ℝ)*(r:ℝ) ≤ b := by exact_mod_cast m
    rw [← sub_le_iff_le_add,le_div_iff₀ rp]
    nlinarith
  have lip := (scalar_S_lipschitz 1 _ _ (Nat.div_le_div_right lo : a/r ≤ b/r)).trans d
  have f : 2*(((b:ℝ)-a)/r)^2 ≤ 4*((b:ℝ)-a)^2*(1/(r:ℝ) - 1/((r:ℝ)+1)) := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg ((b:ℝ)-a)) (sub_nonneg.mpr p)]
  apply (mul_le_mul_of_nonneg_right (j_le_one r) (sq_nonneg _)).trans
  rw [one_mul]
  have t := pow_le_pow_left₀ (abs_nonneg _) lip 2
  rw [sq_abs] at t
  nlinarith [sq_nonneg (((b:ℝ)-a)/r - 1)]

theorem tele (R a : ℕ) (h : R ≤ a) :
    ∑ r ∈ Finset.Ioc R a, (1/(r:ℝ) - 1/((r:ℝ)+1)) =
    1/((R:ℝ)+1) - 1/((a:ℝ)+1) := by
  induction a, h using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    rw [show Finset.Ioc R (a+1) = insert (a+1) (Finset.Ioc R a) by ext; simp; omega,
      Finset.sum_insert (by simp),ih,Nat.cast_add,Nat.cast_one]
    ring

def low (a b R : ℕ) := ∑ r ∈ Finset.Ioc 0 R, j r * (S 1 (b/r) - S 1 (a/r))^2

theorem control {a b R : ℕ} (ha : 1 ≤ a) (lo : a ≤ b) (hi : b ≤ 2*a) (hr : R ≤ a) :
    0 ≤ -box a b - low a b R ∧
    -box a b - low a b R ≤ 4*((b:ℝ)-a)^2 / ((R:ℝ)+1) + 2*(a:ℝ) := by
  rw [box_identity ha lo hi,neg_neg]
  unfold low
  rw [show Finset.Ioc 0 a = Finset.Ioc 0 R ∪ Finset.Ioc R a by ext; simp; omega,
      Finset.sum_union (Finset.disjoint_left.mpr (fun i h g =>
        (Nat.not_lt_of_ge (Finset.mem_Ioc.mp h).2) (Finset.mem_Ioc.mp g).1)),add_sub_cancel_left]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (j_nonneg i) (sq_nonneg _)
  · apply le_trans (Finset.sum_le_sum (fun r h => per_site lo
      (show 1 ≤ r from lt_of_le_of_lt (Nat.zero_le R) (Finset.mem_Ioc.mp h).1)))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,tele R a hr,Finset.sum_const,
        Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub hr,mul_sub,← mul_div_assoc,mul_one]
    have t : 0 ≤ 4*((b:ℝ)-a)^2 * (1/((a:ℝ)+1)) := by positivity
    linarith [Nat.cast_nonneg (α:=ℝ) R]

theorem root_band {a b : ℕ} (ha : 1 ≤ a) (lo : a ≤ b) (hi : b ≤ 2*a)
    (width : ((b:ℝ)-a)^2 ≤ a) : -(6*(a:ℝ)) ≤ box a b ∧ box a b ≤ 0 := by
  have q := control ha lo hi (Nat.zero_le a)
  simp [low] at q
  constructor <;> linarith

end SignedCut
