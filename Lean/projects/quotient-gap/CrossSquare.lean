import OddJoint

namespace CrossSquare

open ArithmeticFunction

theorem band (n x y : ℕ) (hx : 81*x ≤ n ∧ n < 82*x) (hy : 81*y ≤ n ∧ n < 82*y) :
    n < 85*x ∧ 85*x < 95*y ∧ 95*y < 119*x ∧ 119*x < 133*y ∧ (133*y)^2 ≤ 3*n^2 := by
  have h := Nat.mul_le_mul hy.1 hy.1
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  nlinarith

theorem mask (n x y : ℕ) (hx : 81*x ≤ n ∧ n < 82*x) (hy : 81*y ≤ n ∧ n < 82*y) :
    3*n^2 < 2*(85*x)*(119*y) ∧ 2*(95*x)*(133*y) ≤ 4*n^2 := by
  have h := Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2
  have k := Nat.mul_le_mul hx.1 hy.1
  constructor <;> nlinarith

theorem early (x y Q : ℕ) (h : x % 8 = y % 8) (ho : x % 2 = 1) (hq : 8 ∣ Q) :
    ¬ Q ∣ 85*x+119*y ∧ ¬ Q ∣ 95*x+133*y := by
  constructor <;> intro he <;> have := Nat.mod_eq_zero_of_dvd (dvd_trans hq he) <;> omega

theorem reverseProduct (x y : ℕ) :
    (85*x)*(119*y) = (85*y)*(119*x) ∧ (95*x)*(133*y) = (95*y)*(133*x) := by
  constructor <;> ring

theorem sameRatio (x y : ℕ) : 119*y*(95*x) = 133*y*(85*x) := by ring

theorem dependent (p q r s : ℤ) :
    (p+r) - (p+s) - (q+r) + (q+s) = 0 := by ring

theorem separate (p q r s : ℤ) (hp : p ≠ q) (hr : r ≠ s) :
    p*r - p*s - q*r + q*s ≠ 0 := by
  rw [show p*r - p*s - q*r + q*s = (p-q)*(r-s) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hr)

theorem lift (p q x : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hc : p.Coprime q) (hd : (p*q).Coprime x) : moebius (p*q*x) = moebius x := by
  rw [isMultiplicative_moebius.map_mul_of_coprime hd,
      isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime hp, moebius_apply_prime hq]
  ring

def good (x : ℕ) : Prop :=
  Nat.Coprime 85 x ∧ Nat.Coprime 119 x ∧ Nat.Coprime 95 x ∧ Nat.Coprime 133 x

theorem edge (x y : ℕ) (hx : good x) (hy : good y) :
    4*moebius (85*x)*moebius (119*y) + 4*moebius (95*x)*moebius (133*y) =
    8*moebius x*moebius y := by
  have a : moebius (85*x) = moebius x := lift 5 17 x (by decide) (by decide) (by decide) hx.1
  have b : moebius (119*y) = moebius y := lift 7 17 y (by decide) (by decide) (by decide) hy.2.1
  have c : moebius (95*x) = moebius x := lift 5 19 x (by decide) (by decide) (by decide) hx.2.2.1
  have d : moebius (133*y) = moebius y := lift 7 19 y (by decide) (by decide) (by decide) hy.2.2.2
  rw [a,b,c,d]
  ring

def block (V : Finset ℕ) : ℤ :=
  ∑ x ∈ V, ∑ y ∈ V, (4*moebius (85*x)*moebius (119*y) + 4*moebius (95*x)*moebius (133*y))

theorem square (V : Finset ℕ) (h : ∀ x ∈ V, good x) :
    block V = 8*(∑ x ∈ V, moebius x)^2 := by
  unfold block
  rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y hy => edge x y (h x hx) (h y hy)

theorem nonneg (V : Finset ℕ) (h : ∀ x ∈ V, good x) : 0 ≤ block V := by
  rw [square V h]
  positivity

theorem oneCap (V : Finset ℕ) (h : ∀ x ∈ V, good x) (M A : ℤ)
    (he : M-A = -block V) : M ≤ A := by
  have := nonneg V h
  omega

theorem returnBound (V : Finset ℕ) (h : ∀ x ∈ V, good x) (L U B : ℤ)
    (he : L = block V + U) :
    |L| ≤ B ↔ -B - 8*(∑ x ∈ V, moebius x)^2 ≤ U ∧ U ≤ B - 8*(∑ x ∈ V, moebius x)^2 := by
  rw [square V h] at he
  rw [abs_le]
  omega

def ready (x : ℕ) : Prop :=
  good x ∧ Nat.Coprime 97 x ∧ Nat.Coprime 115 x ∧ Nat.Coprime 91 x ∧ Nat.Coprime 127 x

theorem ranges (n x y : ℕ) (hx : 81*x ≤ n ∧ n < 82*x) (hy : 81*y ≤ n ∧ n < 82*y) :
    85*x < 91*y ∧ 91*x < 95*y ∧ 95*x < 97*y ∧ 97*x < 115*y ∧
    115*x < 119*y ∧ 119*x < 127*y ∧ 127*x < 133*y := by omega

theorem extraMask (x y : ℕ) :
    2*(85*x)*(119*y) ≤ 2*(97*x)*(115*y) ∧
    2*(97*x)*(115*y) ≤ 2*(91*x)*(127*y) ∧
    2*(91*x)*(127*y) ≤ 2*(95*x)*(133*y) := by
  constructor
  · nlinarith [Nat.zero_le (x*y)]
  constructor <;> nlinarith [Nat.zero_le (x*y)]

theorem extraEarly (x y Q : ℕ) (h : x % 8 = y % 8) (ho : x % 2 = 1) (hq : 8 ∣ Q) :
    ¬ Q ∣ 97*x+115*y ∧ ¬ Q ∣ 91*x+127*y := by
  constructor <;> intro he <;> have := Nat.mod_eq_zero_of_dvd (dvd_trans hq he) <;> omega

theorem flip (p x : ℕ) (hp : p.Prime) (hx : p.Coprime x) :
    moebius (p*x) = -moebius x := by
  rw [isMultiplicative_moebius.map_mul_of_coprime hx, moebius_apply_prime hp]
  ring

theorem counterEdge (x y : ℕ) (hx : ready x) (hy : ready y) :
    4*moebius (97*x)*moebius (115*y) + 4*moebius (91*x)*moebius (127*y) =
    -(8*moebius x*moebius y) := by
  have a := flip 97 x (by decide) hx.2.1
  have b : moebius (115*y) = moebius y := lift 5 23 y (by decide) (by decide) (by decide) hy.2.2.1
  have c : moebius (91*x) = moebius x := lift 7 13 x (by decide) (by decide) (by decide) hx.2.2.2.1
  have d := flip 127 y (by decide) hy.2.2.2.2
  rw [a,b,c,d]
  ring

theorem cancel (X Y : Finset ℕ) (hx : ∀ x ∈ X, ready x) (hy : ∀ y ∈ Y, ready y) :
    (∑ x ∈ X, ∑ y ∈ Y, ((4*moebius (85*x)*moebius (119*y) + 4*moebius (95*x)*moebius (133*y)) +
      (4*moebius (97*x)*moebius (115*y) + 4*moebius (91*x)*moebius (127*y)))) = 0 := by
  refine Finset.sum_eq_zero fun x h => Finset.sum_eq_zero fun y k => ?_
  rw [edge x y (hx x h).1 (hy y k).1, counterEdge x y (hx x h) (hy y k), add_neg_cancel]

theorem productPhase {α : Type} (V : Finset α) (z : α → ℂ) :
    (∑ a ∈ V, z a)^2 = ∑ a ∈ V, ∑ b ∈ V, z a * z b := by
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

theorem bins (x y u : ℝ) (i j k : ℤ)
    (hx : (i : ℝ) ≤ x ∧ x < (i : ℝ)+1)
    (hy : (j : ℝ) ≤ y ∧ y < (j : ℝ)+1)
    (hu : (k : ℝ) ≤ u ∧ u < (k : ℝ)+1) :
    (x+y ≤ u → i+j ≤ k) ∧ (i+j ≤ k → u < x+y → x+y < u+2) := by
  constructor
  · intro h
    by_contra! hn
    have he : (k : ℝ)+1 ≤ (i : ℝ)+j := by exact_mod_cast (show k+1 ≤ i+j by omega)
    linarith
  · intro h _
    have he : (i : ℝ)+j ≤ k := by exact_mod_cast h
    linarith

theorem logWidth (n a b : ℝ) (ha : 0 < a) (hb : a < b)
    (ht : b ≤ 2*n) (hw : n*(Real.log b - Real.log a) < 2) : b-a < 4 := by
  have hp : 0 < b := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos ha hp)
  rw [Real.log_div ha.ne' hp.ne'] at h
  have hu : b-a ≤ b*(Real.log b - Real.log a) := by
    have hz := (le_sub_iff_add_le.mp h)
    rw [le_div_iff₀ hp] at hz
    nlinarith
  have hd : 0 ≤ Real.log b - Real.log a := sub_nonneg.mpr (Real.log_le_log ha hb.le)
  nlinarith [mul_le_mul_of_nonneg_right ht hd]

theorem frequencyReturn (L F A B E n : ℤ) (he : L = F-A-B-E)
    (ha : |A| ≤ 2*n) (hb : |B| ≤ 2*n) (hd : |E| ≤ 8*n) :
    |L-F| ≤ 12*n := by
  rw [abs_le] at ha hb hd ⊢
  omega

theorem synthesis {α β : Type} (V : Finset α) (J : Finset β) (z : β → α → ℂ) (c : β → ℂ) :
    (∑ k ∈ J, c k * (∑ a ∈ V, z k a)^2) =
      ∑ a ∈ V, ∑ b ∈ V, ∑ k ∈ J, c k * (z k a * z k b) := by
  simp_rw [productPhase, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end CrossSquare

#print axioms CrossSquare.synthesis

#print axioms CrossSquare.productPhase
#print axioms CrossSquare.bins
#print axioms CrossSquare.logWidth
#print axioms CrossSquare.frequencyReturn

#print axioms CrossSquare.ranges
#print axioms CrossSquare.extraMask
#print axioms CrossSquare.extraEarly
#print axioms CrossSquare.flip
#print axioms CrossSquare.counterEdge
#print axioms CrossSquare.cancel

#print axioms CrossSquare.band
#print axioms CrossSquare.mask
#print axioms CrossSquare.early
#print axioms CrossSquare.reverseProduct
#print axioms CrossSquare.sameRatio
#print axioms CrossSquare.dependent
#print axioms CrossSquare.separate
#print axioms CrossSquare.lift
#print axioms CrossSquare.edge
#print axioms CrossSquare.square
#print axioms CrossSquare.nonneg
#print axioms CrossSquare.oneCap
#print axioms CrossSquare.returnBound
