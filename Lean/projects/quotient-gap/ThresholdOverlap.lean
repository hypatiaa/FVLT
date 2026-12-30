import Mathlib

namespace ThresholdOverlap
open Finset

def step (x t : ℤ) : ℤ := if x ≤ t then 1 else 0
def pulse (x t : ℤ) : ℤ := step x t - step 0 t
def overlap2 (x y : ℤ) : ℤ := |x| + |y| - |x-y|

theorem stepTotal (l h x : ℤ) (lx : l ≤ x) (xh : x ≤ h) :
    (∑ t ∈ Ico l h, step x t) = h-x := by
  have he : (Ico l h).filter (fun t => x ≤ t) = Ico x h := by
    ext t
    simp only [mem_filter, mem_Ico]
    omega
  unfold step
  rw [← sum_filter, he, sum_const, Int.card_Ico]
  simp [Int.toNat_of_nonneg (sub_nonneg.mpr xh)]

theorem pulseTotal (l h x : ℤ) (lz : l ≤ 0) (zh : 0 ≤ h) (lx : l ≤ x) (xh : x ≤ h) :
    (∑ t ∈ Ico l h, pulse x t) = -x := by
  unfold pulse
  rw [sum_sub_distrib, stepTotal l h x lx xh, stepTotal l h 0 lz zh]
  ring

theorem ordered (x y t : ℤ) (xy : x ≤ y) :
    (step x t - step y t)^2 = step x t - step y t := by
  unfold step
  split_ifs <;> norm_num
  omega

theorem distance (l h x y : ℤ) (lx : l ≤ x) (xh : x ≤ h) (ly : l ≤ y) (yh : y ≤ h) :
    (∑ t ∈ Ico l h, (step x t - step y t)^2) = |x-y| := by
  rcases le_total x y with a|a
  · simp_rw [ordered x y _ a]
    rw [sum_sub_distrib, stepTotal l h x lx xh, stepTotal l h y ly yh,
      abs_of_nonpos (sub_nonpos.mpr a)]
    ring
  · simp_rw [sub_sq_comm (step x _) (step y _), ordered y x _ a]
    rw [sum_sub_distrib, stepTotal l h y ly yh, stepTotal l h x lx xh,
      abs_of_nonneg (sub_nonneg.mpr a)]
    ring

theorem gram (l h x y : ℤ) (lz : l ≤ 0) (zh : 0 ≤ h)
    (lx : l ≤ x) (xh : x ≤ h) (ly : l ≤ y) (yh : y ≤ h) :
    2 * (∑ t ∈ Ico l h, pulse x t * pulse y t) = overlap2 x y := by
  have hp (t : ℤ) : 2 * (pulse x t * pulse y t) =
      (step x t-step 0 t)^2 + (step y t-step 0 t)^2 - (step x t-step y t)^2 := by
    unfold pulse
    ring
  rw [mul_sum]
  simp_rw [hp]
  rw [sum_sub_distrib, sum_add_distrib, distance l h x 0 lx xh lz zh,
    distance l h y 0 ly yh lz zh, distance l h x y lx xh ly yh, sub_zero, sub_zero]
  rfl

theorem separated (x y : ℤ) (hx : x ≤ 0) (hy : 0 ≤ y) : overlap2 x y = 0 := by
  unfold overlap2
  rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by omega : x-y ≤ 0)]
  ring

theorem sameSide (x y : ℤ) (hx : 0 ≤ x) (xy : x ≤ y) : overlap2 x y = 2*x := by
  unfold overlap2
  rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans xy), abs_of_nonpos (sub_nonpos.mpr xy)]
  ring

def delta (s : Finset ℕ) (w f : ℕ → ℤ) (t : ℤ) : ℤ :=
  ∑ i ∈ s, w i * pulse (f i) t

theorem energy (s : Finset ℕ) (w f : ℕ → ℤ) (l h : ℤ)
    (lz : l ≤ 0) (zh : 0 ≤ h) (hf : ∀ i ∈ s, l ≤ f i ∧ f i ≤ h) :
    2 * (∑ t ∈ Ico l h, delta s w f t ^ 2) =
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * overlap2 (f i) (f j) := by
  unfold delta
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← gram l h (f i) (f j) lz zh (hf i hi).1 (hf i hi).2 (hf j hj).1 (hf j hj).2,
    mul_sum, mul_sum]
  exact sum_congr rfl fun t _ => by ring

theorem signed (s : Finset ℕ) (w f : ℕ → ℤ) (l h : ℤ)
    (lz : l ≤ 0) (zh : 0 ≤ h) (hf : ∀ i ∈ s, l ≤ f i ∧ f i ≤ h) :
    (∑ t ∈ Ico l h, delta s w f t) = -(∑ i ∈ s, w i * f i) := by
  unfold delta
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_sum, pulseTotal l h (f i) lz zh (hf i hi).1 (hf i hi).2, mul_neg]

theorem bound (s : Finset ℤ) (g : ℤ → ℤ) :
    (∑ t ∈ s, |g t|)^2 ≤ (s.card : ℤ) * ∑ t ∈ s, (g t)^2 := by
  simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℤ)) (fun t => |g t|)

theorem sufficient (s : Finset ℤ) (g : ℤ → ℤ) (B : ℤ) (hb : 0 ≤ B)
    (he : (s.card : ℤ) * (∑ t ∈ s, (g t)^2) ≤ B^2) :
    (∑ t ∈ s, |g t|) ≤ B := by
  nlinarith [bound s g]

theorem aggregate (bins : Finset ℕ) (cuts : ℕ → Finset ℤ) (g : ℕ → ℤ → ℤ)
    (B : ℕ → ℤ) (hb : ∀ i ∈ bins, 0 ≤ B i)
    (localCost : ∀ i ∈ bins, ((cuts i).card : ℤ) * (∑ t ∈ cuts i, (g i t)^2) ≤ (B i)^2) :
    (∑ i ∈ bins, ∑ t ∈ cuts i, |g i t|) ≤ ∑ i ∈ bins, B i := by
  exact sum_le_sum fun i hi => sufficient _ _ _ (hb i hi) (localCost i hi)

theorem allowance (s : Finset ℤ) (g : ℤ → ℤ) (diag cross B : ℤ) (hb : 0 ≤ B)
    (splitE : (∑ t ∈ s, (g t)^2) = diag + cross)
    (credit : (s.card : ℤ)*cross ≤ B^2 - (s.card : ℤ)*diag) :
    (∑ t ∈ s, |g t|) ≤ B := by
  apply sufficient s g B hb
  rw [splitE, mul_add]
  linarith

-- At n=41 the coprime-to-six interval also contains the zero-weight site 49.
open ArithmeticFunction

def sites : List ℕ := [43,47,53,55,59,61,65,67,71]
def sign41 (d : ℕ) : ℤ := if d = 55 ∨ d = 65 then 1 else -1
def bin41 (d : ℕ) := 16*(d-41)/41
def row41 (d : ℕ) : ℤ :=
  (sites.map fun e => sign41 e * (if 3*41^2 < 2*d*e ∧ 2*d*e ≤ 4*41^2 then 2 else 1)).sum

theorem population :
    71^2 ≤ 3*(41:ℕ)^2 ∧ 3*(41:ℕ)^2 < 72^2 ∧
    ((List.range 72).filter fun d => decide (41 < d ∧ Nat.Coprime d 6 ∧ d ≠ 49)) = sites ∧
    sites.Nodup := by
  decide

theorem excluded : moebius 49 = 0 := by
  rw [show (49:ℕ) = 7^2 by decide, moebius_apply_prime_pow (show Nat.Prime 7 by decide) (by decide)]
  simp

theorem arithmetic (d : ℕ) (hd : d ∈ sites) : moebius d = sign41 d := by
  have h₁ : moebius 55 = 1 := by
    rw [show (55:ℕ) = 5*11 by decide, IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius
      (show Nat.Coprime 5 11 by decide), moebius_apply_prime (show Nat.Prime 5 by decide),
      moebius_apply_prime (show Nat.Prime 11 by decide)]
    norm_num
  have h₂ : moebius 65 = 1 := by
    rw [show (65:ℕ) = 5*13 by decide, IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius
      (show Nat.Coprime 5 13 by decide), moebius_apply_prime (show Nat.Prime 5 by decide),
      moebius_apply_prime (show Nat.Prime 13 by decide)]
    norm_num
  simp [sites] at hd
  rcases hd with h|h|h|h|h|h|h|h|h <;> subst d <;>
    first | exact h₁ | exact h₂ | exact moebius_apply_prime (by decide)

def off41 (d e : ℕ) : ℤ :=
  if d < e ∧ bin41 d = bin41 e then sign41 d * sign41 e * overlap2 (row41 d) (row41 e)
  else 0

theorem reinforce :
    (sites.filter fun d => bin41 d == 7) = [59,61] ∧
    row41 59 = -7 ∧ row41 61 = -7 ∧
    (sites.map fun d => (sites.map (off41 d)).sum).sum = 14 ∧
    (sites.map fun d => |row41 d|).sum = 65 := by
  decide +kernel

theorem scaled (s : Finset ℤ) (g : ℤ → ℤ) (D X K B : ℤ) (hb : 0 ≤ B)
    (hs : (∑ t ∈ s, g t ^ 2) = D + X) (hx : X ≤ K * D)
    (hd : (s.card : ℤ) * ((1+K)*D) ≤ B^2) :
    (∑ t ∈ s, |g t|) ≤ B := by
  apply sufficient s g B hb
  rw [hs]
  exact (mul_le_mul_of_nonneg_left (show D+X ≤ (1+K)*D by linarith)
    (by positivity : (0:ℤ) ≤ s.card)).trans hd

theorem rawCost (s : Finset ℕ) (w f : ℕ → ℤ) (l h : ℤ)
    (lz : l ≤ 0) (zh : 0 ≤ h) (hf : ∀ i ∈ s, l ≤ f i ∧ f i ≤ h) :
    (∑ t ∈ Ico l h, |delta s w f t|) ≤ ∑ i ∈ s, |w i| * |f i| := by
  unfold delta
  refine le_trans (sum_le_sum fun t _ => abs_sum_le_sum_abs (fun i => w i * pulse (f i) t) s) ?_
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  have p (t : ℤ) : |pulse (f i) t| = (step (f i) t - step 0 t)^2 := by
    unfold pulse step
    split_ifs <;> norm_num
  simp_rw [abs_mul, p]
  rw [← mul_sum, distance l h (f i) 0 (hf i hi).1 (hf i hi).2 lz zh, sub_zero]

theorem jointBudget (s : Finset ℤ) (g : ℤ → ℤ) (D X n : ℤ) (hn : 0 ≤ n)
    (hs : (∑ t ∈ s, g t ^ 2) = D + X) (hx : X ≤ 2*D)
    (hd : (s.card : ℤ)*D ≤ 6*n^2) :
    (∑ t ∈ s, |g t|) ≤ 5*n := by
  apply scaled s g D X 2 (5*n) (by omega) hs hx
  nlinarith [sq_nonneg n]

end ThresholdOverlap

#print axioms ThresholdOverlap.stepTotal
#print axioms ThresholdOverlap.pulseTotal
#print axioms ThresholdOverlap.ordered
#print axioms ThresholdOverlap.distance
#print axioms ThresholdOverlap.gram
#print axioms ThresholdOverlap.separated
#print axioms ThresholdOverlap.sameSide
#print axioms ThresholdOverlap.energy
#print axioms ThresholdOverlap.signed
#print axioms ThresholdOverlap.bound
#print axioms ThresholdOverlap.sufficient
#print axioms ThresholdOverlap.aggregate
#print axioms ThresholdOverlap.allowance
#print axioms ThresholdOverlap.population
#print axioms ThresholdOverlap.arithmetic
#print axioms ThresholdOverlap.reinforce
#print axioms ThresholdOverlap.excluded
#print axioms ThresholdOverlap.scaled
#print axioms ThresholdOverlap.rawCost
#print axioms ThresholdOverlap.jointBudget
