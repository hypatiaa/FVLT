import AxisDepth
import Mathlib
open ArithmeticFunction AxisDepth
noncomputable section
namespace WeilMasks

def bill (n h m D : ℝ) := (1+h)*m + D + h*n^2*((1+h)*m+D*h)

theorem scale (n m D : ℝ) (hn : 0<n) :
    n * bill n (1/n) m D = n^2*m + (2*m+2*D)*n + m := by
  unfold bill
  field_simp
  ring

theorem oneSide (n m D E W : ℝ) (hn : 1 ≤ n) (hm : 0 ≤ m)
    (h : (1/n)*(n^2*m+W-E*n) ≤ bill n (1/n) m D) :
    W ≤ (3*m+2*D+E)*n := by
  have p : 0<n := by linarith
  have k := mul_le_mul_of_nonneg_left h p.le
  rw [scale n m D p, ← mul_assoc, mul_one_div_cancel p.ne'] at k
  nlinarith

theorem transfer (n m D E W : ℝ) (hn : 1 ≤ n) (hm : 0 ≤ m)
    (upper : (1/n)*(n^2*m+W-E*n) ≤ bill n (1/n) m D)
    (lower : (1/n)*(n^2*m+ -W-E*n) ≤ bill n (1/n) m D) :
    |W| ≤ (3*m+2*D+E)*n := by
  exact abs_le.mpr ⟨neg_le.mp (oneSide _ _ _ _ _ hn hm lower),oneSide _ _ _ _ _ hn hm upper⟩

def low (n a : ℕ) := 20*n < 20*a ∧ 20*a ≤ 22*n
def mid (n a : ℕ) := 25*n ≤ 20*a ∧ 20*a ≤ 27*n
def high (n a : ℕ) := 30*n ≤ 20*a ∧ 20*a ≤ 32*n

theorem blocks (n a b c d : ℕ) (hn : 0<n) (ha : low n a) (hb : low n b)
    (hc : mid n c) (hd : mid n d) :
    strip n a b = 1 ∧ strip n a d = 1 ∧ strip n c d = 2 := by
  unfold low at ha hb
  unfold mid at hc hd
  have e : 2*a*b ≤ 3*n^2 := by nlinarith
  have f : 2*a*d ≤ 3*n^2 := by nlinarith
  have g : 3*n^2 < 2*c*d ∧ 2*c*d ≤ 4*n^2 := by constructor <;> nlinarith
  norm_num [strip,not_lt.mpr e,not_lt.mpr f,g.1,g.2]

theorem outer (n a b c d : ℕ) (hn : 0<n) (ha : low n a) (hb : low n b)
    (hc : high n c) (hd : high n d) :
    strip n a b = 1 ∧ strip n a d = 2 ∧ strip n c d = 1 := by
  unfold low at ha hb
  unfold high at hc hd
  have e : 2*a*b ≤ 3*n^2 := by nlinarith
  have f : 3*n^2 < 2*a*d ∧ 2*a*d ≤ 4*n^2 := by constructor <;> nlinarith
  have g : 4*n^2 < 2*c*d := by nlinarith
  norm_num [strip,not_lt.mpr e,not_le.mpr g,f.1,f.2]

theorem rectangle (n : ℕ) (s t : Finset ℕ) (x y K : ℂ)
    (hs : ∀ a ∈ s, (moebius a : ℂ) = x) (ht : ∀ b ∈ t, (moebius b : ℂ) = y)
    (hk : ∀ a ∈ s, ∀ b ∈ t, strip n a b = K) :
    (∑ a ∈ s, ∑ b ∈ t, (moebius a : ℂ)*(moebius b : ℂ)*strip n a b) =
    s.card * (t.card:ℂ) * (x*y*K) := by
  calc
    _ = ∑ _a ∈ s, ∑ _b ∈ t, x*y*K := by
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      rw [hs a ha,ht b hb,hk a ha b hb]
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

theorem masks (n : ℕ) (s t : Finset ℕ) (x K L : ℂ)
    (hd : Disjoint s t) (hc : s.card=t.card) (hx : x^2=1)
    (hs : ∀ a ∈ s, (moebius a : ℂ) = x) (ht : ∀ b ∈ t, (moebius b : ℂ) = -x)
    (aa : ∀ a ∈ s, ∀ b ∈ s, strip n a b = 1)
    (ab : ∀ a ∈ s, ∀ b ∈ t, strip n a b = K)
    (bb : ∀ a ∈ t, ∀ b ∈ t, strip n a b = L) :
    (∑ a ∈ s ∪ t, (moebius a : ℂ)) = 0 ∧
    mass (s ∪ t) n = (t.card:ℂ)^2*(1-2*K+L) := by
  constructor
  · rw [Finset.sum_union hd,Finset.sum_congr rfl hs,Finset.sum_congr rfl ht]
    simp [hc]
  · have ba : ∀ b ∈ t, ∀ a ∈ s, strip n b a = K := by
      intro b hb a ha
      rw [← ab a ha b hb]
      unfold strip
      rw [mul_right_comm 2 b a]
    unfold mass
    rw [Finset.sum_union hd]
    simp only [Finset.sum_union hd,Finset.sum_add_distrib]
    rw [rectangle n s s x x 1 hs hs aa,rectangle n s t x (-x) K hs ht ab,
      rectangle n t s (-x) x K ht hs ba,rectangle n t t (-x) (-x) L ht ht bb,hc]
    ring_nf
    rw [hx]
    ring

def plus (x : ℝ) := max x 0
def minus (x : ℝ) := max (-x) 0

theorem exclusive (x : ℝ) : plus x * minus x = 0 ∧
    2*plus x = |x|+x ∧ 2*minus x = |x|+ -x := by
  unfold plus minus
  rcases le_total 0 x with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
    constructor
    · ring
    constructor <;> ring
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]
    constructor
    · ring
    constructor <;> ring

theorem positiveTransfer {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (n m D E : ℝ) (hn : 1 ≤ n) (hm : 0 ≤ m)
    (main : ∑ i ∈ s, |w i| = n^2*m)
    (pos : (1/n)*(2*(∑ i ∈ s, plus (w i))-E*n) ≤ bill n (1/n) m D)
    (neg : (1/n)*(2*(∑ i ∈ s, minus (w i))-E*n) ≤ bill n (1/n) m D) :
    |∑ i ∈ s, w i| ≤ (3*m+2*D+E)*n := by
  apply transfer n m D E _ hn hm
  · rw [Finset.mul_sum,Finset.sum_congr rfl (fun i _ => (exclusive (w i)).2.1),
      Finset.sum_add_distrib,main] at pos
    exact pos
  · rw [Finset.mul_sum,Finset.sum_congr rfl (fun i _ => (exclusive (w i)).2.2),
      Finset.sum_add_distrib,main,Finset.sum_neg_distrib] at neg
    exact neg

theorem coefficients : (1-2*(1:ℂ)+2)=1 ∧ (1-2*(2:ℂ)+1) = -2 := by
  norm_num

theorem slack (n h m D E W : ℝ) :
    bill n h m D - h*(n^2*m+W-E*n) =
      (m+D)*(1-h*n)^2 + h*(m+(2*(m+D)+E)*n-W) := by
  unfold bill
  ring

theorem sharp (n m D E W : ℝ) (hn : 0<n) (hd : 0 ≤ m+D) :
    (∀ h : ℝ, 0<h → h*(n^2*m+W-E*n) ≤ bill n h m D) ↔
    W ≤ m+(2*(m+D)+E)*n := by
  constructor
  · intro h
    have e := sub_nonneg.mpr (h (1/n) (by positivity))
    rw [slack,one_div_mul_cancel hn.ne',sub_self,zero_pow (by decide : 2 ≠ 0),
        mul_zero,zero_add] at e
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right e (by positivity))
  · intro hw h hh
    rw [← sub_nonneg,slack]
    exact add_nonneg (mul_nonneg hd (sq_nonneg _)) (mul_nonneg hh.le (sub_nonneg.mpr hw))

theorem exactTest (n m D E W : ℝ) (hn : 0<n) (hd : 0 ≤ m+D) :
    ((∀ h : ℝ, 0<h → h*(n^2*m+W-E*n) ≤ bill n h m D) ∧
     (∀ h : ℝ, 0<h → h*(n^2*m+ -W-E*n) ≤ bill n h m D)) ↔
    |W| ≤ m+(2*(m+D)+E)*n := by
  rw [sharp n m D E W hn hd,sharp n m D E (-W) hn hd,abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

end WeilMasks
#print axioms WeilMasks.slack
#print axioms WeilMasks.sharp
#print axioms WeilMasks.exactTest
#print axioms WeilMasks.exclusive
#print axioms WeilMasks.positiveTransfer
#print axioms WeilMasks.coefficients
#print axioms WeilMasks.scale
#print axioms WeilMasks.oneSide
#print axioms WeilMasks.transfer
#print axioms WeilMasks.blocks
#print axioms WeilMasks.outer
#print axioms WeilMasks.rectangle
#print axioms WeilMasks.masks
