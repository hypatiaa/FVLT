import ZeroPair
open Finset
namespace CharClock

def box (r t : ℤ) : ℤ :=
  if -r < t ∧ t < r then 2 else if t = -r ∨ t = r then 1 else 0

def wide (q t : ℤ) : ℤ :=
  box (4*q) t + box (4*q) (t-24*q) + box (4*q) (t+24*q)

def oddPart (q t : ℤ) : ℤ := wide q t - wide q (t+12*q)

theorem localize (q t : ℤ) (h : -7*q ≤ t ∧ t ≤ 7*q) (hq : 0 < q) :
    oddPart q t = box (4*q) t := by
  have z (u : ℤ) (hu : u < -4*q ∨ 4*q < u) : box (4*q) u = 0 := by
    unfold box
    split_ifs <;> omega
  unfold oddPart wide
  rw [z (t-24*q) (by omega),z (t+24*q) (by omega),z (t+12*q) (by omega),
      z (t+12*q-24*q) (by omega),z (t+12*q+24*q) (by omega)]
  ring

theorem recover (q t : ℤ) (h : -4*q ≤ t ∧ t ≤ 4*q) (hq : 0 < q) :
    oddPart q (t+3*q) + oddPart q (t-3*q) = 2 + box q t := by
  rw [localize q _ (by omega) hq,localize q _ (by omega) hq]
  unfold box
  split_ifs <;> omega

theorem lattice (S : Finset ℕ) (g J : ℕ → ℤ) (q : ℤ) (hq : 0 < q)
    (h : ∀ i ∈ S, -2*q ≤ J i ∧ J i ≤ 2*q) :
    ∑ i ∈ S, ∑ j ∈ S, g i * g j *
      (oddPart q (J i+J j+3*q) + oddPart q (J i+J j-3*q)) =
    ∑ i ∈ S, ∑ j ∈ S, g i * g j * (2 + box q (J i+J j)) := by
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [recover q _ (by have := h i hi; have := h j hj; omega) hq]

def tri (k : ℕ) : ℤ := if k%3=1 then 1 else if k%3=2 then -1 else 0
def oct (k : ℕ) : ℤ := if k%8=1 ∨ k%8=7 then 1 else if k%8=3 ∨ k%8=5 then -1 else 0
def chi (k : ℕ) : ℤ := tri k * oct k

theorem periodic (k : ℕ) : chi k = chi (k%24) := by
  unfold chi tri oct
  rw [Nat.mod_mod_of_dvd k (by decide : 3 ∣ 24), Nat.mod_mod_of_dvd k (by decide : 8 ∣ 24)]

theorem table : ∀ k : Fin 24, chi k =
    (if k.val % 2 = 0 ∨ k.val % 3 = 0 then 0 else if k.val < 12 then 1 else -1) := by
  decide

theorem productTable : ∀ a b : Fin 24,
    chi (a.val*b.val) = chi a * chi b := by
  set_option maxRecDepth 4000 in
    decide

theorem multiplicative (a b : ℕ) : chi (a*b) = chi a * chi b := by
  have e := productTable ⟨a%24,by omega⟩ ⟨b%24,by omega⟩
  change chi (a%24*(b%24)) = chi (a%24)*chi (b%24) at e
  rw [periodic a,periodic b,← e,periodic (a*b),Nat.mul_mod a b 24,← periodic]

theorem primitive : chi 1 ≠ chi 13 ∧ chi 1 ≠ chi 17 ∧ 1%12=13%12 ∧ 1%8=17%8 := by
  decide

theorem odd (a : ℕ) : chi (23*a) = -chi a := by
  rw [multiplicative,show chi 23 = -1 by decide, neg_one_mul]

theorem block (u : ℕ → ℝ) :
    (∑ k ∈ range 24, (chi k : ℝ)*u k) =
      u 1-u 23+ (u 5-u 19) + (u 7-u 17) + (u 11-u 13) := by
  simp [sum_range_succ, chi,tri,oct]
  ring

theorem trim (S : Finset ℕ) (u v F : ℕ → ℝ) (C E : ℝ) (hc : 0 ≤ C)
    (h : ∀ k ∈ S, |u k - v k| ≤ C)
    (he : ∑ k ∈ S, |F k| ≤ E) :
    |(∑ k ∈ S, u k*F k) - ∑ k ∈ S, v k*F k| ≤ C*E := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hc)
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (h k hk) (abs_nonneg _)

theorem cost (n C D R U V : ℝ) (hn : 0 < n)
    (hs : |R-U| ≤ C*n) (ht : |U-V| ≤ (D/n)*(n^2)) :
    |R-V| ≤ (C+D)*n := by
  have h : D/n*n^2 = D*n := by field_simp
  rw [h] at ht
  rw [abs_le] at hs ht ⊢
  constructor <;> linarith

theorem realSquare (z : ℂ) : |(z^2).re| ≤ z.re^2+z.im^2 := by
  rw [(PhaseSix.difference z).1,abs_le]
  constructor <;> nlinarith

theorem paired (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ S, ∑ k ∈ range 24, (chi k : ℝ)*f (24*j+k) =
    ∑ j ∈ S, ((f (24*j+1)-f (24*j+23)) + (f (24*j+5)-f (24*j+19)) +
      (f (24*j+7)-f (24*j+17)) + (f (24*j+11)-f (24*j+13))) := by
  apply sum_congr rfl
  intro j _
  exact block (fun k => f (24*j+k))
end CharClock
#print axioms CharClock.localize
#print axioms CharClock.recover
#print axioms CharClock.lattice
#print axioms CharClock.periodic
#print axioms CharClock.table
#print axioms CharClock.productTable
#print axioms CharClock.multiplicative
#print axioms CharClock.primitive
#print axioms CharClock.odd
#print axioms CharClock.block
#print axioms CharClock.trim
#print axioms CharClock.cost
#print axioms CharClock.realSquare
#print axioms CharClock.paired
