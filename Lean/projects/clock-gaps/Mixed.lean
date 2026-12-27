import Mathlib
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Mixed
set_option maxHeartbeats 1200000

abbrev AF := ArithmeticFunction ℤ
def first (A B : AF) : AF := A + B - A * B * (zeta : AF)
def second (A B : AF) : AF := (μ - A) * (μ - B) * (zeta : AF)

theorem identityV (A B : AF) : first A B + second A B = μ := by
  unfold first second
  linear_combination (μ - A - B) * moebius_mul_coe_zeta

theorem point (A B : AF) (n : ℕ) : first A B n + second A B n = μ n := by
  exact congrArg (fun f : AF => f n) (identityV A B)

theorem forcedDiag (a b : ℤ) (h : |a+b| ≤ 1) : a*b ≤ 0 := by
  obtain ⟨x,y⟩ := abs_le.mp h
  by_cases ha : a ≤ 0
  · by_cases hb : 0 ≤ b
    · exact mul_nonpos_of_nonpos_of_nonneg ha hb
    · rw [show a = 0 by omega, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)

theorem diagV (A B : AF) (n : ℕ) : first A B n * second A B n ≤ 0 := by
  apply forcedDiag
  rw [point]
  exact abs_moebius_le_one

abbrev Pair := ℕ × ℕ
def corr (s : Finset Pair) (w : ℕ → ℤ) := ∑ p ∈ s, w p.1 * w p.2
def mix (s : Finset Pair) (a b : ℕ → ℤ) :=
  ∑ p ∈ s, (a p.1 * b p.2 + b p.1 * a p.2)

theorem affine (s : Finset Pair) (A B : AF) :
    mix s (first A B) (second A B) =
      mix s (first A B) μ - 2 * corr s (first A B) := by
  rw [mix,mix,corr,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← point A B p.1,← point A B p.2]
  ring

theorem total (s : Finset Pair) (A B : AF) :
    corr s μ = corr s (first A B) + corr s (second A B) +
      mix s (first A B) (second A B) := by
  simp only [corr,mix,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← point A B p.1,← point A B p.2]
  ring
#print axioms identityV
#print axioms diagV
#print axioms affine
#print axioms total

theorem offZero (s : Finset Pair) (A B : AF)
    (h : ∀ p ∈ s, μ p.1 = 0 ∨ μ p.2 = 0) :
    mix s (first A B) (second A B) = -(corr s (first A B) + corr s (second A B)) := by
  have z : corr s μ = 0 := by
    apply sum_eq_zero
    intro p hp
    rcases h p hp with u|u <;> simp [u]
  linarith [total s A B]

theorem sameMixed (s : Finset Pair) (a w : ℕ → ℤ) :
    mix s a (fun i => w i - a i) + mix s a (fun i => -w i - a i) =
    -4 * corr s a := by
  rw [mix,mix,corr,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  ring

theorem doubleCorr (s : Finset Pair) (w : ℕ → ℤ) :
    corr s w + corr s (fun i => -w i) = 2 * corr s w := by
  simp [corr,two_mul]
#print axioms offZero
#print axioms sameMixed

def entry (n i j : ℕ) : ℤ := if i*j ∣ n then μ i * μ j else 0
def cut (U n : ℕ) : ℤ := -(∑ i ∈ Icc 1 U, ∑ j ∈ Icc 1 U, entry n i j)

theorem oddCut {U n : ℕ} (hu : 1 ≤ U) (hn : Squarefree n) :
    ∃ z : ℤ, cut U n = -1 - 2*z := by
  let s := Icc 1 U
  let f := fun i j => if i < j then entry n i j else 0
  have sy (i j : ℕ) : entry n i j = entry n j i := by
    simp only [entry, mul_comm i j, mul_comm (μ i)]
  have diag (i : ℕ) : entry n i i = if i = 1 then 1 else 0 := by
    by_cases h : i = 1
    · subst i; simp [entry]
    have no : ¬ i*i ∣ n := fun d => h (Nat.isUnit_iff.mp (hn i d))
    simp [entry,h,no]
  have each (i j : ℕ) : entry n i j =
      (if i = j then (if i = 1 then 1 else 0) else 0) + f i j + f j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,h.ne,not_lt.mpr h.le]
    · subst j; simp [f,diag]
    · simp [f,h,h.ne',not_lt.mpr h.le,sy i j]
  refine ⟨∑ i ∈ s, ∑ j ∈ s, f i j,?_⟩
  have d : (∑ i ∈ s, ∑ j ∈ s, if i = j then (if i = 1 then (1:ℤ) else 0) else 0) = 1 := by
    have one : 1 ∈ s := mem_Icc.mpr ⟨le_rfl,hu⟩
    simp [one]
  change -(∑ i ∈ s, ∑ j ∈ s, entry n i j) = _
  simp_rw [each,sum_add_distrib]
  rw [d,show (∑ i ∈ s, ∑ j ∈ s, f j i) = ∑ i ∈ s, ∑ j ∈ s, f i j from sum_comm]
  ring

def cross (a b x y : ℤ) := a*(y-b) + (x-a)*b

theorem direction (a b x y : ℤ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    a*b*cross a b x y ≤ 0 := by
  have l := forcedDiag a (x-a) (by simpa)
  have r := forcedDiag b (y-b) (by simpa)
  unfold cross
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) r,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) l]

theorem equalCutDirection {U n m : ℕ} (hu : 1 ≤ U) (hn : Squarefree n) (hm : Squarefree m)
    (x y : ℤ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    let a := cut U n
    let b := cut U m
    (0 < a*b ∧ cross a b x y ≤ 0) ∨ (a*b < 0 ∧ 0 ≤ cross a b x y) := by
  obtain ⟨i,hi⟩ := oddCut hu hn
  obtain ⟨j,hj⟩ := oddCut hu hm
  have h := direction (cut U n) (cut U m) x y hx hy
  have ne : cut U n * cut U m ≠ 0 := mul_ne_zero (by omega) (by omega)
  rcases lt_or_gt_of_ne ne with l|l
  · exact Or.inr ⟨l,le_of_not_gt fun p => (not_lt_of_ge h) (mul_pos_of_neg_of_neg l p)⟩
  · exact Or.inl ⟨l,le_of_not_gt fun p => (not_lt_of_ge h) (mul_pos l p)⟩

#print axioms equalCutDirection

def low (U : ℕ) : AF := ⟨fun n => if n ≤ U then μ n else 0, by simp⟩

theorem truncSum (U n : ℕ) (hn : n ≠ 0) (f : ℕ → ℤ) :
    (∑ d ∈ n.divisors, low U d * f d) =
    ∑ d ∈ Icc 1 U, if d ∣ n then μ d * f d else 0 := by
  have eq : (n.divisors.filter fun d => d ≤ U) =
      ((Icc 1 U).filter fun d => d ∣ n) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    exact ⟨fun ⟨⟨dv,_⟩,h⟩ => ⟨⟨Nat.pos_of_dvd_of_pos dv (Nat.pos_of_ne_zero hn),h⟩,dv⟩,
      fun ⟨⟨_,h⟩,dv⟩ => ⟨⟨dv,hn⟩,h⟩⟩
  rw [← sum_filter, ← eq,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  change (if i ≤ U then μ i else 0) * f i = _
  split <;> simp

theorem cut_is_first {U n : ℕ} (h : U < n) :
    first (low U) (low U) n = cut U n := by
  have z : low U n = 0 := by
    change (if n ≤ U then μ n else 0) = 0
    simp [not_le.mpr h]
  have hn := Nat.ne_of_gt (Nat.zero_lt_of_lt h)
  change low U n + low U n - (low U * low U * (zeta : AF)) n = _
  rw [z,zero_add,zero_sub,
    mul_assoc,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => low U i * (low U * (zeta : AF)) j),
    truncSum U n hn (fun i => (low U * (zeta : AF)) (n/i)),cut]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  by_cases dv : i ∣ n
  · have nz := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dv) (mem_Icc.mp hi).1).ne'
    have e := truncSum U (n/i) nz (fun _ => 1)
    simp only [mul_one] at e
    simp only [dv, ↓reduceIte]
    rw [coe_mul_zeta_apply,e,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have iff : j ∣ n/i ↔ i*j ∣ n := by
      rw [Nat.dvd_div_iff_mul_dvd dv]
    simp [entry,iff]
  · simp only [dv, ↓reduceIte]
    symm
    apply sum_eq_zero
    intro j _
    have no : ¬ i*j ∣ n := fun u => dv (dvd_trans (dvd_mul_right _ _) u)
    simp [entry,no]

#print axioms cut_is_first

theorem shape {U n m : ℕ} (hu : 1 ≤ U) (un : U < n) (um : U < m)
    (hn : Squarefree n) (hm : Squarefree m) :
    let a := first (low U) (low U)
    let b := second (low U) (low U)
    let M := a n * b m + b n * a m
    (0 < a n * a m ∧ M ≤ 0) ∨ (a n * a m < 0 ∧ 0 ≤ M) := by
  have v := equalCutDirection hu hn hm (μ n) (μ m) abs_moebius_le_one abs_moebius_le_one
  rw [← cut_is_first un,← cut_is_first um,← point (low U) (low U) n,
    ← point (low U) (low U) m] at v
  simpa only [cross,add_sub_cancel_left] using v

theorem indistinguishable (a b : ℤ) :
    cross a b 1 1 + cross a b (-1) (-1) =
    cross a b 1 (-1) + cross a b (-1) 1 ∧
    (1:ℤ)*1+(-1)*(-1) ≠ 1*(-1)+(-1)*1 := by
  constructor
  · unfold cross; ring
  · decide
#print axioms shape
#print axioms indistinguishable
end Mixed
