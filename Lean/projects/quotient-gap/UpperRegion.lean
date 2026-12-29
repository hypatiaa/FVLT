import Mathlib
namespace VernierFlat
open Finset

def cop6 (t : ℕ) := (t+5)/6 + (t+1)/6
def band (t : ℕ) : ℤ := (cop6 t : ℤ) - cop6 (t/2)
def kernel (q : ℕ) : ℤ :=
  band (q%72/3) + band (q%72/2) - 5*band (q%72/6)

theorem flat {n d e : ℕ} (hn : 0 < n) (hd : 7*n < d) (he : d < e)
    (hu : e ≤ 8*n) :
    12*n < d*e ∧ e ≤ 12*n ∧ kernel (6*(48*n^2)/(d*e)) = 1 := by
  have ll := Nat.mul_le_mul hd.le (hd.le.trans he.le)
  have uu := Nat.mul_le_mul (he.le.trans hu) hu
  have hp : 0 < d*e := by nlinarith
  have a : 4 ≤ 6*(48*n^2)/(d*e) := (Nat.le_div_iff_mul_le hp).mpr (by nlinarith)
  have b : 6*(48*n^2)/(d*e) < 6 := (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith)
  refine ⟨by nlinarith [Nat.mul_le_mul_left n hn], by omega, ?_⟩
  generalize 6*(48*n^2)/(d*e) = q at *
  interval_cases q <;> decide

def tri (a : ℕ → ℝ) (s : Finset ℕ) :=
  ∑ d ∈ s, ∑ e ∈ s, if d < e then a d*a e else 0

theorem triangle (a : ℕ → ℝ) (s : Finset ℕ) :
    2*tri a s + ∑ d ∈ s, (a d)^2 = (∑ d ∈ s, a d)^2 := by
  have h : tri a s = ∑ d ∈ s, ∑ e ∈ s, if e < d then a e*a d else 0 :=
    sum_comm
  rw [two_mul, h]
  conv_lhs => lhs; lhs; rw [← h]
  unfold tri
  rw [← sum_add_distrib, ← sum_add_distrib, sq, sum_mul]
  refine sum_congr rfl fun d hd => ?_
  have diag : (a d)^2 = ∑ e ∈ s, if d = e then a d*a e else 0 := by
    simp [hd, sq]
  rw [diag, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rcases lt_trichotomy d e with h1|h1|h1
  · simp [h1, h1.ne, not_lt.mpr h1.le]
  · subst e; simp
  · simp [h1, h1.ne', not_lt.mpr h1.le, mul_comm]

theorem budget (S P N n C : ℝ) (h : 2*P + N = S^2)
    (hc : P ≤ C*n) (hn : N ≤ n) :
    S^2 ≤ (2*C+1)*n := by linarith

-- A bound for this one family already controls every partialSum.
theorem propagate (F : ℕ → ℝ) (A : ℝ) (ha : 0 ≤ A) (zero : F 0 = 0)
    (slow : ∀ m : ℕ, |F m - F (8*(m/8))| ≤ 7)
    (localB : ∀ n : ℕ, |F (8*n) - F (7*n)| ≤ A * Real.sqrt n)
    (m : ℕ) : |F m| ≤ (16*(A+7))*Real.sqrt m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · simp [hm, zero]
    let n := m / 8
    have hmn : 8*n ≤ m := Nat.mul_div_le m 8
    have hs : 7*n < m := by omega
    have r : (8:ℝ)*n ≤ m := by exact_mod_cast hmn
    have lt : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have s : Real.sqrt (↑(7*n) : ℝ) ≤ 15/16 * Real.sqrt m := by
      push_cast
      rw [← Real.sq_sqrt (show 0 ≤ (m : ℝ) by positivity)] at r
      have a := Real.sq_sqrt (show 0 ≤ 7*(n:ℝ) by positivity)
      nlinarith [Real.sqrt_nonneg (m:ℝ), Real.sqrt_nonneg (7*(n:ℝ))]
    have s' : Real.sqrt (n:ℝ) ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
    have one : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr lt
    have e : F m = F m - F (8*n) + (F (8*n) - F (7*n)) + F (7*n) := by ring
    calc
      _ = |F m - F (8*n) + (F (8*n) - F (7*n)) + F (7*n)| := congrArg abs e
      _ ≤ |F m - F (8*n)| + |F (8*n) - F (7*n)| + |F (7*n)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 7 + A * Real.sqrt n + (16*(A+7))*Real.sqrt (↑(7*n) : ℝ) :=
        add_le_add (add_le_add (slow m) (localB n)) (ih _ hs)
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_left s' ha,
          mul_le_mul_of_nonneg_left s (show 0 ≤ 16*(A+7) by positivity)]
def partialSum (a : ℕ → ℝ) (m : ℕ) := ∑ i ∈ Ioc 0 m, a i
def block (a : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ Ioc (7*n) (8*n), ∑ e ∈ Ioc (7*n) (8*n),
    if d < e then a d * a e * (kernel (6*(48*n^2)/(d*e)) : ℝ) else 0

theorem diff (a : ℕ → ℝ) {n m : ℕ} (h : n ≤ m) :
    partialSum a m - partialSum a n = ∑ i ∈ Ioc n m, a i := by
  have un : Ioc 0 m = Ioc 0 n ∪ Ioc n m := by
    ext; simp only [mem_union,mem_Ioc]; omega
  have di : Disjoint (Ioc 0 n) (Ioc n m) := by
    rw [disjoint_left]; simp only [mem_Ioc]; omega
  unfold partialSum
  rw [un, sum_union di]; ring

theorem collapse (a : ℕ → ℝ) (n : ℕ) :
    2 * block a n + ∑ i ∈ Ioc (7*n) (8*n), (a i)^2 =
      (partialSum a (8*n) - partialSum a (7*n))^2 := by
  have eq : block a n = tri a (Ioc (7*n) (8*n)) := by
    unfold block tri
    refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
    obtain ⟨l,_⟩ := mem_Ioc.mp hd
    obtain ⟨_,u⟩ := mem_Ioc.mp he
    split_ifs with hi
    · rw [(flat (by omega) l hi u).2.2]; simp
    · rfl
  rw [eq, diff a (by omega : 7*n ≤ 8*n)]
  exact triangle _ _

theorem barrier (a : ℕ → ℝ) (hb : ∀ i, |a i| ≤ 1) (C : ℝ) (hc : 0 ≤ C)
    (cap : ∀ n : ℕ, block a n ≤ C*n) (m : ℕ) :
    |partialSum a m| ≤ 16*(Real.sqrt (2*C+1)+7)*Real.sqrt m := by
  apply propagate (partialSum a) _ (by positivity) (by simp [partialSum]) _ _ m
  · intro k
    rw [diff a (Nat.mul_div_le k 8)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hb i)).trans ?_)
    simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
    exact_mod_cast (show k - 8*(k/8) ≤ 7 by omega)
  · intro n
    have hn : ∑ i ∈ Ioc (7*n) (8*n), (a i)^2 ≤ (n:ℝ) := by
      refine (sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => ?_)).trans ?_
      · nlinarith [sq_abs (a i),hb i,abs_nonneg (a i)]
      · simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
        exact_mod_cast (show 8*n - 7*n ≤ n by omega)
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact budget _ _ _ _ _ (collapse a n) (cap n) hn)
theorem converse (a : ℕ → ℝ) (A : ℝ)
    (h : ∀ m : ℕ, |partialSum a m| ≤ A * Real.sqrt m) (n : ℕ) :
    block a n ≤ (15*A^2)*n := by
  have aux (m : ℕ) : (partialSum a m)^2 ≤ A^2*m := by
    have e := pow_le_pow_left₀ (abs_nonneg _) (h m) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ m)] at e
  have x := aux (8*n)
  have y := aux (7*n)
  push_cast at x y
  have z : 0 ≤ ∑ i ∈ Ioc (7*n) (8*n), (a i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith [collapse a n, sq_nonneg (partialSum a (8*n) + partialSum a (7*n))]

theorem tailCell {n d e : ℕ} (hn : 0 < n)
    (hd : d ∈ Ioc (7*n) (12*n)) (he : e ∈ Ioc (7*n) (12*n)) :
    kernel (6*(48*n^2)/(d*e)) =
      1 + (if d*e ≤ 96*n^2 then 1 else 0) - (if d*e ≤ 72*n^2 then 1 else 0) := by
  obtain ⟨dl,du⟩ := mem_Ioc.mp hd
  obtain ⟨el,eu⟩ := mem_Ioc.mp he
  have ll := Nat.mul_le_mul dl.le el.le
  have uu := Nat.mul_le_mul du eu
  have hp : 0 < d*e := by nlinarith
  have a : 2 ≤ 6*(48*n^2)/(d*e) := (Nat.le_div_iff_mul_le hp).mpr (by nlinarith)
  have b : 6*(48*n^2)/(d*e) < 6 := (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith)
  have a3 : d*e ≤ 96*n^2 ↔ 3 ≤ 6*(48*n^2)/(d*e) := by
    rw [Nat.le_div_iff_mul_le hp]; constructor <;> intro <;> nlinarith
  have a4 : d*e ≤ 72*n^2 ↔ 4 ≤ 6*(48*n^2)/(d*e) := by
    rw [Nat.le_div_iff_mul_le hp]; constructor <;> intro <;> nlinarith
  simp only [a3,a4]
  generalize 6*(48*n^2)/(d*e) = q at *
  interval_cases q <;> decide

def squareMass (s : Finset ℕ) (a : ℕ → ℝ) (T : ℕ) :=
  ∑ d ∈ s, ∑ e ∈ s, if d*e ≤ T then a d*a e else 0

theorem massChange (s : Finset ℕ) (a b : ℕ → ℝ) (T : ℕ) :
    squareMass s a T - squareMass s b T =
    ∑ d ∈ s, (a d+b d) * ∑ e ∈ s, if d*e ≤ T then a e-b e else 0 := by
  have symm : (∑ d ∈ s, ∑ e ∈ s, if d*e ≤ T then a d*b e else (0:ℝ)) =
      ∑ d ∈ s, ∑ e ∈ s, if d*e ≤ T then b d*a e else (0:ℝ) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Nat.mul_comm j i, mul_comm (a j)]
  unfold squareMass
  conv_lhs => rw [← sub_zero (_ - _), ← sub_self (∑ d ∈ s, ∑ e ∈ s, if d*e ≤ T then a d*b e else (0:ℝ))]
  conv_lhs => rhs; rhs; rw [symm]
  simp only [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> ring

theorem changeBound (l h T : ℕ) (a b : ℕ → ℝ) (B : ℝ)
    (discrep : ∀ k : ℕ, |∑ e ∈ Ioc l (min h k), (a e-b e)| ≤ B) :
    |squareMass (Ioc l h) a T - squareMass (Ioc l h) b T| ≤
    (∑ d ∈ Ioc l h, |a d+b d|)*B := by
  rw [massChange, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have pos : 0 < d := (Nat.zero_le l).trans_lt (mem_Ioc.mp hd).1
  have rows : (Ioc l h).filter (fun e => d*e ≤ T) = Ioc l (min h (T/d)) := by
    ext e; simp only [mem_filter, mem_Ioc, le_min_iff, Nat.le_div_iff_mul_le pos, Nat.mul_comm e d]
    tauto
  rw [abs_mul, ← sum_filter, rows]
  exact mul_le_mul_of_nonneg_left (discrep _) (abs_nonneg _)
def val (n d e : ℕ) : ℝ := kernel (6*(48*n^2)/(d*e))
def region (n : ℕ) := Ioc (7*n) (12*n)
def upper (n : ℕ) (a : ℕ → ℝ) :=
  ∑ d ∈ region n, ∑ e ∈ region n, if d < e then a d*a e*val n d e else 0
def diagMass (n : ℕ) (a : ℕ → ℝ) := ∑ d ∈ region n, a d*a d*val n d d
def packed (n : ℕ) (a : ℕ → ℝ) :=
  squareMass (region n) a (144*n^2) + squareMass (region n) a (96*n^2)
    - squareMass (region n) a (72*n^2)

theorem assemble (n : ℕ) (hn : 0 < n) (a : ℕ → ℝ) :
    2*upper n a + diagMass n a = packed n a := by
  have sw : upper n a = ∑ d ∈ region n, ∑ e ∈ region n, if e < d then a e*a d*val n e d else 0 := sum_comm
  rw [two_mul, sw]
  conv_lhs => lhs; lhs; rw [← sw]
  unfold upper diagMass packed squareMass
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have diag : a d*a d*val n d d =
      ∑ e ∈ region n, if d = e then a d*a e*val n d e else 0 := by simp [hd]
  rw [diag, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have bound : d*e ≤ 144*n^2 := by
    have h := Nat.mul_le_mul (mem_Ioc.mp hd).2 (mem_Ioc.mp he).2
    nlinarith
  have sym : val n e d = val n d e := by unfold val; rw [Nat.mul_comm e d]
  rw [sym, mul_comm (a e) (a d), ite_eq_left bound]
  have combine : (if d < e then a d*a e*val n d e else 0) +
      (if e < d then a d*a e*val n d e else 0) +
      (if d = e then a d*a e*val n d e else 0) = a d*a e*val n d e := by
    split_ifs <;> first | ring1 | omega
  rw [combine]
  unfold val
  rw [tailCell hn hd he]
  split_ifs <;> push_cast <;> ring

theorem coarsen (n : ℕ) (hn : 0 < n) (a b : ℕ → ℝ) (B : ℝ)
    (discrep : ∀ k : ℕ, |∑ e ∈ Ioc (7*n) (min (12*n) k), (a e-b e)| ≤ B) :
    |2*upper n a + diagMass n a - packed n b| ≤
      3 * (∑ d ∈ region n, |a d+b d|)*B := by
  rw [assemble n hn]
  have h (t : ℕ) := abs_le.mp (changeBound _ _ t a b B discrep)
  unfold packed region
  rw [abs_le]; constructor <;> linarith [h (144*n^2), h (96*n^2), h (72*n^2)]
-- At a cut, g is the net signed weight of opened but unfinished pairs.
theorem eraseCost (n : ℕ) (hn : 0 < n) (a b g : ℕ → ℝ)
    (start : g (7*n) = 0) (cut : ∀ i ∈ region n, |g i| ≤ 1)
    (step : ∀ i ∈ region n, a i - b i = g i - g (i-1))
    (unit : ∀ i ∈ region n, |a i| ≤ 1)
    (sub : ∀ i ∈ region n, b i = a i ∨ b i = 0) :
    |upper n a - upper n b| ≤ 4 * ∑ i ∈ region n, |a i| := by
  have tel (k : ℕ) (h : 7*n ≤ k) (u : k ≤ 12*n) :
      ∑ e ∈ Ioc (7*n) k, (a e - b e) = g k := by
    induction k, h using Nat.le_induction with
    | base => simp [start]
    | succ k h ih =>
      have e : Ioc (7*n) (k+1) = insert (k+1) (Ioc (7*n) k) := by
        ext; simp only [mem_insert, mem_Ioc]; omega
      rw [e, sum_insert (by simp), ih (by omega), step _ (mem_Ioc.mpr ⟨by omega,u⟩)]
      simp
  have disc (k : ℕ) : |∑ e ∈ Ioc (7*n) (min (12*n) k), (a e - b e)| ≤ 1 := by
    by_cases h : 7*n < min (12*n) k
    · rw [tel _ h.le (min_le_left _ _)]
      exact cut _ (mem_Ioc.mpr ⟨h,min_le_left _ _⟩)
    · simp [Ioc_eq_empty_of_le (le_of_not_gt h)]
  have total : (∑ d ∈ region n, |a d+b d|) ≤ 2 * ∑ d ∈ region n, |a d| := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => (abs_add_le _ _).trans ?_
    rcases sub i hi with h|h <;> rw [h] <;> linarith [abs_nonneg (a i), abs_zero (α := ℝ)]
  have diag : |diagMass n a - diagMass n b| ≤ 2 * ∑ d ∈ region n, |a d| := by
    unfold diagMass
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rcases sub i hi with h|h
    · simp [h]
    · rw [h, zero_mul, zero_mul, sub_zero, abs_mul, abs_mul]
      have v : |val n i i| ≤ 2 := by
        unfold val; rw [tailCell hn hi hi]; split_ifs <;> norm_num
      have w := mul_le_mul (mul_le_mul_of_nonneg_left (unit i hi) (abs_nonneg (a i))) v
        (abs_nonneg _) (by positivity)
      linarith
  have est := coarsen n hn a b 1 disc
  rw [← assemble n hn b] at est
  rw [abs_le] at diag est ⊢
  constructor <;> linarith
theorem erase (n : ℕ) (hn : 0 < n) (a b g : ℕ → ℝ)
    (start : g (7*n) = 0) (cut : ∀ i ∈ region n, |g i| ≤ 1)
    (step : ∀ i ∈ region n, a i - b i = g i - g (i-1))
    (unit : ∀ i ∈ region n, |a i| ≤ 1)
    (sub : ∀ i ∈ region n, b i = a i ∨ b i = 0) :
    |upper n a - upper n b| ≤ 20*n := by
  have mass : ∑ i ∈ region n, |a i| ≤ 5*(n:ℝ) := by
    refine (sum_le_sum unit).trans ?_
    simp only [sum_const, nsmul_eq_mul, region, Nat.card_Ioc]
    rw [show 12*n-7*n = 5*n by omega]; push_cast; linarith
  linarith [eraseCost n hn a b g start cut step unit sub]

-- If the volume of remaining endpoint incidences drops by at least half,
-- the total cost of all passes is bounded by eight times initial mass.
theorem passes (U M : ℕ → ℝ) (step : ∀ i, |U i - U (i+1)| ≤ 4*M i)
    (thin : ∀ i, 2*M (i+1) ≤ M i) (t : ℕ) :
    |U 0 - U t| ≤ 8*(M 0 - M t) := by
  induction t with
  | zero => simp
  | succ i ih =>
    have tri := abs_sub_le (U 0) (U i) (U (i+1))
    linarith [step i, thin i]
end VernierFlat

#print axioms VernierFlat.flat
#print axioms VernierFlat.triangle
#print axioms VernierFlat.budget
#print axioms VernierFlat.propagate
#print axioms VernierFlat.diff
#print axioms VernierFlat.collapse
#print axioms VernierFlat.barrier
#print axioms VernierFlat.converse
#print axioms VernierFlat.tailCell
#print axioms VernierFlat.massChange
#print axioms VernierFlat.changeBound
#print axioms VernierFlat.assemble
#print axioms VernierFlat.coarsen
#print axioms VernierFlat.eraseCost
#print axioms VernierFlat.erase
#print axioms VernierFlat.passes
