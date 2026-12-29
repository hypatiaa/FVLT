import UpperRegion
namespace VernierFlat
open Finset

def zone (x : ℕ) := Ioc (Nat.sqrt x) (Nat.sqrt (3*x))
def cell (x d e : ℕ) : ℝ := kernel (6*x/(d*e))
def cut (T d e : ℕ) : ℝ := if d*e ≤ T then 1 else 0

theorem top (x d e : ℕ) (hx : 3 ≤ x) (hd : d ∈ zone x) (he : e ∈ zone x) :
    Nat.sqrt (3*x) < d*e ∧ cell x d e =
    1 + cut (2*x) d e - cut (3*x/2) d e := by
  obtain ⟨dl,du⟩ := mem_Ioc.mp hd
  obtain ⟨el,eu⟩ := mem_Ioc.mp he
  have lo : x < d*e := (Nat.lt_succ_sqrt x).trans_le (Nat.mul_le_mul dl el)
  have hi : d*e ≤ 3*x := (Nat.mul_le_mul du eu).trans (Nat.sqrt_le _)
  have hp : 0 < d*e := by omega
  have a : 2 ≤ 6*x/(d*e) := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have b : 6*x/(d*e) < 6 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have a3 : d*e ≤ 2*x ↔ 3 ≤ 6*x/(d*e) := by rw [Nat.le_div_iff_mul_le hp]; omega
  have a4 : d*e ≤ 3*x/2 ↔ 4 ≤ 6*x/(d*e) := by rw [Nat.le_div_iff_mul_le hp]; omega
  constructor
  · have : Nat.sqrt (3*x) ≤ x := by nlinarith [Nat.sqrt_le (3*x)]
    omega
  unfold cell cut
  simp only [a3,a4]
  generalize 6*x/(d*e) = q at *
  interval_cases q <;> norm_num [kernel,band,cop6]

def response (x : ℕ) (r : ℕ → ℝ) (d T : ℕ) :=
  ∑ e ∈ zone x, r e * cut T d e

theorem cut_bound {x : ℕ} {r : ℕ → ℝ} {B : ℝ}
    (disc : ∀ k, |∑ e ∈ Ioc (Nat.sqrt x) (min (Nat.sqrt (3*x)) k), r e| ≤ B)
    {d : ℕ} (hd : d ∈ zone x) (T : ℕ) :
    |response x r d T| ≤ B := by
  have pos : 0 < d := (Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1
  have rows : (zone x).filter (fun e => d*e ≤ T) =
      Ioc (Nat.sqrt x) (min (Nat.sqrt (3*x)) (T/d)) := by
    ext e; simp only [zone, mem_filter, mem_Ioc, le_min_iff, Nat.le_div_iff_mul_le pos, Nat.mul_comm e d]
    tauto
  unfold response cut
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, rows]
  exact disc _

def upperX (x : ℕ) (a : ℕ → ℝ) :=
  ∑ d ∈ zone x, ∑ e ∈ zone x, if d < e then a d*a e*cell x d e else 0
def mix (x : ℕ) (b r : ℕ → ℝ) :=
  ∑ d ∈ zone x, b d * ∑ e ∈ zone x, r e*cell x d e

theorem splitX (x : ℕ) (b r : ℕ → ℝ) (sep : ∀ i ∈ zone x, b i*r i = 0) :
    upperX x (b+r) = upperX x b + upperX x r + mix x b r := by
  let F (d e : ℕ) := if e < d then b d*r e*cell x d e else 0
  have h : mix x b r = (∑ d ∈ zone x, ∑ e ∈ zone x, if d < e then b d*r e*cell x d e else 0) +
      ∑ d ∈ zone x, ∑ e ∈ zone x, F e d := by
    have sw : (∑ d ∈ zone x, ∑ e ∈ zone x, F e d) = ∑ d ∈ zone x, ∑ e ∈ zone x, F d e := sum_comm
    rw [sw]
    unfold mix F
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
    rcases lt_trichotomy d e with a|a|a
    · simp [a,not_lt.mpr a.le,mul_assoc]
    · subst e; simp [← mul_assoc,sep d hd]
    · simp [a,not_lt.mpr a.le,mul_assoc]
  rw [h]
  unfold upperX F
  simp only [Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
  have t : cell x e d = cell x d e := by unfold cell; rw [Nat.mul_comm e d]
  rw [t]; split <;> ring

theorem mixedBound {x : ℕ} (hx : 3 ≤ x) (b r : ℕ → ℝ) (B : ℝ)
    (bal : ∑ e ∈ zone x, r e = 0)
    (disc : ∀ k, |∑ e ∈ Ioc (Nat.sqrt x) (min (Nat.sqrt (3*x)) k), r e| ≤ B) :
    |mix x b r| ≤ (∑ d ∈ zone x, |b d|)*(2*B) := by
  unfold mix
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have eq : (∑ e ∈ zone x, r e*cell x d e) = 0 + response x r d (2*x) - response x r d (3*x/2) := by
    rw [← bal]
    unfold response
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun e he => by rw [(top x d e hx hd he).2]; ring
  rw [eq,zero_add,abs_le]
  constructor <;> linarith [abs_le.mp (cut_bound disc hd (2*x)),abs_le.mp (cut_bound disc hd (3*x/2))]
theorem selfMix (x : ℕ) (a : ℕ → ℝ) :
    mix x a a = 2 * upperX x a + ∑ d ∈ zone x, a d*a d*cell x d d := by
  have sw : upperX x a = ∑ d ∈ zone x, ∑ e ∈ zone x,
      if e < d then a e*a d*cell x e d else 0 := sum_comm
  rw [two_mul, sw]
  conv_rhs => lhs; lhs; rw [← sw]
  unfold upperX mix
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have diag : a d*a d*cell x d d =
      ∑ e ∈ zone x, if d = e then a d*a e*cell x d e else 0 := by simp [hd]
  rw [diag, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have sym : cell x e d = cell x d e := by unfold cell; rw [Nat.mul_comm e d]
  rw [sym, mul_comm (a e) (a d), ← mul_assoc]
  split_ifs <;> first | ring1 | omega

theorem internalBound {x : ℕ} (hx : 3 ≤ x) (r : ℕ → ℝ)
    (unit : ∀ d ∈ zone x, |r d| ≤ 1) (bal : ∑ e ∈ zone x, r e = 0)
    (disc : ∀ k, |∑ e ∈ Ioc (Nat.sqrt x) (min (Nat.sqrt (3*x)) k), r e| ≤ 1) :
    |upperX x r| ≤ 2 * ∑ d ∈ zone x, |r d| := by
  have diag : |∑ d ∈ zone x, r d*r d*cell x d d| ≤ 2 * ∑ d ∈ zone x, |r d| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_mul]
    have v : |cell x i i| ≤ 2 := by
      rw [(top x i i hx hi hi).2]; unfold cut; split_ifs <;> norm_num
    have w := mul_le_mul (mul_le_mul_of_nonneg_left (unit i hi) (abs_nonneg (r i))) v
        (abs_nonneg _) (by positivity)
    linarith
  have h := mixedBound hx r r 1 bal disc
  rw [selfMix,abs_le] at h
  rw [abs_le] at diag ⊢
  constructor <;> linarith

-- Each endpoint has one nonzero layer at most. The total internal cost is
-- independent of the number of layers.
theorem totalInternal {x : ℕ} (hx : 3 ≤ x) (t : Finset ℕ) (r : ℕ → ℕ → ℝ)
    (unit : ∀ i ∈ t, ∀ d ∈ zone x, |r i d| ≤ 1)
    (unique : ∀ d ∈ zone x, ∀ i ∈ t, ∀ j ∈ t, r i d ≠ 0 → r j d ≠ 0 → i=j)
    (bal : ∀ i ∈ t, ∑ e ∈ zone x, r i e = 0)
    (disc : ∀ i ∈ t, ∀ k, |∑ e ∈ Ioc (Nat.sqrt x) (min (Nat.sqrt (3*x)) k), r i e| ≤ 1) :
    ∑ i ∈ t, |upperX x (r i)| ≤ 2 * ((zone x).card : ℝ) := by
  refine (sum_le_sum fun i hi => internalBound hx _ (unit i hi) (bal i hi) (disc i hi)).trans ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have c : ((zone x).card : ℝ) = ∑ _d ∈ zone x, (1:ℝ) := by simp
  rw [c]
  refine sum_le_sum fun d hd => ?_
  by_cases h : ∃ i ∈ t, r i d ≠ 0
  · obtain ⟨i,hi,ne⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · exact unit i hi d hd
    · intro j hj e
      have z : r j d = 0 := by by_contra q; exact e (unique d hd j hj i hi q ne)
      simp [z]
  · push Not at h
    simp [sum_eq_zero (s:=t) (f:=fun j => |r j d|) (fun j hj => by simp [h j hj])]

theorem terminal {x : ℕ} (hx : 3 ≤ x) (a : ℕ → ℝ)
    (sign : ∀ i ∈ zone x, ∀ j ∈ zone x, 0 ≤ a i*a j) :
    tri a (zone x) ≤ upperX x a ∧ upperX x a ≤ 2*tri a (zone x) := by
  have bounds (i) (hi : i ∈ zone x) (j) (hj : j ∈ zone x) :
      1 ≤ cell x i j ∧ cell x i j ≤ 2 := by
    rw [(top x i j hx hi hj).2]; unfold cut
    split_ifs <;> norm_num; omega
  unfold upperX tri
  constructor
  · refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    split
    · exact le_mul_of_one_le_right (sign i hi j hj) (bounds i hi j hj).1
    · exact le_rfl
  · simp only [mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    split
    · rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (bounds i hi j hj).2 (sign i hi j hj)
    · simp
theorem telescope {x : ℕ} (hx : 3 ≤ x) (t : ℕ) (a r : ℕ → ℕ → ℝ)
    (step : ∀ i < t, a i = a (i+1) + r i)
    (sep : ∀ i < t, ∀ d ∈ zone x, a (i+1) d * r i d = 0)
    (unit : ∀ i < t, ∀ d ∈ zone x, |r i d| ≤ 1)
    (unique : ∀ d ∈ zone x, ∀ i < t, ∀ j < t, r i d ≠ 0 → r j d ≠ 0 → i=j)
    (bal : ∀ i < t, ∑ e ∈ zone x, r i e = 0)
    (disc : ∀ i < t, ∀ k, |∑ e ∈ Ioc (Nat.sqrt x) (min (Nat.sqrt (3*x)) k), r i e| ≤ 1) :
    |upperX x (a 0) - (upperX x (a t) + ∑ i ∈ range t, mix x (a (i+1)) (r i))| ≤
      2 * ((zone x).card : ℝ) := by
  have eq : upperX x (a 0) - upperX x (a t) =
      ∑ i ∈ range t, (upperX x (r i) + mix x (a (i+1)) (r i)) := by
    rw [← sum_range_sub' (fun i => upperX x (a i)) t]
    refine sum_congr rfl fun i hi => ?_
    have e := splitX x (a (i+1)) (r i) (sep i (mem_range.mp hi))
    rw [step i (mem_range.mp hi)]
    linarith
  rw [sum_add_distrib] at eq
  rw [← sub_sub, eq, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact totalInternal hx (range t) r (fun i hi => unit i (mem_range.mp hi))
    (fun d hd i hi j hj => unique d hd i (mem_range.mp hi) j (mem_range.mp hj))
    (fun i hi => bal i (mem_range.mp hi)) (fun i hi => disc i (mem_range.mp hi))
def endpoint (x t : ℕ) (a r : ℕ → ℕ → ℝ) (d : ℕ) :=
  ∑ i ∈ range t, a (i+1) d * (response x (r i) d (2*x) - response x (r i) d (3*x/2))

theorem ledger {x : ℕ} (hx : 3 ≤ x) (t : ℕ) (a r : ℕ → ℕ → ℝ)
    (bal : ∀ i < t, ∑ e ∈ zone x, r i e = 0) :
    ∑ i ∈ range t, mix x (a (i+1)) (r i) =
      ∑ d ∈ zone x, endpoint x t a r d := by
  unfold endpoint mix
  rw [sum_comm]
  refine sum_congr rfl fun d hd => sum_congr rfl fun i hi => ?_
  have z := bal i (mem_range.mp hi)
  congr 1
  unfold response
  conv_rhs => rw [← zero_add (∑ e ∈ zone x, r i e * cut (2*x) d e), ← z]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun e he => by rw [(top x d e hx hd he).2]; ring

theorem residual {x : ℕ} (hx : 3 ≤ x) (t : ℕ) (a r : ℕ → ℕ → ℝ)
    (step : ∀ i < t, a i = a (i+1) + r i)
    (sep : ∀ i < t, ∀ d ∈ zone x, a (i+1) d * r i d = 0)
    (unit : ∀ i < t, ∀ d ∈ zone x, |r i d| ≤ 1)
    (unique : ∀ d ∈ zone x, ∀ i < t, ∀ j < t, r i d ≠ 0 → r j d ≠ 0 → i=j)
    (bal : ∀ i < t, ∑ e ∈ zone x, r i e = 0)
    (disc : ∀ i < t, ∀ k, |∑ e ∈ Ioc (Nat.sqrt x) (min (Nat.sqrt (3*x)) k), r i e| ≤ 1) :
    |upperX x (a 0) - (upperX x (a t) + ∑ d ∈ zone x, endpoint x t a r d)| ≤
      2 * Real.sqrt (3*(x:ℝ)) := by
  rw [← ledger hx t a r bal]
  refine (telescope hx t a r step sep unit unique bal disc).trans ?_
  unfold zone
  rw [Nat.card_Ioc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have z := Nat.sqrt_le (3*x)
  have w : (Nat.sqrt (3*x) - Nat.sqrt x)^2 ≤ 3*x := by
    nlinarith [Nat.sub_le (Nat.sqrt (3*x)) (Nat.sqrt x)]
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast w)

-- Literal signed factors on (37,65]. Cross-check against the independent sieve.
def kept : List (ℕ × ℤ) := [(41,-1),(43,-1),(47,-1),(59,-1)]
def gone : List (ℕ × ℤ) := [(53,-1),(55,1),(61,-1),(65,1)]
def products (u v : List (ℕ × ℤ)) (k : ℕ → ℤ) : ℤ :=
  (u.map fun i => (v.map fun j => i.2 * j.2 * k (8640 / (i.1*j.1))).sum).sum
def within (u : List (ℕ × ℤ)) (k : ℕ → ℤ) : ℤ :=
  (u.map fun i => (u.map fun j => if i.1 < j.1 then i.2 * j.2 * k (8640 / (i.1*j.1)) else 0).sum).sum
theorem reinforcement :
    within kept (fun _ => 1) = 6 ∧ within kept kernel = 9 ∧
    products kept gone kernel = 1 ∧ within gone kernel = -2 ∧
    within (kept ++ gone) kernel = 8 := by decide +kernel
end VernierFlat

#print axioms VernierFlat.top
#print axioms VernierFlat.cut_bound
#print axioms VernierFlat.splitX
#print axioms VernierFlat.mixedBound
#print axioms VernierFlat.selfMix
#print axioms VernierFlat.internalBound
#print axioms VernierFlat.totalInternal
#print axioms VernierFlat.terminal
#print axioms VernierFlat.telescope
#print axioms VernierFlat.ledger
#print axioms VernierFlat.residual
#print axioms VernierFlat.reinforcement
