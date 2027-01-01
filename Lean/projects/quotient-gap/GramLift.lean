import GramReturn
import Mathlib.Analysis.PSeries
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace GramLift
noncomputable section

def f (m : ℕ) : ℝ := if m.Coprime 6 then (moebius m : ℝ) else 0
def F (m : ℕ) : ℝ := ∑ j ∈ Ioc 0 m, f j
def top (n : ℕ) := Nat.sqrt (3*n^2)
def band (n a : ℕ) := Ioc (n/a) (top n/a)
def strip (n a b j i : ℕ) : Prop := 3*n^2 < 2*(i*a)*(j*b) ∧ 2*(i*a)*(j*b) ≤ 4*n^2
instance (n a b j i : ℕ) : Decidable (strip n a b j i) := by unfold strip; infer_instance

def row (n a b j : ℕ) : ℝ := ∑ i ∈ band n a, (f i + if strip n a b j i then f i else 0)
def H (n a b : ℕ) : ℝ := ∑ j ∈ band n b, f j * row n a b j
def sites (n : ℕ) := (Ioc 0 (top n)).filter (fun a => a.Coprime 6)
def T (n : ℕ) : ℝ := ∑ a ∈ sites n, ∑ b ∈ sites n, (H n a b)^2

theorem band_spec {n a i : ℕ} (ha : 0 < a) :
    i ∈ band n a ↔ n < i*a ∧ (i*a)^2 ≤ 3*n^2 := by
  simp only [band,mem_Ioc,Nat.div_lt_iff_lt_mul ha,Nat.le_div_iff_mul_le ha,
    top,Nat.le_sqrt,sq]

theorem segment (n a b j : ℕ) (ha : 0 < a) (hb : 0 < b) (hj : 0 < j) :
    (band n a).filter (strip n a b j) =
      Ioc (max (n/a) (3*n^2/(2*a*(j*b)))) (min (top n/a) (4*n^2/(2*a*(j*b)))) := by
  have hd : 0 < 2*a*(j*b) := by positivity
  rw [← Ioc_inter_Ioc]
  ext i
  simp only [band, mem_filter, mem_inter, mem_Ioc, strip, Nat.div_lt_iff_lt_mul hd,
    Nat.le_div_iff_mul_le hd,show 2*(i*a)*(j*b) = i*(2*a*(j*b)) by ring]

theorem interval {C p : ℝ} (hc : 0 ≤ C) (hp : 0 ≤ p)
    (hf : ∀ m, |F m| ≤ C*(m:ℝ)^p) (l u t : ℕ) (hu : u ≤ t) :
    |∑ i ∈ Ioc l u, f i| ≤ 2*C*(t:ℝ)^p := by
  by_cases hl : l ≤ u
  · have e : F u = F l + ∑ i ∈ Ioc l u, f i := by
      unfold F
      rw [← sum_union (show Disjoint (Ioc 0 l) (Ioc l u) by
        simp only [disjoint_left,mem_Ioc]; intros; omega)]
      congr 1
      ext i
      simp only [mem_union,mem_Ioc]
      omega
    have h (v : ℕ) (hv : v ≤ t) : |F v| ≤ C*(t:ℝ)^p :=
      (hf v).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hv) hp) hc)
    rw [show (∑ i ∈ Ioc l u, f i) = F u - F l by linarith]
    have hh := abs_add_le (F u) (-F l)
    rw [abs_neg,← sub_eq_add_neg] at hh
    linarith [h u hu,h l (hl.trans hu)]
  · rw [Ioc_eq_empty_of_le (by omega),sum_empty,abs_zero]
    positivity

theorem rowBound {C p : ℝ} (hc : 0 ≤ C) (hp : 0 ≤ p)
    (hf : ∀ m, |F m| ≤ C*(m:ℝ)^p) (n a b j : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hj : 0 < j) :
    |row n a b j| ≤ 4*C*((top n/a:ℕ):ℝ)^p := by
  unfold row
  rw [sum_add_distrib,← sum_filter,segment n a b j ha hb hj]
  apply (abs_add_le _ _).trans
  unfold band
  have h := add_le_add (interval hc hp hf (n/a) (top n/a) (top n/a) le_rfl)
    (interval hc hp hf (max (n/a) (3*n^2/(2*a*(j*b)))) _ (top n/a)
      (min_le_left _ (4*n^2/(2*a*(j*b)))))
  linarith


theorem unit (m : ℕ) : |f m| ≤ 1 := by
  unfold f
  split
  · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m))
  · norm_num

theorem top_le (n : ℕ) : top n ≤ 2*n := by
  have h := Nat.sqrt_le (3*n^2)
  unfold top
  nlinarith

theorem ratio_le (n a : ℕ) (ha : 0 < a) :
    ((top n / a : ℕ):ℝ) ≤ 2*(n:ℝ)/a := by
  rw [le_div_iff₀ (by positivity : (0:ℝ)<a)]
  exact_mod_cast (Nat.div_mul_le_self (top n) a).trans (top_le n)

theorem entryBound {C p : ℝ} (hc : 0 ≤ C) (hp : 0 ≤ p)
    (hf : ∀ m, |F m| ≤ C*(m:ℝ)^p) (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    |H n a b| ≤ (2*(n:ℝ)/b)*(4*C*(2*(n:ℝ)/a)^p) := by
  unfold H
  apply (abs_sum_le_sum_abs _ _).trans
  let M := 4*C*(2*(n:ℝ)/a)^p
  calc
    _ ≤ ∑ _j ∈ band n b, M := by
      apply sum_le_sum
      intro j hj
      have jpos := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hj).1
      rw [abs_mul]
      have ht := rowBound hc hp hf n a b j ha hb jpos
      have hh : |row n a b j| ≤ M :=
        ht.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (ratio_le n a ha) hp) (by positivity))
      exact (mul_le_mul (unit j) hh (abs_nonneg _) zero_le_one).trans (by simp [M])
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by unfold M; positivity)
      unfold band
      rw [Nat.card_Ioc]
      exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (ratio_le n b hb)

def weight (p : ℝ) (a : ℕ) : ℝ := 1/(a:ℝ)^p
def budget (p : ℝ) := ∑' a, weight p a

theorem finiteBudget {p : ℝ} (hp : 1 < p) (s : Finset ℕ) :
    ∑ a ∈ s, weight p a ≤ budget p :=
  Summable.sum_le_tsum s (fun _ _ => by unfold weight; positivity)
    (Real.summable_one_div_nat_rpow.mpr hp)

theorem squareEntry {C p : ℝ} (hc : 0 ≤ C) (hp : 0 ≤ p)
    (hf : ∀ m, |F m| ≤ C*(m:ℝ)^p) (n a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    H n a b ^ 2 ≤ (4*C)^2*(2*(n:ℝ))^(2+2*p)*weight (2*p) a*weight 2 b := by
  have he (x : ℝ) (hx : 0 ≤ x) : x^(2*p) = (x^p)^2 := by
    rw [mul_comm,← Real.rpow_mul_natCast hx]
    norm_num
  have hx : (2*(n:ℝ))^(2+2*p) = (2*(n:ℝ))^2*((2*(n:ℝ))^p)^2 := by
    rw [← he _ (by positivity)]
    by_cases h : n = 0
    · subst n
      simp [Real.zero_rpow (by linarith : 2+2*p ≠ 0)]
    · rw [Real.rpow_add (by positivity),Real.rpow_two]
  have h := pow_le_pow_left₀ (abs_nonneg _) (entryBound hc hp hf n a b ha hb) 2
  rw [sq_abs,Real.div_rpow (by positivity) (by positivity)] at h
  apply h.trans
  unfold weight
  rw [hx,he _ (by positivity),Real.rpow_two]
  exact le_of_eq (by ring)

theorem prefixToTrace {C p : ℝ} (hc : 0 ≤ C) (hp : 1/2 < p)
    (hf : ∀ m, |F m| ≤ C*(m:ℝ)^p) (n : ℕ) :
    T n ≤ (4*C)^2*(2*(n:ℝ))^(2+2*p)*budget (2*p)*budget 2 := by
  let A := (4*C)^2*(2*(n:ℝ))^(2+2*p)
  have hw (p : ℝ) : 0 ≤ ∑ i ∈ sites n, weight p i :=
    sum_nonneg fun i _ => by unfold weight; positivity
  calc
    T n ≤ ∑ a ∈ sites n, ∑ b ∈ sites n, A*weight (2*p) a*weight 2 b := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      exact squareEntry hc (by linarith) hf n a b
        (mem_Ioc.mp (mem_filter.mp ha).1).1 (mem_Ioc.mp (mem_filter.mp hb).1).1
    _ = A*(∑ a ∈ sites n, weight (2*p) a)*(∑ b ∈ sites n, weight 2 b) := by
      rw [Finset.mul_sum (sites n) _ A,sum_mul]
      exact sum_congr rfl fun _ _ => by rw [mul_sum]
    _ ≤ _ := by
      have hA : 0 ≤ A := by unfold A; positivity
      have h := finiteBudget (p:=2*p) (by linarith) (sites n)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h hA)
        (finiteBudget (by norm_num) _) (hw 2) (mul_nonneg hA ((hw _).trans h))
abbrev Idx (n : ℕ) := ↥(sites n)
def R0 (x a : ℕ) := if a ∣ x then f (x/a) else 0
def R (n : ℕ) : Matrix (Idx n) (Idx n) ℝ := fun x a => R0 x a
def Z (n : ℕ) : Matrix (Idx n) (Idx n) ℝ := fun x a => if a.val ∣ x.val then 1 else 0
def S (n x y : ℕ) : ℝ := 1 + if 3*n^2 < 2*x*y ∧ 2*x*y ≤ 4*n^2 then 1 else 0
def K (n : ℕ) : Matrix (Idx n) (Idx n) ℝ :=
  fun x y => if n < y.val then (if n < x.val then S n x y else 0) else 0
def B (n : ℕ) := (R n).transpose * K n * R n

theorem pos {n a : ℕ} (ha : a ∈ sites n) : 0 < a :=
  (mem_Ioc.mp (mem_filter.mp ha).1).1

theorem column {n : ℕ} (a : Idx n) (v : ℕ → ℝ) :
    (∑ x : Idx n, R n x a * (if n < x.val then v x else 0)) =
      ∑ i ∈ band n a, f i * v (i*a.val) := by
  have ha := pos a.property
  have ca : a.val.Coprime 6 := (mem_filter.mp a.property).2
  let A := (sites n).filter (fun x => a.val ∣ x ∧ n < x)
  let J := (band n a).filter (fun i => i.Coprime 6)
  calc
    _ = ∑ x ∈ A, f (x/a.val) * v x := by
      unfold R R0 A
      rw [sum_filter, sum_subtype (sites n) (p:=fun i => i ∈ sites n) (fun _ => Iff.rfl)]
      apply sum_congr rfl
      intro x _
      by_cases e : a.val ∣ x.val <;> by_cases h : n < x.val <;> simp [e,h]
    _ = ∑ i ∈ J, f i * v (i*a.val) := by
      symm
      apply sum_bij (fun i _ => i*a.val)
      · intro i hi
        simp only [J,mem_filter,band,mem_Ioc,Nat.div_lt_iff_lt_mul ha,
          Nat.le_div_iff_mul_le ha] at hi
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hi.1.2⟩,
          Nat.coprime_mul_iff_left.mpr ⟨hi.2,ca⟩⟩,dvd_mul_left _ _,hi.1.1⟩
      · exact fun _ _ _ _ h => Nat.mul_right_cancel ha h
      · intro x hx
        obtain ⟨hx,hd,h⟩ := mem_filter.mp hx
        refine ⟨x/a.val,?_,Nat.div_mul_cancel hd⟩
        obtain ⟨hx,cx⟩ := mem_filter.mp hx
        have e := Nat.div_mul_cancel hd
        rw [← e,Nat.coprime_mul_iff_left] at cx
        simp only [J,mem_filter,band,mem_Ioc,Nat.div_lt_iff_lt_mul ha,
          Nat.le_div_iff_mul_le ha,e]
        exact ⟨⟨h,(mem_Ioc.mp hx).2⟩,cx.1⟩
      · intro i _
        rw [Nat.mul_div_cancel _ ha]
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro i hi he
      have h : ¬ i.Coprime 6 := fun h => he (mem_filter.mpr ⟨hi,h⟩)
      simp [f,h]

theorem entry (n : ℕ) (a b : Idx n) : B n a b = H n a b := by
  unfold B
  rw [Matrix.mul_apply]
  let v := fun y : ℕ => ∑ i ∈ band n a, f i * S n (i*a.val) y
  calc
    _ = ∑ y : Idx n, R n y b * (if n < y.val then v y else 0) := by
      apply sum_congr rfl
      intro y _
      rw [mul_comm,Matrix.mul_apply]
      simp only [Matrix.transpose_apply,K]
      by_cases h : n < y.val
      · simp only [h, ↓reduceIte]
        rw [column a (fun x => S n x y)]
      · simp [h]
    _ = _ := by
      rw [column b v]
      unfold H row v
      simp only [S, strip, mul_add, mul_one, mul_ite,mul_zero]

theorem trace_eq (n : ℕ) : Matrix.trace ((B n).transpose * B n) = T n := by
  rw [WeilGram.energy]
  simp only [entry]
  unfold T
  rw [sum_subtype (sites n) (p:=fun i => i ∈ sites n) (fun _ => Iff.rfl)]
  exact sum_congr rfl fun i _ => (sum_subtype (sites n)
    (p:=fun j => j ∈ sites n) (fun _ => Iff.rfl) (fun j => H n i j ^ 2)).symm

theorem inverse (n : ℕ) : Z n * R n = 1 := by
  ext x a
  have ha := pos a.property
  have hx := pos x.property
  have cx : x.val.Coprime 6 := (mem_filter.mp x.property).2
  have xt := (mem_Ioc.mp (mem_filter.mp x.property).1).2
  have cd (d : ℕ) (hd : d ∣ x.val) : d.Coprime 6 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,Nat.coprime_mul_iff_left] at cx
    exact cx.1
  rw [Matrix.mul_apply, Matrix.one_apply]
  let A := (sites n).filter (fun i => i ∣ x.val ∧ a.val ∣ i)
  calc
    _ = ∑ i ∈ A, f (i/a.val) := by
      unfold Z R R0 A
      rw [sum_filter,sum_subtype (sites n) (p:=fun i => i ∈ sites n) (fun _ => Iff.rfl)]
      apply sum_congr rfl
      intro i _
      by_cases h : i.val ∣ x.val <;> by_cases e : a.val ∣ i.val <;> simp [h,e]
    _ = _ := by
      by_cases hd : a.val ∣ x.val
      · have hp := Nat.div_pos (Nat.le_of_dvd hx hd) ha
        have he : x.val/a.val=1 ↔ x=a := by
          constructor
          · intro eq
            have t := Nat.div_mul_cancel hd
            rw [eq,one_mul] at t
            exact Subtype.ext t.symm
          · rintro rfl
            exact Nat.div_self ha
        simp only [← he]
        rw [← WeilGram.inverse]
        symm
        apply sum_bij (fun i _ => i*a.val)
        · intro i hi
          have e := (Nat.dvd_div_iff_mul_dvd hd).mp (Nat.dvd_of_mem_divisors hi)
          rw [mul_comm] at e
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
            ⟨Nat.pos_of_dvd_of_pos e hx,(Nat.le_of_dvd hx e).trans xt⟩,cd _ e⟩,e,dvd_mul_left _ _⟩
        · exact fun _ _ _ _ h => Nat.mul_right_cancel ha h
        · intro i hi
          obtain ⟨_,hi,hdi⟩ := mem_filter.mp hi
          exact ⟨i/a.val,Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr
            (by rw [Nat.mul_div_cancel' hdi]; exact hi),hp.ne'⟩,Nat.div_mul_cancel hdi⟩
        · intro i hi
          have e := (Nat.dvd_div_iff_mul_dvd hd).mp (Nat.dvd_of_mem_divisors hi)
          rw [Nat.mul_div_cancel _ ha]
          simp [f,cd i (dvd_trans (dvd_mul_left _ _) e)]
      · have e : x ≠ a := by rintro rfl; exact hd dvd_rfl
        have h : A = ∅ := by
          apply eq_empty_of_forall_notMem
          intro i hi
          obtain ⟨_,h1,h2⟩ := mem_filter.mp hi
          exact hd (dvd_trans h2 h1)
        simp [h,e]


theorem reverse (n : ℕ) : R n * Z n = 1 := mul_eq_one_comm.mp (inverse n)

theorem gramEnergy (n : ℕ) (hn : 1 ≤ n) :
    WeilGram.form ((Z n).transpose * Z n) (fun a => f a.val) = 1 := by
  have he : 1 ∈ sites n := by
    apply mem_filter.mpr
    exact ⟨mem_Ioc.mpr ⟨by decide,Nat.le_sqrt.mpr (by nlinarith)⟩, by decide⟩
  let e : Idx n := ⟨1,he⟩
  have h (x : Idx n) : R n x e = f x.val := by
    simp [R,R0,e]
  have t : (R n).transpose * ((Z n).transpose * Z n) * R n = 1 := by
    rw [← Matrix.mul_assoc,← Matrix.transpose_mul,inverse,Matrix.transpose_one,
      Matrix.one_mul,inverse]
  have ht := congrArg (fun A : Matrix (Idx n) (Idx n) ℝ => A e e) t
  simp only [Matrix.mul_apply,Matrix.transpose_apply,h,Matrix.one_apply,↓reduceIte] at ht
  unfold WeilGram.form
  rw [Matrix.dotProduct_mulVec]
  exact ht

theorem matrixTraceBound {C p : ℝ} (hc : 0 ≤ C) (hp : 1/2 < p)
    (hf : ∀ m, |F m| ≤ C*(m:ℝ)^p) (n : ℕ) :
    Matrix.trace ((B n).transpose * B n) ≤
      (4*C)^2*(2*(n:ℝ))^(2+2*p)*budget (2*p)*budget 2 := by
  rw [trace_eq]
  exact prefixToTrace hc hp hf n

theorem oneSite {n : ℕ} (hn : 1 ≤ n) : 1 ∈ sites n :=
  mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,Nat.le_sqrt.mpr (by nlinarith)⟩, by decide⟩

theorem W0 (n : ℕ) (hn : 1 ≤ n) :
    WeilGram.form (K n) (fun x => f x.val) = H n 1 1 := by
  let e : Idx n := ⟨1,oneSite hn⟩
  have h (x : Idx n) : R n x e = f x.val := by simp [R,R0,e]
  have t := entry n e e
  unfold B at t
  simp only [Matrix.mul_apply,Matrix.transpose_apply,h] at t
  unfold WeilGram.form
  rw [Matrix.dotProduct_mulVec]
  exact t

theorem entryTransfer (n : ℕ) (a b : Idx n) {L : ℝ} (hl : 0 ≤ L) (ht : T n ≤ L^2) :
    |H n a b| ≤ L := by
  rw [← trace_eq] at ht
  rw [← entry]
  exact GramReturn.entry (B n) a b L hl ht

theorem bothSigns (n : ℕ) (hn : 1 ≤ n) {L : ℝ} (hl : 0 ≤ L) (ht : T n ≤ L^2) :
    |WeilGram.form (K n) (fun x => f x.val)| ≤ L := by
  rw [W0 n hn]
  exact entryTransfer n ⟨1,oneSite hn⟩ ⟨1,oneSite hn⟩ hl ht

theorem fixedSaving {C d : ℝ} (hc : 0 ≤ C) (_hd : 0 < d) (hd' : d < 1/2)
    (hf : ∀ m, |F m| ≤ C*(m:ℝ)^(1-d)) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ n : ℕ, T n ≤ K₀*(n:ℝ)^(4-2*d) := by
  have h (p : ℝ) : 0 ≤ budget p := by
    unfold budget
    exact tsum_nonneg fun i => by unfold weight; positivity
  refine ⟨(4*C)^2*2^(4-2*d)*budget (2*(1-d))*budget 2,
    mul_nonneg (mul_nonneg (by positivity) (h _)) (h _),fun n => ?_⟩
  apply (prefixToTrace hc (show 1/2 < 1-d by linarith) hf n).trans
  rw [show 2+2*(1-d)=4-2*d by ring,Real.mul_rpow (by norm_num) (by positivity)]
  exact le_of_eq (by ring)

theorem entryPower {K₀ d : ℝ} (hk : 0 ≤ K₀) (ht : ∀ n : ℕ, T n ≤ K₀*(n:ℝ)^(4-2*d))
    (n : ℕ) (a b : Idx n) :
    |H n a b| ≤ Real.sqrt K₀ * (n:ℝ)^(2-d) := by
  apply entryTransfer n a b (by positivity)
  rw [mul_pow, Real.sq_sqrt hk,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
  norm_num
  convert ht n using 2
  ring_nf

theorem dyadicPrefix {C p : ℝ} (hc : 0 ≤ C) (hp : 0 < p)
    (h : ∀ m, |F m - F (m/2)| ≤ C*(m:ℝ)^p) (m : ℕ) :
    |F m| ≤ C/(1-(1/2:ℝ)^p)*(m:ℝ)^p := by
  have hd : 0 < 1-(1/2:ℝ)^p :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hp)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m=0
    · simp [hm,F,Real.zero_rpow hp.ne']
    have hl : ((m/2:ℕ):ℝ) ≤ (1/2:ℝ)*m := by
      have hh : ((m/2:ℕ):ℝ)*2 ≤ m := by exact_mod_cast Nat.div_mul_le_self m 2
      linarith
    have ht := (ih (m/2) (Nat.div_lt_self (by omega) (by decide))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl hp.le)
        (div_nonneg hc hd.le))
    rw [Real.mul_rpow (by norm_num) (by positivity)] at ht
    calc
      |F m| ≤ |F m - F (m/2)| + |F (m/2)| := by
        simpa using abs_add_le (F m - F (m/2)) (F (m/2))
      _ ≤ _ := (add_le_add (h m) ht).trans (le_of_eq (by field_simp; ring))

end
end GramLift
#print axioms GramLift.band_spec
#print axioms GramLift.segment
#print axioms GramLift.interval
#print axioms GramLift.rowBound
#print axioms GramLift.unit
#print axioms GramLift.top_le
#print axioms GramLift.ratio_le
#print axioms GramLift.entryBound
#print axioms GramLift.finiteBudget
#print axioms GramLift.squareEntry
#print axioms GramLift.prefixToTrace
#print axioms GramLift.pos
#print axioms GramLift.column
#print axioms GramLift.entry
#print axioms GramLift.trace_eq
#print axioms GramLift.inverse
#print axioms GramLift.reverse
#print axioms GramLift.gramEnergy
#print axioms GramLift.matrixTraceBound
#print axioms GramLift.oneSite
#print axioms GramLift.W0
#print axioms GramLift.entryTransfer
#print axioms GramLift.bothSigns
#print axioms GramLift.fixedSaving
#print axioms GramLift.entryPower
#print axioms GramLift.dyadicPrefix
