import GarciaSupercharUnconditional

/- Interval evaluator and soundness. GarciaFixedHeightRefinement proves ReplaySound
   for the implementing weight and prefix table. -/
namespace AtlasPairs.SupercharUnconditional.FixedHeight
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

structure IV where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr, Inhabited

def zero : IV := ⟨0,0⟩
def add (a b : IV) : IV := ⟨a.lo+b.lo,a.hi+b.hi⟩
def sub (a b : IV) : IV := ⟨a.lo-b.hi,a.hi-b.lo⟩
def ceilDiv (a b : ℤ) : ℤ := -((-a)/b)
def rat (S n d : ℤ) : IV := ⟨S*n/d,ceilDiv (S*n) d⟩
def mulRat (a : IV) (n d : ℤ) : IV :=
  if 0 ≤ n then ⟨a.lo*n/d,ceilDiv (a.hi*n) d⟩
  else ⟨a.hi*n/d,ceilDiv (a.lo*n) d⟩
def square (S : ℤ) (a : IV) : IV :=
  if 0 ≤ a.lo then ⟨a.lo*a.lo/S,ceilDiv (a.hi*a.hi) S⟩
  else if a.hi ≤ 0 then ⟨a.hi*a.hi/S,ceilDiv (a.lo*a.lo) S⟩
  else ⟨0,ceilDiv (max (-a.lo) a.hi * max (-a.lo) a.hi) S⟩

/-- Scaled containment; the caller always supplies S > 0. -/
def Holds (S : ℤ) (a : IV) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ (S : ℝ)*x ∧ (S : ℝ)*x ≤ (a.hi : ℝ)

theorem zero_sound (S : ℤ) : Holds S zero 0 := by simp [Holds,zero]
theorem add_sound {S : ℤ} {a b : IV} {x y : ℝ}
    (ha : Holds S a x) (hb : Holds S b y) : Holds S (add a b) (x+y) := by
  rcases ha with ⟨ha₁,ha₂⟩; rcases hb with ⟨hb₁,hb₂⟩
  constructor <;> simp only [add,Int.cast_add] <;> linarith

theorem sub_sound {S : ℤ} {a b : IV} {x y : ℝ}
    (ha : Holds S a x) (hb : Holds S b y) : Holds S (sub a b) (x-y) := by
  rcases ha with ⟨ha₁,ha₂⟩; rcases hb with ⟨hb₁,hb₂⟩
  constructor <;> simp only [sub,Int.cast_sub] <;> linarith

/-- Positive divisor is essential. Check Int lemma names on pinned Lean. -/
theorem rounding (a d : ℤ) (hd : 0 < d) :
    (a/d : ℤ) * d ≤ a ∧ a ≤ ceilDiv a d * d := by
  have h₁ := Int.ediv_mul_le a (ne_of_gt hd)
  have h₂ := Int.ediv_mul_le (-a) (ne_of_gt hd)
  exact ⟨h₁, by unfold ceilDiv; linarith⟩

theorem round_real (a d : ℤ) (hd : 0 < d) :
    ((a/d : ℤ) : ℝ) ≤ (a : ℝ)/(d : ℝ) ∧
      (a : ℝ)/(d : ℝ) ≤ (ceilDiv a d : ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨h₁,h₂⟩ := rounding a d hd
  exact ⟨(le_div_iff₀ hd').2 (by exact_mod_cast h₁),
    (div_le_iff₀ hd').2 (by exact_mod_cast h₂)⟩

theorem rat_sound (S n d : ℤ) (hd : 0 < d) :
    Holds S (rat S n d) ((n : ℝ)/(d : ℝ)) := by
  simpa [Holds,rat,mul_div_assoc] using round_real (S*n) d hd

/-- Generic outward quotient of a scaled real interval. -/
theorem mulRat_sound {S n d : ℤ} {a : IV} {x : ℝ}
    (hd : 0 < d) (ha : Holds S a x) :
    Holds S (mulRat a n d) (((n : ℝ)/(d : ℝ))*x) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rcases ha with ⟨hl,hu⟩
  unfold mulRat Holds
  split_ifs with hn
  · have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have L := (round_real (a.lo*n) d hd).1
    have U := (round_real (a.hi*n) d hd).2
    constructor
    · refine L.trans ?_
      push_cast
      rw [show (S : ℝ)*((n : ℝ)/(d : ℝ)*x) = ((S : ℝ)*x*(n : ℝ))/(d : ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl hn') hd'.le
    · refine le_trans ?_ U
      push_cast
      rw [show (S : ℝ)*((n : ℝ)/(d : ℝ)*x) = ((S : ℝ)*x*(n : ℝ))/(d : ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hn') hd'.le
  · have hn' : (n : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hn)
    have L := (round_real (a.hi*n) d hd).1
    have U := (round_real (a.lo*n) d hd).2
    constructor
    · refine L.trans ?_
      push_cast
      rw [show (S : ℝ)*((n : ℝ)/(d : ℝ)*x) = ((S : ℝ)*x*(n : ℝ))/(d : ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_right hu hn') hd'.le
    · refine le_trans ?_ U
      push_cast
      rw [show (S : ℝ)*((n : ℝ)/(d : ℝ)*x) = ((S : ℝ)*x*(n : ℝ))/(d : ℝ) by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_right hl hn') hd'.le

/-- Square proof candidate uses exact sign cases, no interval monotonicity assumption across 0. -/
theorem square_sound {S : ℤ} {a : IV} {x : ℝ}
    (hS : 0 < S) (ha : Holds S a x) : Holds S (square S a) (x^2) := by
  have hs : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  rcases ha with ⟨hl,hu⟩
  have eq : (S : ℝ)*x^2 = ((S : ℝ)*x)^2/(S : ℝ) := by field_simp
  unfold Holds square
  rw [eq]
  split_ifs with h₁ h₂
  · have h₁' : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h₁
    have hx := h₁'.trans hl
    constructor
    · refine (round_real (a.lo*a.lo) S hS).1.trans ?_
      push_cast
      simpa [pow_two] using div_le_div_of_nonneg_right (mul_self_le_mul_self h₁' hl) hs.le
    · refine le_trans ?_ (round_real (a.hi*a.hi) S hS).2
      push_cast
      simpa [pow_two] using div_le_div_of_nonneg_right (mul_self_le_mul_self hx hu) hs.le
  · have h₂' : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h₂
    have hx := hu.trans h₂'
    constructor
    · refine (round_real (a.hi*a.hi) S hS).1.trans ?_
      push_cast
      apply div_le_div_of_nonneg_right _ hs.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (neg_nonneg.mpr (add_nonpos hx h₂'))]
    · refine le_trans ?_ (round_real (a.lo*a.lo) S hS).2
      push_cast
      apply div_le_div_of_nonneg_right _ hs.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (neg_nonneg.mpr (add_nonpos (hl.trans hx) hx))]
  · let m : ℤ := max (-a.lo) a.hi
    have hm₁ : -(a.lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_left (-a.lo) a.hi)
    have hm₂ : (a.hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right (-a.lo) a.hi)
    have hleft : -(m : ℝ) ≤ (S : ℝ)*x := by linarith
    have hright : (S : ℝ)*x ≤ (m : ℝ) := hu.trans hm₂
    constructor
    · simpa only [Int.cast_zero] using (div_nonneg (sq_nonneg ((S : ℝ) * x)) hs.le)
    · refine le_trans ?_ (round_real (m*m) S hS).2
      push_cast
      apply div_le_div_of_nonneg_right _ hs.le
      nlinarith [mul_nonneg (sub_nonneg.mpr hright) (sub_nonneg.mpr hleft)]

/-- Weight uses Mathlib's exact arithmetic definitions, not a trusted sieve. -/
def weightNum (n : ℕ) : ℤ :=
  if 1 ≤ n ∧ n.Coprime 6 then μ n * ∏ p ∈ n.primeFactors, (p : ℤ) else 0

def weightDen (n : ℕ) : ℤ := ∏ p ∈ n.primeFactors, ((p : ℤ)+1)
def weightIV (S : ℤ) (n : ℕ) : IV := rat S (weightNum n) (weightDen n)

/-- Candidate discharge of the weight component. Uses exactly the existing definition. -/
theorem weight_sound (S : ℤ) (n : ℕ) : Holds S (weightIV S n) (coprimeWeight n) := by
  have hd : 0 < weightDen n := by
    unfold weightDen
    apply Finset.prod_pos
    intro p hp
    positivity
  have hr := rat_sound S (weightNum n) (weightDen n) hd
  have heq : (weightNum n : ℝ) / (weightDen n : ℝ) = coprimeWeight n := by
    unfold weightNum weightDen coprimeWeight
    split_ifs with hn
    · push_cast
      rw [Finset.prod_div_distrib]
      ring
    · simp
  rwa [heq] at hr

def sumI : ℕ → (ℕ → IV) → IV
  | 0, _ => zero
  | n+1, f => add (sumI n f) (f (n+1))

theorem sumI_sound (S : ℤ) (n : ℕ) (f : ℕ → IV) (g : ℕ → ℝ)
    (h : ∀ i ∈ Icc 1 n, Holds S (f i) (g i)) :
    Holds S (sumI n f) (∑ i ∈ Icc 1 n, g i) := by
  induction n with
  | zero => simpa [sumI] using zero_sound S
  | succ n ih =>
    rw [sumI, sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    exact add_sound (ih (fun i hi => h i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (Nat.le_succ n)⟩)))
      (h (n+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩))

/-- Prefix implementation; getD fallback is never used for valid indices. -/
def prefixTable (S : ℤ) (e : ℕ) : ℕ → Array IV
  | 0 => #[zero]
  | m+1 => let a := prefixTable S e m
           a.push (add (a.getD m zero) (weightIV S (e*(m+1))))
def window (a : Array IV) (M k : ℕ) : IV :=
  sub (a.getD (min k M) zero) (a.getD (k/2) zero)
def layer (S : ℤ) (Y e : ℕ) : IV :=
  if e.Coprime 6 ∧ μ e ≠ 0 then
    let M := Y/e
    let a := prefixTable S e M
    mulRat (sumI (2*M-1) (fun k => mulRat (square S (window a M k)) 1 (k*(k+1) : ℕ))) (μ e) e
  else zero

def eval (S : ℤ) (Y : ℕ) : IV := sumI Y (layer S Y)

/-- Soundness of the implementing weight and prefix table. -/
structure ReplaySound (S : ℤ) : Prop where
  weight : ∀ n : ℕ, Holds S (weightIV S n) (coprimeWeight n)
  window : ∀ Y e k : ℕ, 1 ≤ e → e ≤ Y → 1 ≤ k → k ≤ 2*(Y/e)-1 →
    Holds S (FixedHeight.window (prefixTable S e (Y/e)) (Y/e) k) (dyadicWeightSum Y e k)

noncomputable def layerReal (Y e : ℕ) : ℝ :=
  if e.Coprime 6 then ((μ e : ℝ)/(e : ℝ))*
    ∑ k ∈ Icc 1 (2*(Y/e)-1), dyadicWeightSum Y e k ^ 2 / ((k : ℝ)*((k : ℝ)+1))
  else 0

theorem layer_sound {S : ℤ} (hS : 0 < S) (r : ReplaySound S)
    (Y e : ℕ) (he : e ∈ Icc 1 Y) : Holds S (layer S Y e) (layerReal Y e) := by
  obtain ⟨he₁,he₂⟩ := mem_Icc.mp he
  by_cases hc : e.Coprime 6
  · by_cases hm : μ e = 0
    · simp [layer,layerReal,hm,zero_sound]
    · simp only [layer,layerReal,ite_eq_left hc,ite_eq_left (And.intro hc hm)]
      have hd : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he₁
      -- Cast of the natural denominator into Int, then into Real.
      have hh := mulRat_sound (S := S) (n := μ e) hd
        (a := sumI (2*(Y/e)-1) (fun k => mulRat
          (square S (window (prefixTable S e (Y/e)) (Y/e) k)) 1 (k*(k+1) : ℕ)))
        (x := ∑ k ∈ Icc 1 (2*(Y/e)-1), dyadicWeightSum Y e k ^ 2 / ((k : ℝ)*((k : ℝ)+1)))
      apply hh
      apply sumI_sound
      intro k hk
      obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
      have hdK : (0 : ℤ) < ((k*(k+1) : ℕ) : ℤ) := by positivity
      have ht := mulRat_sound (n := 1) hdK (square_sound hS (r.window Y e k he₁ he₂ hk₁ hk₂))
      simpa [Nat.cast_mul,Nat.cast_add,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using ht
  · simp [layer,layerReal,hc,zero_sound]

theorem eval_sound {S : ℤ} (hS : 0 < S) (r : ReplaySound S) (Y : ℕ) (hY : 1 ≤ Y) :
    Holds S (eval S Y) ((1 : ℝ)/2+pairCoefficient Y/density 6) := by
  rw [pairCoefficient_discrete_square_identity Y hY, sum_filter]
  exact sumI_sound S Y (layer S Y) (layerReal Y) (layer_sound hS r Y)

def scale : ℤ := 1000000000000

theorem positive_of_certificate (r : ReplaySound scale)
    (h : eval scale 64462 = ⟨595084601,595245518⟩) :
    0 < (1 : ℝ)/2+pairCoefficient 64462/density 6 := by
  have hh := (eval_sound (S := scale) (by norm_num [scale]) r 64462 (by decide)).1
  rw [h] at hh
  norm_num [scale] at hh
  linarith

theorem negative_of_certificate (r : ReplaySound scale)
    (h : eval scale 64463 = ⟨-80440793,-80279876⟩) :
    (1 : ℝ)/2+pairCoefficient 64463/density 6 < 0 := by
  have hh := (eval_sound (S := scale) (by norm_num [scale]) r 64463 (by decide)).2
  rw [h] at hh
  norm_num [scale] at hh
  linarith

theorem eventual_64463 (r : ReplaySound scale)
    (h : eval scale 64463 = ⟨-80440793,-80279876⟩) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      bandSum N ^ 2 + c*(N : ℝ) ≤ ∑ z ∈ highPairs N 64463, pairWeight z :=
  highPairs_eventually_positive_of_coeff_neg 64463 (negative_of_certificate r h)

end AtlasPairs.SupercharUnconditional.FixedHeight

