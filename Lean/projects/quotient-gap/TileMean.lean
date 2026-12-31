import PrimeTwist
import Mathlib

open MeasureTheory Set Filter Asymptotics
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace TileMean

def width (n : ℕ) := min (n / 75) (Nat.sqrt n * n.size ^ 2)
def base (n : ℝ) := Icc (1.34*n) (1.36*n)
def recip (n x : ℝ) := 2*n^2/x
def ap (h r : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc ⌊s⌋₊ (⌊s⌋₊ + h),
    if k % 6 = r then (ArithmeticFunction.moebius k : ℝ) else 0
def row (h : ℕ) (s : ℝ) := ap h 1 s + ap h 5 s
def start (h : ℕ) (x : ℝ) := x - 2*h
def cost (n : ℝ) (h : ℕ) (x : ℝ) : ℝ :=
  let s := start h x
  let t := start h (recip n x)
  |PrimeTwist.cross (row h s) (row h (s+5*h)) (row h t) (row h (t+5*h))|
def avg (n : ℕ) := (∫ x in base n, cost n (width n) x) / ((n : ℝ)/50)

def Good (h : ℕ) (e s : ℝ) : Prop :=
  ∀ z : ℝ, s ≤ z → z ≤ s+5*h → ∀ r : ℕ, r = 1 ∨ r = 5 → |ap h r z| ≤ e

def Input (n : ℝ) (h : ℕ) (C : ℝ) : Prop :=
  ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc n (2*n) ∧
    volume.real E ≤ C*n/(Real.log n)^8 ∧
    ∀ s ∈ Icc n (2*n), s ∉ E → Good h (6*h/(Real.log n)^8) s

theorem window (s : ℝ) (h : ℕ) (hs : 0 ≤ s) :
    ⌊s + h⌋₊ = ⌊s⌋₊ + h := by
  exact Nat.floor_add_natCast hs h

theorem trivialAP (h r : ℕ) (s : ℝ) : |ap h r s| ≤ (h : ℝ) := by
  unfold ap
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.Ioc ⌊s⌋₊ (⌊s⌋₊ + h), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      split_ifs
      · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
      · simp
    _ = _ := by simp [Nat.card_Ioc]

theorem tile (n x e : ℝ) (h : ℕ) (u : Good h e (start h x))
    (v : Good h e (start h (recip n x))) : cost n h x ≤ 5*(2*e)^2 := by
  have aux (s : ℝ) (g : Good h e s) (z : ℝ) (l : s ≤ z) (r : z ≤ s+5*h) :
      |row h z| ≤ 2*e := by
    unfold row
    exact (abs_add_le _ _).trans (by linarith [g z l r 1 (.inl rfl),g z l r 5 (.inr rfl)])
  have w : (0 : ℝ) ≤ 5*h := by positivity
  have a := aux _ u _ le_rfl (le_add_of_nonneg_right w)
  have b := aux _ u _ (le_add_of_nonneg_right w) le_rfl
  have c := aux _ v _ le_rfl (le_add_of_nonneg_right w)
  have d := aux _ v _ (le_add_of_nonneg_right w) le_rfl
  unfold cost PrimeTwist.cross
  dsimp
  convert CrossProbe.localCost _ _ _ _ _ b a d c using 2
  ring

theorem geometry (n x : ℝ) (h : ℕ) (hn : 0 < n) (hh : 75*(h:ℝ) ≤ n)
    (hx : x ∈ base n) :
    start h x ∈ Icc n (2*n) ∧ start h (recip n x) ∈ Icc n (2*n) := by
  obtain ⟨a,b⟩ := hx
  have px : 0 < x := by linarith
  have lo : 1.4*n ≤ recip n x := by
    apply (le_div_iff₀ px).mpr
    nlinarith [mul_le_mul_of_nonneg_left b hn.le]
  have hi : recip n x ≤ 1.6*n := by
    apply (div_le_iff₀ px).mpr
    nlinarith [mul_le_mul_of_nonneg_left a hn.le]
  unfold start
  simp only [mem_Icc]
  constructor <;> constructor <;> linarith

theorem pull (E : Set ℝ) (g : ℝ → ℝ) (h : LipschitzOnWith 2 g E) :
    volume (g '' E) ≤ 2 * volume E := by
  simpa [hausdorffMeasure_real] using h.hausdorffMeasure_image_le (d := 1) (by norm_num)

theorem inverseLip (n : ℝ) (h : ℕ) (hn : 0 < n) (E : Set ℝ)
    (he : E ⊆ Icc n (2*n)) :
    LipschitzOnWith 2 (fun s => recip n (s+2*h)) E := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have a : n ≤ x+2*h := by linarith [(he hx).1]
  have b : n ≤ y+2*h := by linarith [(he hy).1]
  have u := hn.trans_le a
  have v := hn.trans_le b
  have q : n^2 ≤ (x+2*h)*(y+2*h) := by
    rw [sq]
    exact mul_le_mul a b hn.le u.le
  simp only [Real.dist_eq, recip, NNReal.coe_ofNat]
  rw [show 2*n^2/(x+2*h)-2*n^2/(y+2*h) =
      2*n^2*(y-x)/((x+2*h)*(y+2*h)) by field_simp; ring,
      abs_div, abs_mul, abs_of_pos (mul_pos u v), abs_of_nonneg (by positivity : 0 ≤ 2*n^2),
      abs_sub_comm y x]
  apply (div_le_iff₀ (mul_pos u v)).mpr
  nlinarith [mul_le_mul_of_nonneg_right q (abs_nonneg (x-y))]

def bad (n : ℝ) (h : ℕ) (E : Set ℝ) :=
  base n ∩ ((start h ⁻¹' E) ∪ ((fun x => start h (recip n x)) ⁻¹' E))

theorem badSize (n : ℝ) (h : ℕ) (hn : 0 < n) (E : Set ℝ)
    (he : E ⊆ Icc n (2*n)) :
    volume.real (bad n h E) ≤ 4 * volume.real E := by
  let f := fun s : ℝ => s + 2*h
  let g := fun s : ℝ => recip n (s + 2*h)
  have hf : LipschitzOnWith 2 f E := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simp only [f, dist_add_right, NNReal.coe_ofNat]
    linarith [dist_nonneg (x := x) (y := y)]
  have sub : bad n h E ⊆ (f '' E) ∪ (g '' E) := by
    rintro x ⟨_,hx|hx⟩
    · exact Or.inl ⟨start h x,hx,by simp [f,start]⟩
    · refine Or.inr ⟨start h (recip n x),hx,?_⟩
      simp only [g,start,sub_add_cancel,recip]
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity : 2*n^2 ≠ 0)]
  have fin : volume E ≠ ∞ := ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono he)
  have t := (measure_mono sub (μ := volume)).trans ((measure_union_le _ _).trans
    (add_le_add (pull E f hf) (pull E g (inverseLip n h hn E he))))
  have z := ENNReal.toReal_mono (by finiteness) t
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at z
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at z
  unfold Measure.real
  linarith

theorem measurableCost (n : ℝ) (h : ℕ) : Measurable (cost n h) := by
  have m (r : ℕ) : Measurable (ap h r) := by
    let F := fun t : ℕ => ∑ k ∈ Finset.Ioc t (t+h),
      if k % 6 = r then (ArithmeticFunction.moebius k : ℝ) else 0
    exact (measurable_of_countable F).comp measurable_id.nat_floor
  have R : Measurable (row h) := (m 1).add (m 5)
  have S : Measurable (start h) := by unfold start; fun_prop
  have T : Measurable (recip n) := by unfold recip; fun_prop
  unfold cost PrimeTwist.cross
  dsimp
  fun_prop

theorem integrate (I B : Set ℝ) (hI : MeasurableSet I) (fin : volume I ≠ ∞)
    (hB : MeasurableSet B) (sub : B ⊆ I) (f : ℝ → ℝ) (m : Measurable f)
    (P Q : ℝ) (p : 0 ≤ P) (lo : ∀ x, 0 ≤ f x)
    (hi : ∀ x, f x ≤ Q) (good : ∀ x ∈ I, x ∉ B → f x ≤ P) :
    (∫ x in I, f x) ≤ volume.real I * P + volume.real B * Q := by
  have : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using fin.lt_top⟩
  have fi : IntegrableOn f I := by
    apply (integrable_const Q).mono' m.aestronglyMeasurable
    exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (lo x)] using hi x
  have bi : Integrable (B.indicator fun _ => Q) (volume.restrict I) :=
    (integrable_const Q).indicator hB
  have a : (∫ x in I, f x) ≤ ∫ x in I, P + B.indicator (fun _ => Q) x := by
    apply setIntegral_mono_on fi ((integrable_const P).add bi) hI
    intro x hx
    by_cases b : x ∈ B
    · simpa [b] using (hi x).trans (le_add_of_nonneg_left p)
    · simpa [b] using good x hx b
  rw [integral_add (integrable_const P) bi, integral_indicator hB, setIntegral_const,
    setIntegral_const, measureReal_restrict_apply hB, inter_eq_self_of_subset_left sub] at a
  simpa using a

theorem averageStep (n C : ℝ) (h : ℕ) (hn : 0 < n) (hh : 75*(h:ℝ) ≤ n)
    (input : Input n h C) :
    (∫ x in base n, cost n h x) ≤
    n/50 * (5*(2*(6*h/(Real.log n)^8))^2) + (4*(C*n/(Real.log n)^8))*(5*(2*(h:ℝ))^2) := by
  obtain ⟨E,m,sub,size,good⟩ := input
  have bm : MeasurableSet (bad n h E) := by
    unfold bad
    apply measurableSet_Icc.inter
    apply MeasurableSet.union
    · exact m.preimage (by unfold start; fun_prop)
    · exact m.preimage (by unfold start recip; fun_prop)
  have hi (x : ℝ) : cost n h x ≤ 5*(2*(h:ℝ))^2 :=
    tile n x h h (fun _ _ _ r _ => trivialAP h r _) (fun _ _ _ r _ => trivialAP h r _)
  have a := integrate (base n) (bad n h E) measurableSet_Icc (by simp [base, Real.volume_Icc])
    bm inter_subset_left _ (measurableCost n h) (5*(2*(6*h/(Real.log n)^8))^2)
    (5*(2*(h:ℝ))^2) (by positivity) (fun _ => abs_nonneg _) hi
  have b : volume.real (base n) = n/50 := by
    rw [base, Real.volume_real_Icc, max_eq_left (by linarith)]
    ring
  rw [b] at a
  refine (a ?_).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((badSize n h hn E sub).trans (by gcongr)) (by positivity)))
  intro x hx out
  obtain ⟨u,v⟩ := geometry n x h hn hh hx
  exact tile n x _ h (good _ u fun z => out ⟨hx,Or.inl z⟩)
    (good _ v fun z => out ⟨hx,Or.inr z⟩)

theorem height (n : ℕ) (hn : 1 ≤ Real.log n) :
    (width n : ℝ)^2 ≤ 81 * n * (Real.log n)^4 := by
  have hp : 0 < n := by
    by_contra! z
    norm_num [Nat.eq_zero_of_le_zero z] at hn
  have k := Nat.size_pos.mpr hp
  have v : 2^(n.size - 1) ≤ n := Nat.lt_size.mp (by omega)
  have w := Real.log_le_log (by positivity) (show (2:ℝ)^(n.size - 1) ≤ n by exact_mod_cast v)
  rw [Real.log_pow, Nat.cast_sub k, Nat.cast_one] at w
  have ls : (n.size : ℝ) ≤ 3 * Real.log n := by
    have t : (1:ℝ) ≤ n.size := by exact_mod_cast k
    nlinarith [Real.log_two_gt_d9]
  have s : (Nat.sqrt n : ℝ)^2 ≤ n := by
    exact_mod_cast (show Nat.sqrt n ^ 2 ≤ n by rw [sq]; exact Nat.sqrt_le n)
  have b : (width n : ℝ) ≤ Nat.sqrt n * (n.size:ℝ)^2 := by
    exact_mod_cast (min_le_right (n/75) (Nat.sqrt n * n.size ^ 2))
  calc
    _ ≤ ((Nat.sqrt n : ℝ) * (3*Real.log n)^2)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact b.trans (by gcongr)
    _ = (Nat.sqrt n : ℝ)^2 * (81*(Real.log n)^4) := by ring
    _ ≤ (n:ℝ) * (81*(Real.log n)^4) := by gcongr
    _ = _ := by ring

theorem budget (n L h C : ℝ) (hn : 0 < n) (hl : 1 ≤ L) (hc : 0 ≤ C)
    (hh : h^2 ≤ 81*n*L^4) :
    (n/50 * (5*(2*(6*h/L^8))^2) + (4*(C*n/L^8))*(5*(2*h)^2))/(n/50) ≤
      (720 + 4000*C)*81*(n/L^4) := by
  have pl : 0 < L := by linarith
  have r : 1 ≤ L^8 := one_le_pow₀ hl
  calc
    _ = (720/L^8 + 4000*C)*h^2/L^8 := by field_simp; ring
    _ ≤ (720 + 4000*C)*(81*n*L^4)/L^8 := by
      have : 720/L^8 ≤ 720 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      gcongr
    _ = _ := by field_simp

theorem average (C : ℝ) (hc : 0 ≤ C)
    (hyp : ∀ᶠ n : ℕ in atTop, Input n (width n) C) :
    avg =O[atTop] (fun n : ℕ => (n:ℝ)/(Real.log n)^4) := by
  rw [isBigO_iff]
  refine ⟨(720 + 4000*C)*81, ?_⟩
  filter_upwards [hyp, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1), eventually_ge_atTop 1] with n hi hl hp
  change 1 ≤ Real.log n at hl
  have hn : 0 < (n:ℝ) := by exact_mod_cast hp
  have hh : 75*(width n:ℝ) ≤ n := by
    exact_mod_cast (show 75*width n ≤ n from
      (Nat.mul_le_mul_left 75 (min_le_left _ _)).trans (Nat.mul_div_le n 75))
  have pos : 0 ≤ avg n := by
    apply div_nonneg _ (by positivity)
    exact integral_nonneg fun _ => abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg pos, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_right (averageStep n C _ hn hh hi)
    (by positivity : 0 ≤ (n:ℝ)/50)).trans (budget _ _ _ _ hn hl hc (height n hl))

def MajorArc : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ H : ℕ,
    n ≤ H^2 → H ≤ n → ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Icc (n:ℝ) (2*n) ∧
      volume.real E ≤ C*n/(Real.log n)^8 ∧
      ∀ s ∈ Icc (n:ℝ) (2*n), s ∉ E → ∀ (z : ℝ) (k : ℕ), s ≤ z → z+k ≤ s+H →
        ∀ r : ℕ, r = 1 ∨ r = 5 → |ap k r z| ≤ (H:ℝ)/(Real.log n)^8

theorem admissible (n : ℕ) (hn : 22500 ≤ n) :
    n ≤ (6*width n)^2 ∧ 6*width n ≤ n := by
  have hs := Nat.sqrt_le n
  have h1 := Nat.lt_succ_sqrt n
  have h2 : 1 ≤ n.size := Nat.size_pos.mpr (by omega)
  have h3 : Nat.sqrt n ≤ n/75 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 75)).mpr
    by_cases v : Nat.sqrt n ≤ 150
    · omega
    · nlinarith
  have h4 : Nat.sqrt n ≤ width n :=
    le_min h3 (Nat.le_mul_of_pos_right _ (by positivity))
  have h5 : 75*width n ≤ n :=
    (Nat.mul_le_mul_left 75 (min_le_left _ _)).trans (Nat.mul_div_le n 75)
  have h6 : 0 < Nat.sqrt n := by
    by_contra! bad
    rw [show Nat.sqrt n = 0 by omega] at h1
    norm_num at h1
    omega
  constructor
  · calc
      n ≤ (Nat.sqrt n + 1)^2 := by nlinarith
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  · omega

theorem specializeArc (arc : MajorArc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Input n (width n) C := by
  obtain ⟨C,hC,h⟩ := arc
  refine ⟨C,hC,?_⟩
  filter_upwards [h, eventually_ge_atTop 22500] with n h0 hn
  obtain ⟨l,u⟩ := admissible n hn
  obtain ⟨E,m,sub,size,ok⟩ := h0 _ l u
  refine ⟨E,m,sub,size,?_⟩
  intro s hs out z a b r hr
  have q := ok s hs out z (width n) a (by push_cast; linarith) r hr
  push_cast at q
  exact q

theorem fromMajorArc (arc : MajorArc) :
    avg =O[atTop] (fun n : ℕ => (n:ℝ)/(Real.log n)^4) := by
  obtain ⟨C,hC,h⟩ := specializeArc arc
  exact average C hC h

end TileMean

#print axioms TileMean.window
#print axioms TileMean.trivialAP
#print axioms TileMean.tile
#print axioms TileMean.geometry
#print axioms TileMean.pull
#print axioms TileMean.inverseLip
#print axioms TileMean.badSize
#print axioms TileMean.measurableCost
#print axioms TileMean.integrate
#print axioms TileMean.averageStep
#print axioms TileMean.height
#print axioms TileMean.budget
#print axioms TileMean.average
#print axioms TileMean.admissible
#print axioms TileMean.specializeArc
#print axioms TileMean.fromMajorArc
