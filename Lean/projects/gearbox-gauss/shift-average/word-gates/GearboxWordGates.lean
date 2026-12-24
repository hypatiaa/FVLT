import GearboxCoherent

/- Candidate only. No replay of this module has been performed.
   Open obligations are named Prop definitions, never axioms or admitted proofs.
   Wire 0 starts at the most significant input. -/
noncomputable section
namespace Ratioque.GearboxGauss.ShiftAverage.WordGates
open Coherent Words Finset
open scoped Matrix
open scoped Classical

abbrev Wire (M r : ℕ) := Fin r → Fin M

variable {M L r : ℕ}

def input (hm : 0 < M) (x : Fin (M^r)) : Wire M r :=
  fun j => ⟨digit M x.val (r-1-j.val), Nat.mod_lt _ hm⟩

def output (hm : 0 < M) (y : Fin (M^r)) : Wire M r :=
  fun i => ⟨digit M y.val i.val, Nat.mod_lt _ hm⟩

def readWord (z : Wire M r) (j : ℕ) : ℕ :=
  if h : j < r then (z ⟨j,h⟩).val else 0

/-- The post-Fourier diagonal in turns. For 'false' its only live
    summand is j=i+1. 'true' restores all omitted terms at this layer. -/
def diagTurns (L : ℕ) (allTerms : Bool) (i : Fin r) (z : Wire M r) : ℝ :=
  ∑ j ∈ range r,
    if i.val < j then
      kept M L i.val j (z i).val (readWord z j) +
        (if allTerms then restored M L i.val j (z i).val (readWord z j) else 0)
    else 0

def phaseAt (L : ℕ) (b : Bool) (i : Fin r) (z : Wire M r) : ℂ :=
  cis (2 * Real.pi * diagTurns L b i z)

def Off (i : Fin r) (z w : Wire M r) : Prop :=
  ∀ t, t ≠ i → z t = w t

def Tail (k : ℕ) (z x : Wire M r) : Prop :=
  ∀ t, k ≤ t.val → z t = x t

def mix (k : ℕ) (x y : Wire M r) : Wire M r :=
  fun t => if t.val < k then y t else x t

/-- Left multiplication by the diagonal after a single local S M. -/
def layer (L : ℕ) (b : Bool) (i : Fin r) : Gate (Wire M r) :=
  fun z w => if Off i z w then phaseAt L b i z * S M (z i) (w i) else 0

/-- First h layers full, remainder retained. Time increases to the left. -/
def run (M L r h : ℕ) : ℕ → Gate (Wire M r)
  | 0 => 1
  | k+1 => if hk : k < r then
      layer L (decide (k < h)) ⟨k,hk⟩ * run M L r h k
    else run M L r h k

def circuit (L h : ℕ) (hm : 0 < M) : Mat (M^r) :=
  fun y x => run M L r h r (output hm y) (input hm x)

/-- The weight on the unique path to the mixed word. -/
def weight (L h : ℕ) (x y : Wire M r) : ℕ → ℂ
  | 0 => 1
  | k+1 => if hk : k < r then
      (phaseAt L (decide (k < h)) ⟨k,hk⟩ (mix (k+1) x y) *
        S M (y ⟨k,hk⟩) (x ⟨k,hk⟩)) * weight L h x y k
    else weight L h x y k

lemma mix_tail (k : ℕ) (x y : Wire M r) : Tail k (mix k x y) x := by
  intro t ht
  simp [mix, Nat.not_lt.mpr ht]

lemma mix_off (i : Fin r) (x y : Wire M r) :
    Off i (mix (i.val+1) x y) (mix i.val x y) := by
  intro t ht
  have hne : t.val ≠ i.val := fun e => ht (Fin.ext e)
  simp only [mix, show (t.val < i.val+1) ↔ t.val < i.val by omega]

lemma forced (i : Fin r) {x y z : Wire M r}
    (ho : Off i (mix (i.val+1) x y) z) (ht : Tail i.val z x) :
    z = mix i.val x y := by
  funext t
  by_cases e : t.val < i.val
  · have hne : t ≠ i := fun h => (Nat.ne_of_lt e) (congrArg Fin.val h)
    rw [← ho t hne]
    simp [mix, e, show t.val < i.val+1 by omega]
  · simp [mix, e, ht t (by omega)]

lemma support (M L r h k : ℕ) (z x : Wire M r)
    (hn : ¬ Tail k z x) : run M L r h k z x = 0 := by
  induction k generalizing z with
  | zero =>
    have hne : z ≠ x := by
      intro e
      apply hn
      subst z
      exact fun _ _ => rfl
    simp [run, Matrix.one_apply, hne]
  | succ k ih =>
    rw [run]
    split
    next hk =>
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro w _
      by_cases ho : Off ⟨k,hk⟩ z w
      · have ht : ¬ Tail k w x := by
          intro hw
          apply hn
          intro t he
          have hne : t ≠ (⟨k,hk⟩ : Fin r) := by
            intro eq
            subst t
            simp at he
          exact (ho t hne).trans (hw t (by omega))
        rw [ih w ht, mul_zero]
      · simp [layer, ho]
    next hk =>
      apply ih
      intro ht
      exact hn (fun t he => ht t (by omega))

theorem unique_path (L h : ℕ) (x y : Wire M r) (k : ℕ) (hk : k ≤ r) :
    run M L r h k (mix k x y) x = weight L h x y k := by
  induction k with
  | zero =>
    have e : mix 0 x y = x := by funext t; simp [mix]
    rw [e]; simp [run, weight, Matrix.one_apply]
  | succ k ih =>
    have he : k < r := hk
    rw [run, dif_pos he, weight, dif_pos he, Matrix.mul_apply]
    rw [sum_eq_single (mix k x y)]
    · rw [ih (by omega)]
      have ho : Off ⟨k,he⟩ (mix (k+1) x y) (mix k x y) := mix_off ⟨k,he⟩ x y
      simp only [layer, if_pos ho]
      simp [mix]
    · intro z _ hne
      by_cases ho : Off ⟨k,he⟩ (mix (k+1) x y) z
      · have ht : ¬ Tail k z x := fun ht => hne (forced ⟨k,he⟩ ho ht)
        rw [support M L r h k z x ht, mul_zero]
      · simp [layer, ho]
    · simp

theorem circuit_entry (L h : ℕ) (hm : 0 < M) (x y : Fin (M^r)) :
    circuit L h hm y x = weight L h (input hm x) (output hm y) r := by
  have e : mix r (input hm x) (output hm y) = output hm y := by
    funext t
    simp [mix, t.isLt]
  simpa only [e, circuit] using
    unique_path L h (input hm x) (output hm y) r le_rfl

/-- Remaining scalar bridge. Regroup Words.pairs by row, apply full_cis
    and entry to each diagonal digit, use cis_add and scale M ^ r. -/
def WeightSpec (M L r : ℕ) (hm : 0 < M) : Prop :=
  ∀ (x y : Fin (M^r)) (b : Bool),
    weight L (if b then r else 0) (input hm x) (output hm y) r =
      scale (M^r) * cis (Φ M L r x y + (if b then R M L r x y else 0))

theorem factor_of_weight (hm : 0 < M) (hw : WeightSpec M L r hm) :
    circuit (r := r) L 0 hm = V (Φ M L r) := by
  apply Matrix.ext
  intro y x
  rw [circuit_entry]
  simpa [V] using hw x y false

theorem full_of_weight [NeZero (M^r)] (hl : 2 ≤ L) (hs : M = L^2)
    (hr : 0 < r) (hm : 0 < M) (hw : WeightSpec M L r hm) :
    circuit (r := r) L r hm = S (M^r) := by
  apply Matrix.ext
  intro y x
  rw [circuit_entry, eq14 hl hs hr x y]
  have he : weight L r (input hm x) (output hm y) r =
      scale (M^r) * cis (Φ M L r x y + R M L r x y) := hw x y true
  rw [he, cis_add]
  unfold V
  ring

/-- Prove by summing a single coordinate fibre, or by reindexing a
    tensor product and using fourier_ok, OK.tensor and dress_ok. -/
def LocalOK (M L r : ℕ) : Prop :=
  ∀ (i : Fin r) (b : Bool), OK (layer (M := M) L b i)

theorem run_ok (h k : ℕ) (hu : LocalOK M L r) :
    OK (run M L r h k) := by
  induction k with
  | zero => exact identity_ok
  | succ k ih =>
    rw [run]
    split
    · exact (hu _ _).mul ih
    · exact ih

/-- Generic relabelling. Only output surjectivity and input injectivity
    (with a bijective output) are needed for left unitarity. -/
lemma relabel_ok {D E : Type} [Fintype D] [Fintype E] [DecidableEq D]
    [DecidableEq E] {U : Gate D} (hu : OK U) (a c : E → D)
    (ha : Function.Bijective a) (hc : Function.Injective c) :
    OK (fun y x => U (a y) (c x) : Gate E) := by
  apply Matrix.ext
  intro i j
  have he := congrArg (fun A : Gate D => A (c i) (c j)) hu
  change (Uᴴ * U) (c i) (c j) = (1 : Gate D) (c i) (c j) at he
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    hc.eq_iff] at he ⊢
  rw [← he]
  exact Equiv.sum_comp (Equiv.ofBijective a ha)
    (fun t => star (U t (c i)) * U t (c j))

def Labels (M r : ℕ) (hm : 0 < M) : Prop :=
  Function.Bijective (output (r := r) hm) ∧ Function.Injective (input (r := r) hm)

theorem retained_ok_of_bridges (hm : 0 < M) (hw : WeightSpec M L r hm)
    (hu : LocalOK M L r) (he : Labels M r hm) : OK (V (Φ M L r)) := by
  rw [← factor_of_weight hm hw]
  exact relabel_ok (run_ok 0 r hu) _ _ he.1 he.2

lemma label_proof (hm : 0 < M) (r : ℕ) : Labels M r hm := by
  have inj : Function.Injective (output (r := r) hm) := by
    intro x y h
    apply Fin.ext
    calc
      x.val = ∑ j ∈ range r, M^j * digit M x.val j := (reconstruct x.isLt).symm
      _ = ∑ j ∈ range r, M^j * digit M y.val j := by
        apply sum_congr rfl
        intro j hj
        exact congrArg (fun a : Fin M => M^j * a.val) (congrFun h ⟨j,mem_range.mp hj⟩)
      _ = y.val := reconstruct y.isLt
  constructor
  · exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inj, by simp [Wire, Fintype.card_fun]⟩
  · intro x y h
    apply inj
    funext i
    have e := congrArg Fin.val (congrFun h ⟨r-1-i.val, by omega⟩)
    change digit M x.val (r-1-(r-1-i.val)) = digit M y.val (r-1-(r-1-i.val)) at e
    rw [show r-1-(r-1-i.val) = i.val by omega] at e
    exact Fin.ext e

def replaceAt (i : Fin r) (x : Wire M r) (a : Fin M) : Wire M r :=
  fun t => if t = i then a else x t

lemma local_proof (hm : 2 ≤ M) (L r : ℕ) : LocalOK M L r := by
  intro i b
  apply Matrix.ext
  intro x y
  rw [Matrix.mul_apply]
  by_cases h : Off i x y
  · let f := replaceAt i x
    have hf : Function.Injective f := by
      intro a c e
      simpa [f, replaceAt] using congrFun e i
    have he : (x = y) ↔ x i = y i := by
      refine ⟨fun e => congrFun e i, fun e => ?_⟩
      funext t
      by_cases ht : t = i
      · subst t; exact e
      · exact h t ht
    have eq := congrArg (fun U : Mat M => U (x i) (y i)) (fourier_ok hm)
    change ((S M)ᴴ * S M) (x i) (y i) = (1 : Mat M) (x i) (y i) at eq
    rw [← sum_subset (f := fun z => (layer (M := M) L b i)ᴴ x z * layer L b i z y)
      (subset_univ (univ.image f)) (by
      intro z _ hz
      have hn : ¬ Off i z x := by
        intro ho
        apply hz
        refine mem_image.mpr ⟨z i, mem_univ _, ?_⟩
        funext t
        by_cases ht : t = i
        · simp [f, replaceAt, ht]
        · simp [f, replaceAt, ht, ho t ht]
      simp [Matrix.conjTranspose_apply, layer, hn])]
    rw [sum_image hf.injOn, Matrix.one_apply]; simp only [he]
    rw [Matrix.mul_apply, Matrix.one_apply] at eq
    rw [← eq]
    apply sum_congr rfl
    intro a _
    have hx : Off i (f a) x := by
      intro t ht
      simp [f, replaceAt, ht]
    have hy : Off i (f a) y := fun t ht => (hx t ht).trans (h t ht)
    have ha : f a i = a := by simp [f, replaceAt]
    simp only [Matrix.conjTranspose_apply, layer, if_pos hx, if_pos hy, ha, star_mul]
    have hc : phaseAt L b i (f a) * star (phaseAt L b i (f a)) = 1 := cis_cancel _
    linear_combination (star (S M a (x i)) * S M a (y i)) * hc
  · have hne : x ≠ y := by
      intro e
      exact h (fun t _ => congrFun e t)
    rw [Matrix.one_apply, if_neg hne]
    apply sum_eq_zero
    intro z _
    by_cases hx : Off i z x
    · have hy : ¬ Off i z y := fun hy => h (fun t ht => (hx t ht).symm.trans (hy t ht))
      simp [layer, hy]
    · simp [Matrix.conjTranspose_apply, layer, hx]

theorem unitary_of_weight (hm : 0 < M) (hm2 : 2 ≤ M) (hw : WeightSpec M L r hm) :
    OK (V (Φ M L r)) :=
  retained_ok_of_bridges hm hw (local_proof hm2 L r) (label_proof hm r)

def rawRow (L : ℕ) (b : Bool) (x y : Fin (M^r)) (i : ℕ) : ℝ :=
  ∑ j ∈ range r,
    (kept M L i j (digit M y.val i) (digit M x.val (r-1-j)) +
    if b then restored M L i j (digit M y.val i) (digit M x.val (r-1-j)) else 0)

lemma row_split (hm : 0 < M) (L : ℕ) (b : Bool) (x y : Fin (M^r)) (i : Fin r) :
    rawRow L b x y i.val =
      diagTurns L b i (mix (i.val+1) (input hm x) (output hm y)) +
      ((digit M y.val i.val : ℝ) * digit M x.val (r-1-i.val) / M) := by
  let a : ℝ := (digit M y.val i.val : ℝ) * digit M x.val (r-1-i.val) / M
  have ha : a = ∑ j ∈ range r, if j = i.val then a else 0 := by
    simp [i.isLt]
  change _ = _ + a
  rw [ha, rawRow, diagTurns, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have h : j < r := mem_range.mp hj
  by_cases ht : i.val < j
  · have hne : j ≠ i.val := (Nat.ne_of_lt ht).symm
    have hn : ¬ j < i.val + 1 := by omega
    simp [ht, hne, readWord, h, mix, hn, input, output]
  · by_cases he : j = i.val
    · subst j
      simp [kept, restored, a]
    · simp [ht, he, kept, restored, show j ≠ i.val+1 by omega,
        show ¬ i.val+2 ≤ j by omega]

lemma letter (hm : 2 ≤ M) (u v : Fin M) :
    S M v u = scale M * cis (2 * Real.pi * ((v.val : ℝ) * u.val / M)) := by
  letI : NeZero M := ⟨by omega⟩
  change scale M * F M v u = _
  rw [entry hm, ← full_cis hm u v]
  unfold full
  have e : 2 * Real.pi / M * (u.val * (v.val : ℝ)) =
      2 * Real.pi * ((v.val : ℝ) * u.val / M) := by ring
  rw [e]

lemma weight_sum (hm : 0 < M) (hm2 : 2 ≤ M) (L : ℕ) (b : Bool)
    (x y : Fin (M^r)) (k : ℕ) (hk : k ≤ r) :
    weight L (if b then r else 0) (input hm x) (output hm y) k =
      scale M ^ k * cis (2 * Real.pi * ∑ j ∈ range k, rawRow L b x y j) := by
  induction k with
  | zero => simp [weight, cis]
  | succ k ih =>
    have h : k < r := hk
    have hb : decide (k < (if b then r else 0)) = b := by cases b <;> simp [h]
    have he : rawRow L b x y k =
        diagTurns L b ⟨k,h⟩ (mix (k+1) (input hm x) (output hm y)) +
        (((output hm y ⟨k,h⟩).val : ℝ) * (input hm x ⟨k,h⟩).val / M) :=
      row_split hm L b x y ⟨k,h⟩
    rw [weight, dif_pos h, hb, ih (by omega), sum_range_succ, he, letter hm2, pow_succ]
    unfold phaseAt
    simp only [mul_add, cis_add]
    ring

lemma scale_pow (M r : ℕ) : scale M ^ r = scale (M^r) := by
  have h : Real.sqrt ((M : ℝ)^r) = Real.sqrt M ^ r := by
    induction r with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  unfold scale
  rw [Nat.cast_pow, h, Complex.ofReal_pow, inv_pow]

theorem weight_proof (hm : 0 < M) (hm2 : 2 ≤ M) (L r : ℕ) : WeightSpec M L r hm := by
  intro x y b
  rw [weight_sum hm hm2 L b x y r le_rfl, scale_pow]
  cases b <;> simp [rawRow, Φ, R, pairs, sum_add_distrib, mul_add]

theorem square_word_gates [NeZero (M^r)] (hl : 2 ≤ L) (hs : M = L^2)
    (hr : 0 < r) (hm : 0 < M) :
    circuit (r := r) L 0 hm = V (Φ M L r) ∧
    circuit (r := r) L r hm = S (M^r) ∧ OK (V (Φ M L r)) := by
  have hm2 : 2 ≤ M := by rw [hs]; exact Nat.one_lt_pow (by decide) hl
  have hw := weight_proof hm hm2 L r
  exact ⟨factor_of_weight hm hw, full_of_weight hl hs hr hm hw,
    unitary_of_weight hm hm2 hw⟩

theorem average_self [NeZero (M^r)] (hl : 2 ≤ L) (hs : M = L^2)
    (hr : 0 < r) (hu : OK (V (Φ M L r))) :
    (fun y x => average (Φ M L r) (R M L r) (V (Φ M L r)) x y :
      Mat (M^r)) = S (M^r) := by
  rw [word_IV_2 hl hs hr, show (V (Φ M L r))ᴴ * V (Φ M L r) = 1 from hu]
  have hn : ((M^r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [Matrix.trace_one, Fintype.card_fin, div_self hn, one_smul]

end Ratioque.GearboxGauss.ShiftAverage.WordGates
