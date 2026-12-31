import ScaleSplit
open MeasureTheory Set PartnerBand TypeTwo
noncomputable section
namespace FreqGate

def power (S : Set ℝ) (A : ℝ → ℂ) := ∫ t in S, ‖A t‖^2

theorem reduce (S : Set ℝ) (ms : MeasurableSet S) (A B : ℝ → ℂ) (R : ℝ)
    (ia : IntegrableOn (fun t => ‖A t * B t‖^2) S)
    (ib : IntegrableOn (fun t => ‖B t‖^2) S)
    (small : ∀ t ∈ S, R^10*‖A t‖ ≤ 1) :
    R^20 * power S (fun t => A t * B t) ≤ power S B := by
  unfold power
  rw [← integral_const_mul]
  apply setIntegral_mono_on (ia.const_mul _) ib ms
  intro t ht
  rw [norm_mul,show R^20 * (‖A t‖*‖B t‖)^2 = (R^10*‖A t‖*‖B t‖)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (small t ht)) 2

theorem threshold (R M H : ℝ) (h : 0 < H) :
    (∀ y : ℝ, 1 ≤ y*H → 1+y*M ≤ 2*(y*H)*R^11) ↔ M ≤ H*(2*R^11-1) := by
  constructor
  · intro b
    have k := b (1/H) (by rw [one_div,inv_mul_cancel₀ h.ne'])
    rw [one_div,inv_mul_cancel₀ h.ne',← div_eq_inv_mul] at k
    have z := (div_le_iff₀ h).mp (show M/H ≤ 2*R^11-1 by linarith)
    linarith
  · intro b y u
    have p : 0 ≤ y := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left b p]

theorem low (R M H C y E : ℝ) (hr : 1 ≤ R) (h : 0 < H) (c : 0 ≤ C)
    (u : 1 ≤ y*H) (m : M ≤ H*(2*R^11-1))
    (e : R^20*E ≤ C*(1+y*M)) : R^9*E ≤ 2*C*(y*H) := by
  apply le_of_mul_le_mul_left _ (show 0 < R^11 by positivity)
  calc
    _ = R^20*E := by ring
    _ ≤ C*(1+y*M) := e
    _ ≤ C*(2*(y*H)*R^11) := mul_le_mul_of_nonneg_left ((threshold R M H h).mpr m y u) c
    _ = _ := by ring

theorem high (R H C y E : ℝ) (hr : 1 ≤ R) (c : 0 ≤ C)
    (p : 0 ≤ y) (h : R^9 ≤ H) (u : R^9 ≤ y*H)
    (e : E ≤ C*(1+y)) : R^9*E ≤ 2*C*(y*H) := by
  calc
    _ ≤ R^9*(C*(1+y)) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = C*(R^9+y*R^9) := by ring
    _ ≤ C*(y*H+y*H) := mul_le_mul_of_nonneg_left (add_le_add u (mul_le_mul_of_nonneg_left h p)) c
    _ = _ := by ring

theorem gate (S : Set ℝ) (ms : MeasurableSet S) (A B : ℝ → ℂ)
    (R M H C y : ℝ) (hr : 1 ≤ R) (h : R^9 ≤ H) (c : 0 ≤ C)
    (u : 1 ≤ y*H) (m : M ≤ H*(2*R^11-1))
    (large : R^9 ≤ y*H → power S (fun t => A t * B t) ≤ C*(1+y))
    (short : y*H < R^9 → power S B ≤ C*(1+y*M))
    (ia : IntegrableOn (fun t => ‖A t * B t‖^2) S)
    (ib : IntegrableOn (fun t => ‖B t‖^2) S)
    (small : y*H < R^9 → ∀ t ∈ S, R^10*‖A t‖ ≤ 1) :
    R^9 * power S (fun t => A t * B t) ≤ 2*C*(y*H) := by
  have hp : 0 < H := lt_of_lt_of_le (by positivity) h
  rcases le_or_gt (R^9) (y*H) with k|k
  · exact high R H C y _ hr c (by nlinarith) h k (large k)
  · exact low R M H C y _ hr hp c u m ((reduce S ms A B R ia ib (small k)).trans (short k))

theorem direct (R H : ℝ) (hr : 1 ≤ R) (h : 0 < H) :
    (∀ y : ℝ, 1 ≤ y*H → R^9*(1+y) ≤ 2*(y*H)) ↔ R^9*(H+1) ≤ 2*H := by
  constructor
  · intro b
    have k := b (1/H) (by rw [one_div,inv_mul_cancel₀ h.ne'])
    field_simp at k
    linarith
  · intro b y u
    have p : 0 ≤ y := by nlinarith
    calc
      _ ≤ R^9*(y*H+y) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = y*(R^9*(H+1)) := by ring
      _ ≤ y*(2*H) := mul_le_mul_of_nonneg_left b p
      _ = _ := by ring

theorem eitherBound (R M H : ℝ) (hr : 1 ≤ R) (h : 0 < H) :
    (∀ y : ℝ, 1 ≤ y*H → R^9*(1+y) ≤ 2*(y*H) ∨ 1+y*M ≤ 2*(y*H)*R^11) ↔
    R^9*(H+1) ≤ 2*H ∨ M ≤ H*(2*R^11-1) := by
  constructor
  · intro k
    rcases k (1/H) (by rw [one_div,inv_mul_cancel₀ h.ne']) with a|a
    · left
      field_simp at a
      linarith
    · right
      field_simp at a
      linarith
  · rintro (a|a) y u
    · exact Or.inl ((direct R H hr h).mpr a y u)
    · exact Or.inr ((threshold R M H h).mpr a y u)

theorem frequency (R X H T : ℝ) (hr : 1 ≤ R) (x : 0 < X) (h : 0 < H)
    (k : T/X*H < R^9) : T ≤ X*R^30/H := by
  rw [le_div_iff₀ h]
  rw [div_mul_eq_mul_div,div_lt_iff₀ x] at k
  exact k.le.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide : 9 ≤ 30)) x.le)

def first (swap odd : Bool) (U a b l r : ℕ) (t : ℝ) :=
  poly (ScaleSplit.clip (if swap then partner U else tailMu U) l r) odd t a b

theorem smallFirst (U N J a b l r : ℕ) (L V R X H : ℝ)
    (hv : 0 ≤ V) (hl : 1 ≤ L) (hr : 1 ≤ R)
    (hj : (J:ℝ) ≤ L) (hf : 1+Real.log (N/(U+1) : ℕ) ≤ L)
    (cap : N ≤ 2^J*U) (src : ∀ t : ℝ, |t| ≤ X*R^30/H → Source U N t V)
    (hb : b ≤ N) (save : R^10*(2*L^2*V) ≤ 1)
    (swap odd : Bool) (t : ℝ) (ht : |t| ≤ X*R^30/H) :
    R^10*‖first swap odd U a b l r t‖ ≤ 1 := by
  have e := ScaleSplit.inheritBand U N J L V _ hv hl hj hf cap src odd t ht a b l r hb
  apply le_trans _ save
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cases swap
  · exact e.1
  · exact e.2

theorem uniform (S : Set ℝ) (ms : MeasurableSet S) (A B : ℝ → ℂ)
    (R M X H T C : ℝ) (hr : 1 ≤ R) (x : 0 < X) (h : R^9 ≤ H) (c : 0 ≤ C)
    (u : 1 ≤ T/X*H) (m : R^9*(H+1) ≤ 2*H ∨ M ≤ H*(2*R^11-1))
    (large : power S (fun t => A t * B t) ≤ C*(1+T/X))
    (short : T/X*H < R^9 → power S B ≤ C*(1+T/X*M))
    (ia : IntegrableOn (fun t => ‖A t * B t‖^2) S)
    (ib : IntegrableOn (fun t => ‖B t‖^2) S)
    (limit : ∀ t ∈ S, |t| ≤ T)
    (small : ∀ t : ℝ, |t| ≤ X*R^30/H → R^10*‖A t‖ ≤ 1) :
    R^9 * power S (fun t => A t * B t) ≤ 2*C*(T/X*H) := by
  have hp : 0 < H := lt_of_lt_of_le (by positivity) h
  rcases m with d|d
  · calc
      _ ≤ R^9*(C*(1+T/X)) := mul_le_mul_of_nonneg_left large (by positivity)
      _ = C*(R^9*(1+T/X)) := by ring
      _ ≤ C*(2*(T/X*H)) := mul_le_mul_of_nonneg_left ((direct R H hr hp).mpr d _ u) c
      _ = _ := by ring
  · exact gate S ms A B R M H C _ hr h c u d (fun _ => large) short ia ib
      (fun k t ht => small t ((limit t ht).trans (frequency R X H T hr x hp k)))

theorem gap (R M H : ℝ) (hr : 2 ≤ R) (h : 0 < H) (m : 2*H*R^11 ≤ M) :
    2*(1/H*H) < R^9*(1+1/H) ∧ 2*(1/H*H)*R^11 < 1+1/H*M := by
  rw [one_div,inv_mul_cancel₀ h.ne',← div_eq_inv_mul]
  constructor
  · have p : (2:ℝ) < R^9 := lt_of_lt_of_le (by norm_num : (2:ℝ) < 2^9)
      (pow_le_pow_left₀ (by norm_num) hr 9)
    nlinarith [show 0 < H⁻¹ by positivity]
  · have e : 2*R^11 ≤ M/H := (le_div_iff₀ h).mpr (by linarith)
    linarith

theorem allScales (R H X : ℝ) (hr : 1 ≤ R) (h : 0 < H)
    (cap : Real.sqrt X ≤ H*R^11) (M : ℝ) (m : M ≤ Real.sqrt X) :
    ∀ y : ℝ, 1 ≤ y*H → 1+y*M ≤ 2*(y*H)*R^11 := by
  apply (threshold R M H h).mpr
  exact (m.trans cap).trans (mul_le_mul_of_nonneg_left
    (by linarith [one_le_pow₀ hr (n := 11)]) h.le)

theorem lengths (n L : ℝ) (hl : 2 ≤ L) (size : 64*L^24 ≤ Real.sqrt n) :
    let b := ⌊Real.sqrt n/(4*L^8)⌋₊
    let h := ⌊Real.sqrt n/(32*L^24)⌋₊
    4*(b:ℝ)*L^8 ≤ Real.sqrt n ∧ 4*(h:ℝ)*L^16 ≤ b ∧
    Real.sqrt n ≤ 64*(h:ℝ)*L^24 ∧ 0 < h := by
  let b := ⌊Real.sqrt n/(4*L^8)⌋₊
  let h := ⌊Real.sqrt n/(32*L^24)⌋₊
  have bl : (b:ℝ) ≤ Real.sqrt n/(4*L^8) := Nat.floor_le (by positivity)
  have bu : Real.sqrt n/(4*L^8) < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have dl : (h:ℝ) ≤ Real.sqrt n/(32*L^24) := Nat.floor_le (by positivity)
  have du : Real.sqrt n/(32*L^24) < (h:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at bl dl
  rw [div_lt_iff₀ (by positivity)] at bu du
  have e : L^8 ≤ L^24 := pow_le_pow_right₀ (by linarith) (by decide)
  have f : Real.sqrt n ≤ 64*(h:ℝ)*L^24 := by linarith
  refine ⟨by change 4*(b:ℝ)*_ ≤ _; linarith,?_,f,?_⟩
  · change 4*(h:ℝ)*_ ≤ (b:ℝ)
    apply le_of_mul_le_mul_right _ (show 0 < L^8 by positivity)
    linarith
  · change 0 < h
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero] at f
    linarith [show 0 < L^24 by positivity]

theorem three (n L R H : ℝ) (hl : 2 ≤ L) (hr : L^3 ≤ R) (h : 0 < H)
    (base : Real.sqrt n ≤ 64*H*L^24) (X : ℝ) (x : X ≤ 2*n) :
    ∀ M : ℝ, M ≤ Real.sqrt X → ∀ y : ℝ, 1 ≤ y*H → 1+y*M ≤ 2*(y*H)*R^11 := by
  have a : 1 ≤ R := by linarith [one_le_pow₀ (show 1 ≤ L by linarith) (n := 3)]
  have z : Real.sqrt X ≤ 2*Real.sqrt n := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [show n ≤ (Real.sqrt n)^2 by by_cases hn : 0 ≤ n; exact (Real.sq_sqrt hn).ge; exact (le_of_not_ge hn).trans (sq_nonneg _),sq_nonneg (Real.sqrt n)]⟩
  have e : 128*L^24 ≤ R^11 := by
    calc
      _ ≤ L^9*L^24 := mul_le_mul_of_nonneg_right
        (le_trans (by norm_num : (128:ℝ) ≤ 2^9) (pow_le_pow_left₀ (by norm_num) hl 9)) (by positivity)
      _ = (L^3)^11 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hr 11
  exact allScales R H X a h (by linarith [mul_le_mul_of_nonneg_left e h.le])

theorem projectBand (S : Set ℝ) (ms : MeasurableSet S) (A B : ℝ → ℂ)
    (n L R M X H T C : ℝ) (hl : 2 ≤ L) (hr : L^3 ≤ R)
    (x : 0 < X) (xx : X ≤ 2*n) (h : R^9 ≤ H) (c : 0 ≤ C)
    (base : Real.sqrt n ≤ 64*H*L^24) (u : 1 ≤ T/X*H) (m : M ≤ Real.sqrt X)
    (large : power S (fun t => A t * B t) ≤ C*(1+T/X))
    (short : T/X*H < R^9 → power S B ≤ C*(1+T/X*M))
    (ia : IntegrableOn (fun t => ‖A t * B t‖^2) S)
    (ib : IntegrableOn (fun t => ‖B t‖^2) S)
    (limit : ∀ t ∈ S, |t| ≤ T)
    (small : ∀ t : ℝ, |t| ≤ X*R^30/H → R^10*‖A t‖ ≤ 1) :
    R^9 * power S (fun t => A t * B t) ≤ 2*C*(T/X*H) := by
  have a : 1 ≤ R := (one_le_pow₀ (show 1 ≤ L by linarith) (n := 3)).trans hr
  have hp : 0 < H := lt_of_lt_of_le (by positivity) h
  have bound := (threshold R M H hp).mp (three n L R H hl hr hp base X xx M m)
  exact uniform S ms A B R M X H T C a x h c u (Or.inr bound) large short ia ib limit small

end FreqGate
#print axioms FreqGate.projectBand
#print axioms FreqGate.lengths
#print axioms FreqGate.three
#print axioms FreqGate.gap
#print axioms FreqGate.allScales
#print axioms FreqGate.direct
#print axioms FreqGate.eitherBound
#print axioms FreqGate.frequency
#print axioms FreqGate.smallFirst
#print axioms FreqGate.uniform
#print axioms FreqGate.reduce
#print axioms FreqGate.threshold
#print axioms FreqGate.low
#print axioms FreqGate.high
#print axioms FreqGate.gate
