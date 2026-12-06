module

public import PanelPackedLane
public import PanelMomentError

/-! Merge compact representations of both centres' 46 moments. -/

@[expose] public section

open scoped BigOperators Nat

namespace FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

def PhaseRow.lane (row : PhaseRow) (lane : Fin 5) : ℕ :=
  match lane.val with
  | 0 => 1
  | 1 => row.directRe
  | 2 => row.directIm
  | 3 => row.reflectedRe
  | _ => row.reflectedIm

def phaseLane (r i : Bool) : Fin 5 :=
  if r then (if i then 4 else 3) else if i then 2 else 1

theorem PhaseRow.lane_phase (row : PhaseRow) (r i : Bool) :
    row.lane (phaseLane r i) = row.numerator r i := by cases r <;> cases i <;> rfl

theorem PhaseRow.Valid.lane_small {row : PhaseRow} {n : ℕ} (h : row.Valid n) (j : Fin 5) :
    row.lane j ≤ 4 * dyadic := by
  fin_cases j
  · change 1 ≤ 4 * dyadic
    decide
  · exact Nat.le_of_ble_eq_true h.directRe_small
  · exact Nat.le_of_ble_eq_true h.directIm_small
  · exact Nat.le_of_ble_eq_true h.reflectedRe_small
  · exact Nat.le_of_ble_eq_true h.reflectedIm_small

structure Packed where
  encoded : Fin 5 → ℕ

def Packed.ofFive (p0 p1 p2 p3 p4 : ℕ) : Packed :=
  ⟨fun j => match j.val with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => p4⟩

def Packed.row (a : PhaseRow) : Packed :=
  let g := geometric (radix * a.ell) 46
  Packed.ofFive g (a.directRe*g) (a.directIm*g) (a.reflectedRe*g) (a.reflectedIm*g)

def Packed.add (p q : Packed) : Packed := ⟨fun j => p.encoded j + q.encoded j⟩

private theorem Packed.row_eq (row : PhaseRow) (j : Fin 5) :
    (Packed.row row).encoded j = row.lane j * geometric (radix*row.ell) 46 := by
  fin_cases j <;> simp [Packed.row, Packed.ofFive, PhaseRow.lane]

def laneCap (k : ℕ) : ℕ := 4*dyadic * (6*dyadic)^k

theorem lane_bound {m k : ℕ} (hm : m ≤ 691008) (hk : k < 46) : m * laneCap k < radix := by
  calc
    _ ≤ 691008 * laneCap 45 := by
      unfold laneCap
      gcongr
      · exact show 0 < 6*dyadic by decide
      · omega
    _ < _ := by decide

noncomputable def fromLanes (f : Fin 5 → ℕ → ℕ) (r i : Bool) (k : ℕ) : ℝ :=
  ((f (phaseLane r i) k : ℝ) - (2 : ℝ) * dyadic * (f 0 k : ℝ)) /
    ((dyadic : ℝ)^(k+1) * (k ! : ℝ))

noncomputable def Packed.midpoint (p : Packed) (r i : Bool) (k : ℕ) : ℝ :=
  fromLanes (fun j => digit radix (p.encoded j)) r i k

noncomputable def realMoment (a b : ℕ) (r i : Bool) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico a b, realMomentTerm n r i k

def Packed.Cert (a b : ℕ) (p : Packed) : Prop :=
  ∃ f : Fin 5 → ℕ → ℕ,
    (∀ j, encode radix (f j) 46 = p.encoded j) ∧
    (∀ j k, k < 46 → f j k ≤ (b-a)*laneCap k) ∧
    (∀ r i k, k < 46 →
      |realMoment a b r i k - fromLanes f r i k| ≤ ((b-a : ℕ) : ℝ) * componentErr)

theorem Packed.cert_row {n : ℕ} {row : PhaseRow} (h : row.Valid n)
    (hn : Nat.ble 1 n) (hN : Nat.ble n 691008) :
    (Packed.row row).Cert n (n+1) := by
  let f : Fin 5 → ℕ → ℕ := fun j k => row.lane j * row.ell^k
  refine ⟨f, ?_, ?_, ?_⟩
  · intro j
    rw [Packed.row_eq]
    exact encode_powers _ _ _ _
  · intro j k _
    simp only [Nat.add_sub_cancel_left, one_mul, laneCap, f]
    exact Nat.mul_le_mul (h.lane_small j)
      (Nat.pow_le_pow_left (Nat.le_of_ble_eq_true h.ell_small) k)
  · intro r i k hk
    have hEr := h.term_error (Nat.le_of_ble_eq_true hn) (Nat.le_of_ble_eq_true hN) hk r i
    have hQ : (dyadic : ℝ) ≠ 0 := dyadic_pos.ne'
    have hrow : fromLanes f r i k =
        ((row.numerator r i : ℝ) / dyadic - 2) * ((row.ell : ℝ) / dyadic)^k / (k ! : ℝ) := by
      rw [fromLanes]
      have hz : row.lane 0 = 1 := rfl
      simp only [f, PhaseRow.lane_phase, hz, one_mul, Nat.cast_mul, Nat.cast_pow,
        div_pow, pow_succ]
      have hQk : (dyadic : ℝ)^k ≠ 0 := pow_ne_zero _ hQ
      have hf : (k ! : ℝ) ≠ 0 := by positivity
      field_simp
    simpa only [realMoment, Nat.Ico_succ_singleton, Finset.sum_singleton,
      Nat.add_sub_cancel_left, Nat.cast_one, one_mul, hrow] using hEr

theorem Packed.cert_add {a m b : ℕ} {p q : Packed}
    (ha : Nat.ble a m) (hb : Nat.ble m b)
    (hp : p.Cert a m) (hq : q.Cert m b) : (p.add q).Cert a b := by
  obtain ⟨f, hf, bf, ef⟩ := hp
  obtain ⟨g, hg, bg, eg⟩ := hq
  have hab : (m-a) + (b-m) = b-a := by
    have := Nat.le_of_ble_eq_true ha
    have := Nat.le_of_ble_eq_true hb
    omega
  refine ⟨fun j k => f j k + g j k, ?_, ?_, ?_⟩
  · intro j
    rw [encode_add, hf, hg]
    rfl
  · intro j k hk
    have hs := Nat.add_le_add (bf j k hk) (bg j k hk)
    rwa [← Nat.add_mul, hab] at hs
  · intro r i k hk
    have hs := Finset.sum_Ico_consecutive (fun n => realMomentTerm n r i k)
      (Nat.le_of_ble_eq_true ha) (Nat.le_of_ble_eq_true hb)
    change realMoment a m r i k + realMoment m b r i k = realMoment a b r i k at hs
    have hL : fromLanes (fun j k => f j k + g j k) r i k =
        fromLanes f r i k + fromLanes g r i k := by
      simp only [fromLanes, Nat.cast_add]
      ring
    rw [← hs, hL, show realMoment a m r i k + realMoment m b r i k -
        (fromLanes f r i k + fromLanes g r i k) =
        (realMoment a m r i k - fromLanes f r i k) +
        (realMoment m b r i k - fromLanes g r i k) by ring]
    refine (abs_add_le _ _).trans ((add_le_add (ef r i k hk) (eg r i k hk)).trans_eq ?_)
    rw [← add_mul, ← Nat.cast_add, hab]

theorem Packed.cert_cast {a b : ℕ} {p q : Packed} (h : p = q) (c : p.Cert a b) :
    q.Cert a b := h ▸ c

theorem Packed.eq_five {p q : Packed}
    (h0 : p.encoded 0 = q.encoded 0) (h1 : p.encoded 1 = q.encoded 1)
    (h2 : p.encoded 2 = q.encoded 2) (h3 : p.encoded 3 = q.encoded 3)
    (h4 : p.encoded 4 = q.encoded 4) : p = q := by
  cases p with
  | mk p =>
    cases q with
    | mk q =>
      congr
      funext j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4

theorem Packed.Cert.bound {a b : ℕ} {p : Packed} (h : p.Cert a b)
    (hlen : b-a ≤ 691008) (r i : Bool) (k : ℕ) (hk : k < 46) :
    |realMoment a b r i k - p.midpoint r i k| ≤ ((b-a : ℕ) : ℝ) * componentErr := by
  obtain ⟨f, hf, bf, ef⟩ := h
  have hd (j : Fin 5) : digit radix (p.encoded j) k = f j k := by
    rw [← hf]
    exact digit_encode radix_pos hk (fun l hl => (bf j l hl).trans_lt (lane_bound hlen hl))
  simpa only [Packed.midpoint, fromLanes, hd] using ef r i k hk

end FVLT.PhaseAwarePanels.FirstPanel.SharedShorts
