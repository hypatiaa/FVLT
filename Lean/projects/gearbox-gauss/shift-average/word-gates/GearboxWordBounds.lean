import GearboxWordGates

/- Candidate only, not kernel checked. Prop definitions are explicit work items. -/
noncomputable section
namespace Ratioque.GearboxGauss.ShiftAverage.WordGates
open Finset Words

variable {M L r : ℕ}

/-- n is the number of later words. n=0 contributes no diagonal. -/
def rowMax (M L n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ((M : ℝ)-1) * L / (M : ℝ)^2 - ((M : ℝ)-1) / (M : ℝ)^(n+1)

def B (M L r : ℕ) : ℝ :=
  ((r : ℝ)-1) * ((M : ℝ)-1) * ((L : ℝ)-1) / (M : ℝ)^2 +
    ∑ k ∈ range (r-2),
      ((r : ℝ)-(k+2 : ℕ)) * ((M : ℝ)-1)^2 / (M : ℝ)^(k+3)

def closed (M L r : ℕ) : ℝ :=
  ((r : ℝ)-1) * ((M : ℝ)-1) * L / (M : ℝ)^2 -
    1 / (M : ℝ) + 1 / (M : ℝ)^r

/-- Antidifference of the weighted far tail. -/
def pot (M r d : ℕ) : ℝ :=
  (((r : ℝ)-d) * ((M : ℝ)-1) - 1) / (M : ℝ)^d

lemma pot_step (hm : 0 < M) (r d : ℕ) :
    pot M r d - pot M r (d+1) =
      ((r : ℝ)-d) * ((M : ℝ)-1)^2 / (M : ℝ)^(d+1) := by
  unfold pot
  rw [pow_succ]
  push_cast
  field_simp
  <;> ring

theorem B_closed (hm : 0 < M) (L : ℕ) (hr : 1 ≤ r) :
    B M L r = closed M L r := by
  by_cases e : r = 1
  · subst r
    simp [B, closed]
  have htail :
      (∑ k ∈ range (r-2),
        ((r : ℝ)-(k+2 : ℕ)) * ((M : ℝ)-1)^2 / (M : ℝ)^(k+3)) =
          pot M r 2 - pot M r r := by
    calc
      _ = ∑ k ∈ range (r-2), (pot M r (k+2) - pot M r (k+1+2)) := by
        apply sum_congr rfl
        intro k _
        exact (pot_step hm r (k+2)).symm
      _ = _ := by
        rw [sum_range_sub' (fun k => pot M r (k+2))]
        rw [show r-2+2 = r by omega]
  rw [B, htail]
  unfold pot closed
  push_cast
  field_simp
  <;> ring

theorem B_lt (hl : 2 ≤ L) (hs : M = L^2) (hr : 2 ≤ r) :
    B M L r < ((r : ℝ)-1) / L := by
  have hm : 0 < M := by rw [hs]; positivity
  have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  have hp : (M : ℝ) ≤ (M : ℝ)^r := by
    simpa using (pow_le_pow_right₀ hm1 (show 1 ≤ r by omega))
  have he : 1 / (M : ℝ)^r ≤ 1 / (M : ℝ) :=
    one_div_le_one_div_of_le (by positivity) hp
  rw [B_closed hm L (by omega)]
  unfold closed
  have hmain : ((r : ℝ)-1) * ((M : ℝ)-1) * L / (M : ℝ)^2 < ((r : ℝ)-1) / L := by
    rw [hs]
    push_cast
    have hd : 0 < (r : ℝ)-1 := sub_pos.mpr hr1
    field_simp
    <;> nlinarith [mul_pos hd (show (0 : ℝ) < L by positivity)]
  linarith

def turns (M L r : ℕ) (x y : Fin (M^r)) : ℝ :=
  pairs M r (restored M L) x y

/-- Raw turns, before quotienting by integers. -/
def MaxSpec (M L r : ℕ) : Prop :=
  IsGreatest {t : ℝ | ∃ x y : Fin (M^r), t = turns M L r x y} (B M L r) ∧
  ∀ x y : Fin (M^r), 0 ≤ turns M L r x y

def top (M r : ℕ) (hp : 0 < M^r) : Fin (M^r) := ⟨M^r-1, by omega⟩

def Attains (M L r : ℕ) (hp : 0 < M^r) : Prop :=
  turns M L r (top M r hp) (top M r hp) = B M L r

/-- The digitwise comparison needs only these two caps: the high
    adjacent half is irrelevant for the omitted part. -/
def cap (M L i j : ℕ) : ℝ :=
  if j = i+1 then ((M : ℝ)-1) * ((L : ℝ)-1) / (M : ℝ)^2
  else if i+2 ≤ j then ((M : ℝ)-1)^2 / (M : ℝ)^(j-i+1)
  else 0

lemma term_bounds {Y X : ℕ} (hl : 0 < L) (hy : Y < M) (hx : X < M)
    (i j : ℕ) : 0 ≤ restored M L i j Y X ∧ restored M L i j Y X ≤ cap M L i j := by
  have hx' : (X : ℝ) ≤ (M : ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show X + 1 ≤ M from hx)
  have hy' : (Y : ℝ) ≤ (M : ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show Y + 1 ≤ M from hy)
  have ha : (↑(X % L) : ℝ) ≤ (L : ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show X % L + 1 ≤ L from Nat.mod_lt X hl)
  have h0 : 0 ≤ (M : ℝ)-1 := le_trans (by positivity) hx'
  unfold restored cap
  split
  · exact ⟨by positivity, div_le_div_of_nonneg_right
      (mul_le_mul hy' ha (by positivity) h0) (by positivity)⟩
  · split
    · rw [sq ((M : ℝ)-1)]
      exact ⟨by positivity, div_le_div_of_nonneg_right
        (mul_le_mul hy' hx' (by positivity) h0) (by positivity)⟩
    · exact ⟨le_rfl, le_rfl⟩

def CountCaps (M L r : ℕ) : Prop :=
  (∑ i ∈ range r, ∑ j ∈ range r, cap M L i j) = B M L r

theorem max_of_count_and_witness (hl : 0 < L) (hm : 0 < M) (hp : 0 < M^r)
    (hc : CountCaps M L r) (ha : Attains M L r hp) : MaxSpec M L r := by
  have hterm (x y : Fin (M^r)) (i j : ℕ) :=
    term_bounds hl (Nat.mod_lt (y.val / M^i) hm) (Nat.mod_lt (x.val / M^(r-1-j)) hm) i j
  refine ⟨⟨⟨top M r hp, top M r hp, Eq.symm ha⟩, ?_⟩, ?_⟩
  · rintro t ⟨x,y,rfl⟩
    unfold CountCaps at hc
    rw [← hc]
    unfold turns pairs
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => (hterm x y i j).2
  · intro x y
    unfold turns pairs
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => (hterm x y i j).1

/-- Avoid ambiguity between entrywise and spectral matrix norms. -/
def len {N : ℕ} (v : Fin N → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖v i‖^2)

def OpBound {N : ℕ} (A : Mat N) (c : ℝ) : Prop :=
  ∀ v : Fin N → ℂ, len (A.mulVec v) ≤ c * len v

/-- Abstract hybrid bound in any normed additive group. Instantiate
    with continuous linear maps on EuclideanSpace, not a default matrix norm. -/
theorem hybrid {E : Type} [NormedAddCommGroup E] (A : ℕ → E) (c : ℕ → ℝ)
    (n : ℕ) (h : ∀ k < n, ‖A (k+1) - A k‖ ≤ c k) :
    ‖A n - A 0‖ ≤ ∑ k ∈ range n, c k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    calc
      _ = ‖(A n - A 0) + (A (n+1) - A n)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans
        (add_le_add (ih (fun k hk => h k (by omega))) (h n (by omega)))

def HybridSpec (M L r : ℕ) (hm : 0 < M) : Prop :=
  ∀ i < r, OpBound (circuit (r := r) L (i+1) hm - circuit L i hm)
    (2 * Real.pi * rowMax M L (r-1-i))

def OpSpec (M L r : ℕ) : Prop :=
  OpBound (S (M^r) - V (Φ M L r)) (min 2 (2 * Real.pi * B M L r))

/-- Requested unconditional interface. This is a goal, not a theorem. -/
def Target : Prop :=
  ∀ (M L r : ℕ), 2 ≤ L → M = L^2 → 1 ≤ r →
    ∀ (hm : 0 < M) (hp : 0 < M^r),
      circuit (r := r) L 0 hm = V (Φ M L r) ∧
      circuit (r := r) L r hm = S (M^r) ∧
      Coherent.OK (V (Φ M L r)) ∧
      MaxSpec M L r ∧ Attains M L r hp ∧
      (2 ≤ r → B M L r < ((r : ℝ)-1) / L) ∧
      HybridSpec M L r hm ∧ OpSpec M L r

end Ratioque.GearboxGauss.ShiftAverage.WordGates
