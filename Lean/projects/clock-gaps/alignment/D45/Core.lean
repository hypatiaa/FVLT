import D43
import D44
import Third44
import Square44
import Window44
import Merge44

open Finset
open scoped Classical

namespace MicaD45

/-! ## Signed finite-window energy -/

/-- The natural-number energy of integer window sums. -/
def windowEnergy {ι : Type*} (J : Finset ι) (x : ι → ℤ) : ℕ :=
  ∑ j ∈ J, (x j).natAbs ^ 2

/-- Ordered off-diagonal pairs; both `(u,v)` and `(v,u)` occur. -/
def offPairs {ι : Type*} [DecidableEq ι] (a : Finset ι) (f : ι → ℤ) : ℤ :=
  ∑ u ∈ a, ∑ v ∈ a.erase u, f u * f v

/-- The part of a finite sum in one residue class modulo three. -/
def modThreePart (a : Finset ℕ) (f : ℕ → ℤ) (r : ℕ) : ℤ :=
  ∑ i ∈ a.filter (fun i => i % 3 = r), f i

/-- Kill a corner when its coordinate is divisible by three. -/
def mod3Gate (n : ℕ) (x : ℤ) : ℤ := if 3 ∣ n then 0 else x

/-- Kill a corner when its coordinate is even. -/
def oddGate (n : ℕ) (x : ℤ) : ℤ := if Odd n then x else 0

/-- Vertical shifts whose upper corner lies in the D44 band. -/
noncomputable def verticalSupport (D : Finset ℕ) (L g t u : ℕ) : Finset ℕ :=
  D.filter (fun d => u + d * L ∈ Rect43.band L g t)

theorem windowEnergy_cast {ι : Type*} (J : Finset ι) (x : ι → ℤ) :
    (windowEnergy J x : ℤ) = ∑ j ∈ J, (x j) ^ 2 := by
  simp only [windowEnergy, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]

theorem offPairs_eq_rect_off (a : Finset ℕ) (f : ℕ → ℤ) :
    offPairs a f = Rect43.off a f := rfl

/-- Exact finite-window expansion into diagonal and ordered off-diagonal pairs. -/
theorem sq_sum_eq_diag_add_ordered_pairs {ι : Type*} [DecidableEq ι]
    (a : Finset ι) (f : ι → ℤ) :
    (∑ u ∈ a, f u) ^ 2 = (∑ u ∈ a, (f u) ^ 2) + offPairs a f := by
  rw [sq, Finset.sum_mul, offPairs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum, sq, add_comm, Finset.sum_erase_add _ _ hu]

/-- Product expansion for two independent finite sums. -/
theorem product_sum_expansion {ι κ : Type*} (a : Finset ι) (b : Finset κ)
    (f : ι → ℤ) (g : κ → ℤ) :
    (∑ u ∈ a, f u) * (∑ v ∈ b, g v) =
      ∑ u ∈ a, ∑ v ∈ b, f u * g v := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]

/-- Exact square expansion over four corners. -/
theorem four_corner_energy_expansion (a b c d : ℤ) :
    (a + b + c + d) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 +
      2 * (a * b + a * c + a * d + b * c + b * d + c * d) := by
  ring

/-- Exact product expansion over two pairs of corners. -/
theorem four_corner_product_expansion (a b c d : ℤ) :
    (a + b) * (c + d) = a * c + a * d + b * c + b * d := by
  ring

/-! ## Parity and mod-three decompositions -/

theorem sum_even_add_sum_odd (a : Finset ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ a, f i =
      (∑ i ∈ a.filter Even, f i) + (∑ i ∈ a.filter Odd, f i) := by
  have h := Finset.sum_filter_add_sum_filter_not a Even f
  have heq : a.filter (fun i => ¬Even i) = a.filter Odd := by
    ext i
    simp only [Finset.mem_filter, Nat.not_even_iff_odd]
  rw [← h, heq]

theorem sq_sum_even_add_odd (a : Finset ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ a, f i) ^ 2 =
      (∑ i ∈ a.filter Even, f i) ^ 2 + (∑ i ∈ a.filter Odd, f i) ^ 2 +
        2 * (∑ i ∈ a.filter Even, f i) * (∑ i ∈ a.filter Odd, f i) := by
  rw [sum_even_add_sum_odd a f]
  ring

theorem sum_mod_three_decomp (a : Finset ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ a, f i = modThreePart a f 0 + modThreePart a f 1 + modThreePart a f 2 := by
  have h := Finset.sum_fiberwise_of_maps_to
    (s := a) (t := Finset.range 3) (g := fun i => i % 3)
    (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i (by decide : 0 < 3))) f
  have h' : modThreePart a f 0 + modThreePart a f 1 + modThreePart a f 2 =
      ∑ i ∈ a, f i := by
    simpa [modThreePart, Finset.sum_range_succ, add_assoc] using h
  exact h'.symm

theorem sq_sum_mod_three (a : Finset ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ a, f i) ^ 2 =
      (modThreePart a f 0) ^ 2 + (modThreePart a f 1) ^ 2 + (modThreePart a f 2) ^ 2 +
        2 * (modThreePart a f 0 * modThreePart a f 1 +
          modThreePart a f 0 * modThreePart a f 2 +
          modThreePart a f 1 * modThreePart a f 2) := by
  rw [sum_mod_three_decomp a f]
  ring

/-- If the horizontal shift is not divisible by three, every admissible vertical
shift in the D44 band is divisible by three. -/
theorem verticalSupport_eq_filter_three {D : Finset ℕ} {L g t u : ℕ}
    (hL : ¬3 ∣ L) (ht : ¬3 ∣ t) (hu : u ∈ Rect43.band L g t) :
    verticalSupport D L g t u =
      (verticalSupport D L g t u).filter (fun d => 3 ∣ d) := by
  ext d
  simp only [verticalSupport, Finset.mem_filter]
  constructor
  · intro h
    exact ⟨h, (Shift44.support hL hu h.2).resolve_left ht⟩
  · intro h
    exact h.1

theorem sum_verticalSupport_eq_three_div {D : Finset ℕ} {L g t u : ℕ}
    (f : ℕ → ℤ) (hL : ¬3 ∣ L) (ht : ¬3 ∣ t) (hu : u ∈ Rect43.band L g t) :
    ∑ d ∈ verticalSupport D L g t u, f d =
      ∑ d ∈ (verticalSupport D L g t u).filter (fun d => 3 ∣ d), f d := by
  exact congrArg (fun s : Finset ℕ => ∑ d ∈ s, f d)
    (verticalSupport_eq_filter_three hL ht hu)

theorem three_dvd_four_corner_product (u t s : ℕ)
    (ht : ¬3 ∣ t) (hs : ¬3 ∣ s) :
    3 ∣ u * (u + t) * (u + s) * (u + s + t) := by
  by_cases h0 : 3 ∣ u
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h0 (u + t)) (u + s)) (u + s + t)
  by_cases h1 : 3 ∣ u + t
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 u) (u + s)) (u + s + t)
  by_cases h2 : 3 ∣ u + s
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 (u * (u + t))) (u + s + t)
  by_cases h3 : 3 ∣ u + s + t
  · exact dvd_mul_of_dvd_right h3 (u * (u + t) * (u + s))
  exfalso
  rcases Shift44.corner h0 h1 h2 h3 with h | h
  · exact ht h
  · exact hs h

theorem mod3Gate_four_corner_product_eq_zero (u t s : ℕ)
    (x0 x1 x2 x3 : ℤ) (ht : ¬3 ∣ t) (hs : ¬3 ∣ s) :
    mod3Gate u x0 * mod3Gate (u + t) x1 * mod3Gate (u + s) x2 *
      mod3Gate (u + s + t) x3 = 0 := by
  by_cases h0 : 3 ∣ u
  · simp [mod3Gate, h0]
  by_cases h1 : 3 ∣ u + t
  · simp [mod3Gate, h1]
  by_cases h2 : 3 ∣ u + s
  · simp [mod3Gate, h2]
  by_cases h3 : 3 ∣ u + s + t
  · simp [mod3Gate, h3]
  exfalso
  rcases Shift44.corner h0 h1 h2 h3 with h | h
  · exact ht h
  · exact hs h

theorem even_of_odd_four_corners {u t s : ℕ} (hu : Odd u)
    (hut : Odd (u + t)) (hus : Odd (u + s)) (huts : Odd (u + s + t)) :
    Even t ∧ Even s := by
  rw [Nat.odd_iff] at hu hut hus huts
  constructor <;> rw [Nat.even_iff] <;> omega

theorem oddGate_four_corner_product_eq_zero_of_not_even (u t s : ℕ)
    (x0 x1 x2 x3 : ℤ) (hu : Odd u) (h : ¬Even t ∨ ¬Even s) :
    oddGate u x0 * oddGate (u + t) x1 * oddGate (u + s) x2 *
      oddGate (u + s + t) x3 = 0 := by
  rcases h with ht | hs
  · have hodd : ¬Odd (u + t) := by
      rw [Nat.odd_iff] at hu ⊢
      rw [Nat.even_iff] at ht
      omega
    simp [oddGate, hodd]
  · have hodd : ¬Odd (u + s) := by
      rw [Nat.odd_iff] at hu ⊢
      rw [Nat.even_iff] at hs
      omega
    simp [oddGate, hodd]

/-! ## Unconditional elementary bounds and the exact floor arithmetic -/

theorem windowEnergy_le_card_mul_bound {ι : Type*} (J : Finset ι)
    (x : ι → ℤ) (B : ℕ) (h : ∀ j ∈ J, (x j).natAbs ≤ B) :
    windowEnergy J x ≤ J.card * B ^ 2 := by
  unfold windowEnergy
  calc
    _ ≤ ∑ _j ∈ J, B ^ 2 :=
      Finset.sum_le_sum (fun j hj => Nat.pow_le_pow_left (h j hj) 2)
    _ = J.card * B ^ 2 := by simp

theorem range_windowEnergy_le (J B : ℕ) (x : ℕ → ℤ)
    (h : ∀ j ∈ Finset.range J, (x j).natAbs ≤ B) :
    windowEnergy (Finset.range J) x ≤ J * B ^ 2 := by
  simpa using windowEnergy_le_card_mul_bound (Finset.range J) x B h

theorem sq_sum_le_card_mul_windowEnergy (J : Finset ℕ) (x : ℕ → ℤ) :
    (∑ j ∈ J, x j) ^ 2 ≤ (J.card : ℤ) * (windowEnergy J x : ℤ) := by
  rw [windowEnergy_cast]
  exact Shift44.windowCS J x

theorem abs_sum_le_card_of_abs_le_one {ι : Type*} (a : Finset ι)
    (f : ι → ℤ) (h : ∀ i ∈ a, |f i| ≤ 1) :
    |∑ i ∈ a, f i| ≤ (a.card : ℤ) := by
  calc
    _ ≤ ∑ i ∈ a, |f i| := Finset.abs_sum_le_sum_abs f a
    _ ≤ ∑ _i ∈ a, (1 : ℤ) := Finset.sum_le_sum h
    _ = (a.card : ℤ) := by simp

theorem natAbs_le_of_abs_le_natCast {x : ℤ} {B : ℕ}
    (h : |x| ≤ (B : ℤ)) : x.natAbs ≤ B := by
  have h' : x ^ 2 ≤ (B : ℤ) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) h 2
  have hnat : x.natAbs ≤ ((B : ℤ).natAbs) := Int.natAbs_le_iff_sq_le.mpr h'
  simpa using hnat

theorem pairWeight_sq_le_one (t u : ℕ) : Rect43.pairWeight t u ^ 2 ≤ 1 := by
  simp only [Rect43.pairWeight, mul_pow, ArithmeticFunction.moebius_sq]
  split_ifs <;> norm_num

theorem abs_pairWeight_le_one (t u : ℕ) : |Rect43.pairWeight t u| ≤ 1 := by
  have h0 := abs_nonneg (Rect43.pairWeight t u)
  have h1 := pairWeight_sq_le_one t u
  rw [← sq_abs] at h1
  nlinarith [sq_nonneg (|Rect43.pairWeight t u| - 1)]

theorem natAbs_sum_pairWeight_le_card (a : Finset ℕ) (t : ℕ) :
    (∑ u ∈ a, Rect43.pairWeight t u).natAbs ≤ a.card := by
  apply natAbs_le_of_abs_le_natCast
  calc
    |∑ u ∈ a, Rect43.pairWeight t u| ≤ ∑ u ∈ a, |Rect43.pairWeight t u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ a, (1 : ℤ) :=
      Finset.sum_le_sum (fun u _ => abs_pairWeight_le_one t u)
    _ = (a.card : ℤ) := by simp

theorem sum_pairWeight_sq_le_card (a : Finset ℕ) (t : ℕ) :
    (∑ u ∈ a, Rect43.pairWeight t u ^ 2) ≤ (a.card : ℤ) := by
  have h : ∀ u ∈ a, Rect43.pairWeight t u ^ 2 ≤ (1 : ℤ) :=
    fun u _ => pairWeight_sq_le_one t u
  simpa using Finset.sum_le_card_nsmul a (fun u => Rect43.pairWeight t u ^ 2) 1 h

theorem windowEnergy_pairWeight_le (J : Finset ℕ)
    (a : ℕ → Finset ℕ) (t : ℕ → ℕ) (B : ℕ)
    (hcard : ∀ j ∈ J, (a j).card ≤ B) :
    windowEnergy J (fun j => ∑ u ∈ a j, Rect43.pairWeight (t j) u) ≤
      J.card * B ^ 2 := by
  apply windowEnergy_le_card_mul_bound
  intro j hj
  exact (natAbs_sum_pairWeight_le_card (a j) (t j)).trans (hcard j hj)

theorem two_mul_le_sq_add_sq (a b : ℤ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

theorem offPairs_eq_zero_of_mul_eq_zero {ι : Type*} [DecidableEq ι]
    (a : Finset ι) (f : ι → ℤ)
    (h : ∀ u ∈ a, ∀ v ∈ a, u ≠ v → f u * f v = 0) : offPairs a f = 0 := by
  unfold offPairs
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.sum_eq_zero
  intro v hv
  exact h u hu v (Finset.mem_of_mem_erase hv) (Ne.symm (Finset.mem_erase.mp hv).1)

theorem sq_sum_eq_diag_of_mul_eq_zero {ι : Type*} [DecidableEq ι]
    (a : Finset ι) (f : ι → ℤ)
    (h : ∀ u ∈ a, ∀ v ∈ a, u ≠ v → f u * f v = 0) :
    (∑ u ∈ a, f u) ^ 2 = ∑ u ∈ a, (f u) ^ 2 := by
  rw [sq_sum_eq_diag_add_ordered_pairs, offPairs_eq_zero_of_mul_eq_zero a f h, add_zero]

theorem windowEnergy_exception_cap (J : Finset ℕ) (x : ℕ → ℤ) (B G : ℕ)
    (hG : 0 < G)
    (hE : (windowEnergy J x : ℤ) ≤ (G : ℤ) * (B : ℤ) ^ 2) :
    (J.filter fun j => (B : ℤ) < |x j|).card < G := by
  apply Rect43.strict J x B G hG
  rwa [windowEnergy_cast] at hE

theorem eight_mul_floor_window (L G : ℕ) :
    8 * G * (L ^ 2 / (8 * G)) ≤ L ^ 2 := by
  exact Nat.mul_div_le (L ^ 2) (8 * G)

/-- Exact sufficient arithmetic condition for the D45 energy scale.  This is not
an assertion about the unproved D44 support estimate. -/
theorem scaled_energy_bound_of_card_bound (L G g J B E : ℕ)
    (hG : 0 < G) (hJ : 8 * G * J ≤ L ^ 2)
    (hE : E ≤ J * B ^ 2) (hB : g ^ 2 * B ^ 2 ≤ 16 * G * L ^ 3) :
    g ^ 2 * E ≤ 2 * L ^ 5 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 * G by omega)
  calc
    (8 * G) * (g ^ 2 * E) ≤ (8 * G) * (g ^ 2 * (J * B ^ 2)) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE)
    _ = (g ^ 2 * B ^ 2) * ((8 * G) * J) := by ring
    _ ≤ (g ^ 2 * B ^ 2) * L ^ 2 := Nat.mul_le_mul_left _ hJ
    _ ≤ (16 * G * L ^ 3) * L ^ 2 := Nat.mul_le_mul_right _ hB
    _ = (8 * G) * (2 * L ^ 5) := by ring

theorem scaled_energy_bound_at_floor (L G g B E : ℕ)
    (hG : 0 < G) (hE : E ≤ (L ^ 2 / (8 * G)) * B ^ 2)
    (hB : g ^ 2 * B ^ 2 ≤ 16 * G * L ^ 3) :
    g ^ 2 * E ≤ 2 * L ^ 5 :=
  scaled_energy_bound_of_card_bound L G g (L ^ 2 / (8 * G)) B E hG
    (eight_mul_floor_window L G) hE hB

theorem scaled_windowEnergy_bound_at_floor (L G g B : ℕ)
    (hG : 0 < G) (x : ℕ → ℤ)
    (h : ∀ j ∈ Finset.range (L ^ 2 / (8 * G)), (x j).natAbs ≤ B)
    (hB : g ^ 2 * B ^ 2 ≤ 16 * G * L ^ 3) :
    g ^ 2 * windowEnergy (Finset.range (L ^ 2 / (8 * G))) x ≤ 2 * L ^ 5 :=
  scaled_energy_bound_at_floor L G g B _ hG
    (range_windowEnergy_le _ _ x h) hB

/-- Conditional budget for windows of actual D44 Möbius pair weights.  The
cardinality and arithmetic hypotheses are explicit; no uniform support estimate
is asserted. -/
theorem scaled_pairWeight_windowEnergy_bound_at_floor (L G g B : ℕ)
    (hG : 0 < G) (a : ℕ → Finset ℕ) (t : ℕ → ℕ)
    (hcard : ∀ j ∈ Finset.range (L ^ 2 / (8 * G)), (a j).card ≤ B)
    (hB : g ^ 2 * B ^ 2 ≤ 16 * G * L ^ 3) :
    g ^ 2 * windowEnergy (Finset.range (L ^ 2 / (8 * G)))
      (fun j => ∑ u ∈ a j, Rect43.pairWeight (t j) u) ≤ 2 * L ^ 5 :=
  scaled_windowEnergy_bound_at_floor L G g B hG _ (fun j hj =>
    (natAbs_sum_pairWeight_le_card (a j) (t j)).trans (hcard j hj)) hB

end MicaD45
