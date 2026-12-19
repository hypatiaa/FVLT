import Mathlib
import Knot
namespace RowTest
open Finset
open scoped ArithmeticFunction.Moebius
def weight (n : ℕ) : ℤ := if n.Coprime 6 then μ n else 0
def cell (x d e : ℕ) := 6*x/(d*e)
def entry (x d e : ℕ) : ℤ :=
  if d < e ∧ e ≤ Nat.sqrt (3*x) ∧ Nat.sqrt (3*x) < d*e then
    weight d * weight e * (Knot2587.a (cell x d e) + Knot2587.b (cell x d e))
  else 0

theorem prime_weight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : 6 < p) (hne : q ≠ p) (hc : q.Coprime 6) : weight (q*p) = 1 := by
  have h6 : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr (fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    omega)
  have hqp : q.Coprime p := (Nat.coprime_primes hq hp).mpr hne
  unfold weight
  rw [ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨hc,h6⟩),
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hqp,
    ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq]
  norm_num

theorem scaled_cell {p k m i : ℕ} (hp : 0 < p)
    (hl : i*(5*m) ≤ 6*k) (hu : 6*k < (i+1)*(5*m)) :
    cell (k*p^2) (5*p) (m*p) = i := by
  apply Nat.div_eq_of_lt_le
  · nlinarith [Nat.mul_le_mul_right (p^2) hl]
  · nlinarith [Nat.mul_lt_mul_of_pos_right hu (show 0 < p^2 by positivity)]

theorem reversal {p : ℕ} (hp : p.Prime) (hb : 11 < p) :
    2 * entry (48*p^2) (5*p) (7*p) * entry (48*p^2) (5*p) (11*p) = -10 ∧
    2 * entry (147*p^2) (5*p) (7*p) * entry (147*p^2) (5*p) (11*p) = 24 := by
  have w5 := prime_weight hp (by decide : Nat.Prime 5) (by omega) (by omega) (by decide)
  have w7 := prime_weight hp (by decide : Nat.Prime 7) (by omega) (by omega) (by decide)
  have w11 := prime_weight hp (by decide : Nat.Prime 11) (by omega) (by omega) (by decide)
  have s1 : Nat.sqrt (3*(48*p^2)) = 12*p := by
    rw [show 3*(48*p^2) = (12*p)^2 by ring,pow_two,Nat.sqrt_eq]
  have s2 : Nat.sqrt (3*(147*p^2)) = 21*p := by
    rw [show 3*(147*p^2) = (21*p)^2 by ring,pow_two,Nat.sqrt_eq]
  have a : 21*p < 5*p*(7*p) := by nlinarith
  have b : 21*p < 5*p*(11*p) := by nlinarith
  simp only [entry,s1,s2,ite_eq_left (show 5*p < 7*p ∧ 7*p ≤ 12*p ∧ 12*p < 5*p*(7*p) by omega),
    ite_eq_left (show 5*p < 11*p ∧ 11*p ≤ 12*p ∧ 12*p < 5*p*(11*p) by omega),
    ite_eq_left (show 5*p < 7*p ∧ 7*p ≤ 21*p ∧ 21*p < 5*p*(7*p) by omega),
    ite_eq_left (show 5*p < 11*p ∧ 11*p ≤ 21*p ∧ 21*p < 5*p*(11*p) by omega),w5,w7,w11]
  rw [scaled_cell (i:=8) hp.pos (by decide) (by decide),
      scaled_cell (i:=5) hp.pos (by decide) (by decide),
      scaled_cell (i:=25) hp.pos (by decide) (by decide),
      scaled_cell (i:=16) hp.pos (by decide) (by decide)]
  decide
def inc (s : Finset ℕ) (v : ℕ → ℤ) :=
  (∑ e ∈ s, v e)^2 - ∑ e ∈ s, (v e)^2
def common (s : Finset ℕ) (v : ℕ → ℤ) :=
  ∑ e ∈ s, ∑ f ∈ s, if e ≠ f ∧ 1 < Nat.gcd e f then v e * v f else 0
def apart (s : Finset ℕ) (v : ℕ → ℤ) :=
  ∑ e ∈ s, ∑ f ∈ s, if e ≠ f ∧ Nat.gcd e f ≤ 1 then v e * v f else 0

theorem split (s : Finset ℕ) (v : ℕ → ℤ) :
    inc s v = common s v + apart s v := by
  unfold inc common apart
  rw [sq,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e he
  rw [Finset.mul_sum,← Finset.sum_add_distrib,sub_eq_iff_eq_add]
  conv_rhs =>
    rhs
    rw [show v e ^ 2 = ∑ f ∈ s, if e = f then v e * v f else 0 by simp [he,sq]]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro f _
  split_ifs <;> first | ring1 | omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem reinforcing_row :
    let s := Finset.Icc 20 (Nat.sqrt (3*1045))
    let v := entry 1045 19
    inc s v = 230 ∧ common s v = 50 := by
  decide +kernel

theorem arbitrarily_large (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧
      2 * entry (48*p^2) (5*p) (7*p) * entry (48*p^2) (5*p) (11*p) = -10 ∧
      2 * entry (147*p^2) (5*p) (7*p) * entry (147*p^2) (5*p) (11*p) = 24 := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (N+12)
  exact ⟨p,pr,by omega,reversal pr (by omega)⟩

def rowSet (x : ℕ) := Finset.Icc 1 (Nat.sqrt (3*x))
def B0 (x : ℕ) := ∑ d ∈ rowSet x, inc (rowSet x) (entry x d)
def S (x d : ℕ) := common (rowSet x) (entry x d)
def R (x d : ℕ) := apart (rowSet x) (entry x d)

theorem B0_split (x : ℕ) :
    B0 x = (∑ d ∈ rowSet x, S x d) + ∑ d ∈ rowSet x, R x d := by
  simp only [B0,split,Finset.sum_add_distrib,S,R]

/-- A sufficient condition which charges only positive row residuals. -/
theorem positive_budget (x : ℕ) (budget : ℤ)
    (h : ∑ d ∈ rowSet x, max (R x d - (-S x d)) 0 ≤ budget) :
    B0 x ≤ budget := by
  apply le_trans _ h
  unfold B0
  apply Finset.sum_le_sum
  intro d _
  rw [split]
  unfold S R
  rw [sub_neg_eq_add,add_comm]
  exact le_max_left _ _

end RowTest




