import FVLTOmegaV1
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Kernel I.1/I.7: the undirected Hasse graph of a positive divisor atom.
Prime multiplication is equivalent to the strict no-intermediate cover relation.
The graph is Mathlib's SimpleGraph, with unit-length edges. -/
namespace FVLT.HasseGraphV1
open DivisorAtlasV1 OmegaV1

def Covers {N : ℕ} (d e : Divisor N) : Prop :=
  d < e ∧ ¬ ∃ x : Divisor N, d < x ∧ x < e

theorem covers_iff_covBy {N : ℕ} (d e : Divisor N) : Covers d e ↔ CovBy d e := by
  constructor
  · rintro ⟨hlt,hn⟩
    refine ⟨hlt,?_⟩
    intro x hdx hxe
    exact hn ⟨x,hdx,hxe⟩
  · rintro ⟨hlt,hc⟩
    refine ⟨hlt,?_⟩
    rintro ⟨x,hdx,hxe⟩
    exact hc hdx hxe

theorem primeMove_iff_covers {N : ℕ} (hN : N ≠ 0) (d e : Divisor N) :
    PrimeMove d e ↔ Covers d e := by
  constructor
  · intro h
    exact ⟨primeMove_lt hN d e h,primeMove_no_intermediate hN d e h⟩
  · rintro ⟨hde,hcover⟩
    obtain ⟨k,hk⟩ := (show d.val ∣ e.val from le_of_lt hde)
    have hk1 : k ≠ 1 := by
      intro h
      apply (ne_of_lt hde)
      apply Divisor.ext
      simpa [h] using hk.symm
    obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hk1
    have hdiv : d.val*p ∣ e.val := by rw [hk]; exact Nat.mul_dvd_mul_left _ hpk
    let x : Divisor N := ⟨d.val*p,dvd_trans hdiv e.dvd_atom⟩
    have hdx : PrimeMove d x := ⟨p,hp,rfl⟩
    have hxe : x=e := by
      by_contra hne
      exact hcover ⟨x,primeMove_lt hN d x hdx,lt_of_le_of_ne hdiv hne⟩
    refine ⟨p,hp,?_⟩
    exact congrArg Divisor.val hxe.symm

def graph (N : ℕ) [NeZero N] : SimpleGraph (Divisor N) where
  Adj d e := PrimeMove d e ∨ PrimeMove e d
  symm := ⟨by intro _ _ h; exact h.symm⟩
  loopless := ⟨by
    intro d h
    rcases h with h | h
    all_goals
      have hr := primeMove_rank_succ (NeZero.ne N) d d h
      omega⟩

theorem adj_iff_covers {N : ℕ} [NeZero N] (d e : Divisor N) :
    (graph N).Adj d e ↔ Covers d e ∨ Covers e d := by
  exact or_congr (primeMove_iff_covers (NeZero.ne N) d e)
    (primeMove_iff_covers (NeZero.ne N) e d)

theorem adj_iff_covBy {N : ℕ} [NeZero N] (d e : Divisor N) :
    (graph N).Adj d e ↔ CovBy d e ∨ CovBy e d := by
  rw [adj_iff_covers,covers_iff_covBy,covers_iff_covBy]

theorem adjacent_rank_bounds {N : ℕ} [NeZero N] {d e : Divisor N}
    (h : (graph N).Adj d e) : rank e ≤ rank d+1 ∧ rank d ≤ rank e+1 := by
  rcases h with h | h
  · have hr := primeMove_rank_succ (NeZero.ne N) d e h
    omega
  · have hr := primeMove_rank_succ (NeZero.ne N) e d h
    omega

/-- Any walk needs at least the increase in rank, even if it backtracks. -/
theorem rank_le_walk_length {N : ℕ} [NeZero N] {d e : Divisor N}
    (w : (graph N).Walk d e) : rank e ≤ rank d+w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    have hb := (adjacent_rank_bounds h).1
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem unit_walk_lower_bound {N : ℕ} [NeZero N] (d : Divisor N)
    (w : (graph N).Walk ⊥ d) : rank d ≤ w.length := by
  simpa using rank_le_walk_length w

theorem prime_predecessor {N : ℕ} [NeZero N] (d : Divisor N) (hd : d.val ≠ 1) :
    ∃ a : Divisor N, a.val < d.val ∧ PrimeMove a d := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
  let a : Divisor N := ⟨d.val/p,dvd_trans (Nat.div_dvd_of_dvd hpd) d.dvd_atom⟩
  refine ⟨a,?_,p,hp,?_⟩
  · exact Nat.div_lt_self (Nat.pos_of_ne_zero (divisor_ne_zero (NeZero.ne N) d)) hp.one_lt
  · exact (Nat.div_mul_cancel hpd).symm

end FVLT.HasseGraphV1
