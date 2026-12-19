import Cube
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
namespace RoutePhase
open RouteWitness
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000

-- A point is an integer multiple of d. Refinement cuts to multiples of dp.
def room (d : ℤ) : Set ℤ := {x | d ∣ x}
theorem refine_room (d p : ℤ) : room (d*p) ⊆ room d :=
  fun _ h => dvd_trans (dvd_mul_right d p) h

theorem residue (d p a b : ℤ) (hd : d ≠ 0) :
    d*a - d*b ∈ room (d*p) ↔ p ∣ a-b := by
  change d*p ∣ d*a - d*b ↔ _
  rw [← mul_sub, mul_dvd_mul_iff_left hd]

theorem square (d p q : ℤ) : room (d*p*q) = room (d*q*p) := by
  rw [mul_right_comm]

theorem flat (f : ℕ → ℤ) (d p q : ℕ) :
    (f (d*p)-f d) + (f (d*p*q)-f (d*p)) =
    (f (d*q)-f d) + (f (d*q*p)-f (d*q)) := by
  rw [mul_right_comm d p q]
  ring

theorem delayed (d p q : ℕ) (tail : List ℕ) :
    clock d (q::p::tail) + d*p = clock d (p::q::tail) + d*q := by
  simp only [clock, mul_right_comm d q p]
  omega

def divisors := [1,2,3,4,5,6,9,10,12,15,18,20,25,30,36,45,50,60,75,90,100,150,180,225,300,450,900]
theorem exhaustive : divisors = (List.range 901).filter (fun d => decide (d ∣ 900)) := by decide +kernel
def gaps := divisors.flatMap fun d =>
  ([(2,3),(2,5),(3,5)].filter fun pq => decide (d*pq.1*pq.2 ∣ 900)).map
    fun pq => d*(pq.2-pq.1)

theorem local_test : clock 6 [2,5] = 18 ∧ clock 6 [5,2] = 36 ∧
    gaps.length = 36 ∧ (gaps.all fun g => 0 < g && g < 450) = true := by decide +kernel

def times := (table 900 6).map Prod.fst
def lows : List ℕ := [244,283,289,291,319,321]
def highs := lows.map (· + 450)
def lo := times.filter (fun t => lows.contains t)
def hi := times.filter (fun t => highs.contains t)
def rest := (times.filter (fun t => !(lows.contains t))).filter (fun t => !(highs.contains t))

theorem census : times.length = 90 ∧ times.Nodup ∧
    (times.all fun t => 235 ≤ t && t ≤ 781) = true ∧
    rest.length = 78 := by decide +kernel
theorem opposites : lo.Perm lows ∧ hi.Perm highs ∧
    (times.filter fun t => times.contains (t+450)) = lo ∧
    ((times.filter fun t => !(lows.contains t)).filter fun t => highs.contains t) = hi := by
  decide +kernel

noncomputable section
def total (z : ℂ) (ts : List ℕ) := (ts.map fun t => z^t).sum
theorem partition_sum (z : ℂ) (ts : List ℕ) (b : ℕ → Bool) :
    total z ts = total z (ts.filter b) + total z (ts.filter fun t => !(b t)) := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    unfold total at *
    cases h : b t <;> simp [h,ih] <;> ring

theorem cancellation (z : ℂ) (hz : z^450 = -1) : total z times = total z rest := by
  obtain ⟨hl,hh,_,he⟩ := opposites
  rw [partition_sum z times (fun t => lows.contains t),
    partition_sum z (times.filter fun t => !(lows.contains t)) (fun t => highs.contains t),he]
  change total z lo + (total z hi + total z rest) = _
  have a : total z lo = total z lows := (hl.map _).sum_eq
  have b : total z hi = total z highs := (hh.map _).sum_eq
  have h : total z highs = -total z lows := by
    unfold total highs
    simp only [List.map_map,Function.comp_def,pow_add,hz,mul_neg_one]
    simp [lows]
    ring
  rw [a,b,h]
  ring

theorem bound (z : ℂ) (hz : z^450 = -1) (hu : ‖z‖ = 1) :
    ‖total z times‖ ≤ 78 := by
  have aux (ts : List ℕ) : ‖total z ts‖ ≤ (ts.length : ℝ) := by
    induction ts with
    | nil => simp [total]
    | cons t ts ih =>
      change ‖z^t + total z ts‖ ≤ _
      apply (norm_add_le _ _).trans
      rw [norm_pow,hu,one_pow,List.length_cons]
      push_cast
      linarith
  rw [cancellation z hz]
  simpa only [census.2.2.2, Nat.cast_ofNat] using aux rest
end


theorem odd_mode (z : ℂ) (hz : z^900 = 1) (h : z^450 ≠ 1) :
    z^450 = -1 := by
  have he : (z^450)^2 = 1 := by rw [← pow_mul]; exact hz
  exact (sq_eq_one_iff.mp he).resolve_left h

theorem weighted_pair (z a b : ℂ) (t : ℕ) (hz : z^450 = -1) :
    a*z^t + b*z^(t+450) = (a-b)*z^t := by
  rw [pow_add,hz]
  ring

theorem example_pair :
    clock 1 [3,2,3,2,5,5] = 244 ∧ clock 1 [3,5,5,2,3,2] = 694 ∧
    valid 900 [3,2,3,2,5,5] = true ∧ valid 900 [3,5,5,2,3,2] = true := by decide +kernel

end RoutePhase
