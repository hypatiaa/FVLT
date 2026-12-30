import Mathlib
namespace PhaseLock
open Finset
def nextBit (w c e : Bool) := xor w (c || e)
def bit (x : Bool) : ℤ := if x then 1 else 0
def gate (c e : Bool) := if c then false else e
def orient (b : Bool) : ℤ := if b then -1 else 1

theorem lock (u v c e f : Bool) :
    nextBit u c e = nextBit v c f ↔
      bit u - bit v = orient (nextBit u c e) * (bit (gate c e) - bit (gate c f)) := by
  decide +revert +kernel

theorem traces (w v c e f : ℕ → Bool) :
    (∀ i, nextBit (w i) (c i) (e i) = nextBit (v i) (c i) (f i)) ↔
    ∀ i, bit (w i) - bit (v i) =
      orient (nextBit (w i) (c i) (e i)) * (bit (gate (c i) (e i)) - bit (gate (c i) (f i))) :=
  forall_congr' fun _ => lock ..

theorem response (s : Finset ℕ) (w v c e f : ℕ → Bool) (z : ℕ → ℂ)
    (h : ∀ i ∈ s, nextBit (w i) (c i) (e i) = nextBit (v i) (c i) (f i)) :
    ∑ i ∈ s, z i * ((bit (w i) - bit (v i) : ℤ) : ℂ) =
    ∑ i ∈ s, z i * ((orient (nextBit (w i) (c i) (e i)) *
      (bit (gate (c i) (e i)) - bit (gate (c i) (f i))) : ℤ) : ℂ) := by
  exact sum_congr rfl fun i hi => by rw [(lock ..).mp (h i hi)]

-- Ten-tick west, center and east columns packed low tick first.
def tick (n t : ℕ) := n.testBit t
theorem columns : ∀ i : Fin 10,
    let t := i.val
    let c := tick 165 t
    nextBit (tick 759 t) c (tick 132 t) = tick 165 ((t+1)%10) ∧
    nextBit (tick 743 t) c (tick 177 t) = tick 165 ((t+1)%10) ∧
    bit (tick 759 t) - bit (tick 743 t) = (if t=4 then 1 else 0) ∧
    bit (gate c (tick 132 t)) - bit (gate c (tick 177 t)) = (if t=4 then -1 else 0) := by
  decide +kernel

theorem impulse (z : ℕ → ℂ) (unit : ‖z 4‖ = 1) :
    ‖∑ i ∈ range 10, z i * (if i = 4 then (-1:ℂ) else 0)‖ = 1 := by
  simp [unit]

theorem energy (a b : ℂ) :
    Complex.normSq (a-b) = Complex.normSq a + Complex.normSq b -
       2 * (a * star b).re := by
  simp [Complex.normSq_apply, Complex.mul_re]
  ring

theorem credit (a b : ℝ) : |a-b| = |a| + |b| -
    2 * (if 0 ≤ a*b then min |a| |b| else 0) := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [ite_eq_left (mul_nonneg ha hb), abs_of_nonneg ha, abs_of_nonneg hb]
    rcases le_total a b with h|h
    · rw [min_eq_left h, abs_of_nonpos (by linarith : a-b ≤ 0)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith : 0 ≤ a-b)]; ring
  · by_cases z : a*b = 0
    · rcases mul_eq_zero.mp z with h|h <;> simp [h]
    rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne (mul_nonpos_of_nonneg_of_nonpos ha hb) z)),
      abs_of_nonneg ha, abs_of_nonpos hb,abs_of_nonneg (by linarith : 0 ≤ a-b)]
    ring
  · by_cases z : a*b = 0
    · rcases mul_eq_zero.mp z with h|h <;> simp [h]
    rw [ite_eq_right (not_le.mpr (lt_of_le_of_ne (mul_nonpos_of_nonpos_of_nonneg ha hb) z)),
      abs_of_nonpos ha, abs_of_nonneg hb,abs_of_nonpos (by linarith : a-b ≤ 0)]
    ring
  · rw [ite_eq_left (mul_nonneg_of_nonpos_of_nonpos ha hb), abs_of_nonpos ha, abs_of_nonpos hb]
    rcases le_total a b with h|h
    · rw [min_eq_right (by linarith : -b ≤ -a), abs_of_nonpos (by linarith : a-b ≤ 0)]; ring
    · rw [min_eq_left (by linarith : -a ≤ -b), abs_of_nonneg (by linarith : 0 ≤ a-b)]; ring
#print axioms lock
#print axioms traces
#print axioms response
#print axioms columns
#print axioms impulse
#print axioms energy
#print axioms credit
end PhaseLock
namespace PhaseLock
def removed : List (ℕ × ℤ) :=
  [(155,1),(157,-1),(161,1),(163,-1),(181,-1),(185,1),(187,1),(191,-1),
   (199,-1),(203,1),(209,1),(211,-1),(221,1),(223,-1),(233,-1),(235,1),
   (241,-1),(247,1),(251,-1),(253,1),(257,-1),(259,1),
   (197,-1),(205,1),(217,1),(227,-1),(193,-1),(215,1)]
def tail : List ℕ := [167,173,179,229,239,263]
def readings (T : ℕ) := tail.map fun d =>
  ((removed.map fun v => if d*v.1 ≤ T then -v.2 else 0) : List ℤ).sum
def terminal := (tail.map fun d =>
  (tail.map fun e => if d < e then (if 34656 < d*e ∧ d*e ≤ 46208 then 2 else 1) else 0).sum).sum
def layer (s t : List (ℕ × ℤ)) (T : ℕ) :=
  (t.map fun u => (s.map fun v => if u.1*v.1 ≤ T then u.2*v.2 else 0).sum).sum
theorem example23104 :
    (removed.map Prod.fst ++ tail).Nodup ∧
    layer (removed.take 22) ((removed.drop 22).take 4) 46208 = 1 ∧
    layer (removed.take 22) ((removed.drop 22).take 4) 34656 = 0 ∧
    layer (removed.take 26) (removed.drop 26) 46208 = 0 ∧
    layer (removed.take 26) (removed.drop 26) 34656 = 1 ∧
    readings 46208 = [0,0,1,3,1,0] ∧ readings 34656 = [1,3,1,0,0,0] ∧
    (readings 46208).sum = 5 ∧ (readings 34656).sum = 5 ∧ terminal = 23 ∧
    2 + 5 + 5 + terminal > removed.length + tail.length ∧
    2 + terminal ≤ removed.length + tail.length := by decide +kernel
#print axioms example23104
end PhaseLock
