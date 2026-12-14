import Route
import Mathlib.Data.Rat.Defs

namespace Serena.Arithmetic

structure Walk where
  start : ℕ
  wheel : ℕ
  tooth : ℕ
  steps : List ℕ
  positive : 0 < wheel

def plan (t d : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if d = t then [] else
    let p := firstPrime d t
    p :: plan t (d*p) n

def finish (d : ℕ) : List ℕ → ℕ
  | [] => d
  | p :: ps => finish (d*p) ps

def ticks (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => d + ticks (d*p) ps

def Legal (t d : ℕ) : List ℕ → Prop
  | [] => d = t
  | p :: ps => Nat.Prime p ∧ d*p ∣ t ∧ Legal t (d*p) ps

theorem planned {t d fuel : ℕ} (hd : 0 < d) (hv : d ∣ t) (ht : 0 < t)
    (bound : t ≤ d + fuel) :
    Legal t d (plan t d fuel) ∧ finish d (plan t d fuel) = t := by
  induction fuel generalizing d with
  | zero =>
    have e := Nat.le_antisymm (Nat.le_of_dvd ht hv) bound
    exact ⟨e,e⟩
  | succ n ih =>
    rw [plan]
    split
    · rename_i h; exact ⟨h,h⟩
    · rename_i h
      have step := legal_least hd (Nat.lt_of_le_of_ne (Nat.le_of_dvd ht hv) h) hv
      have tail := ih (Nat.lt_trans hd step.2.1) step.2.2.1
        (Nat.le_trans bound (by
          rw [Nat.add_succ, ← Nat.succ_add]
          exact Nat.add_le_add_right step.2.1 n))
      exact ⟨⟨step.1,step.2.2.1,tail.1⟩,tail.2⟩

def Walk.time (w : Walk) := ticks w.start w.steps
def Walk.residue (w : Walk) := w.time * w.tooth % w.wheel
def fraction (a b : ℕ) (hb : 0 < b) : ℚ :=
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hb
  ⟨.ofNat (a/g), b/g, (Nat.div_pos (Nat.gcd_le_right a hb) hg).ne',
    Nat.coprime_div_gcd_div_gcd hg⟩

theorem fraction_exact (a b : ℕ) (hb : 0 < b) :
    (fraction a b hb).num.natAbs * b = a * (fraction a b hb).den := by
  let g := a.gcd b
  change a/g * b = a * (b/g)
  calc
    _ = a/g * (g * (b/g)) := congrArg (fun x => a/g * x)
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
    _ = _ := by rw [← Nat.mul_assoc, Nat.div_mul_cancel (show g ∣ a from Nat.gcd_dvd_left a b)]

def Walk.turn (w : Walk) : ℚ := fraction w.residue w.wheel w.positive
theorem wrapped (w : Walk) : w.residue < w.wheel :=
  Nat.mod_lt _ w.positive

/-- One complete walk per frame. The final list is the ordered prime record. -/
def frame (w : Walk) := w.start :: w.wheel :: w.tooth :: w.steps
def recover : List ℕ → Option Walk
  | d :: q :: k :: ps => if h : 0 < q then some ⟨d,q,k,ps,h⟩ else none
  | _ => none

theorem roundtrip (w : Walk) : recover (frame w) = some w := by
  cases w with
  | mk d q k ps h => simp [frame, recover, h]

def square (k : ℕ) (b : Bool) : Walk :=
  ⟨120,35,k,if b then [2,3] else [3,2],by decide⟩

theorem sample :
    plan 720 120 2 = [2,3] ∧
    (square 1 true).turn = fraction 2 7 (by decide) ∧
    (square 1 false).turn = fraction 5 7 (by decide) ∧
    (square 7 true).turn = 0 ∧ (square 7 false).turn = 0 := by decide

theorem lost :
    ¬ ∃ decode : ℕ × ℚ → Bool, ∀ b,
      decode (finish 120 (square 7 b).steps, (square 7 b).turn) = b := by
  rintro ⟨f,h⟩
  have a := h true
  have b := h false
  rw [sample.2.2.2.1] at a
  rw [sample.2.2.2.2] at b
  exact Bool.noConfusion (a.symm.trans b)

#print axioms plan
#print axioms finish
#print axioms ticks
#print axioms Legal
#print axioms planned
#print axioms Walk.time
#print axioms Walk.residue
#print axioms fraction
#print axioms fraction_exact
#print axioms Walk.turn
#print axioms wrapped
#print axioms frame
#print axioms recover
#print axioms roundtrip
#print axioms square
#print axioms sample
#print axioms lost
end Serena.Arithmetic
