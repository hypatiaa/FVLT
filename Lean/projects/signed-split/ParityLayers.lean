import DivRows
namespace Garcia.Layers
open DivRows

-- Visible S, hidden C. Predicting C and adding S preserves both scores.
theorem scoreTransfer (s p c : Int) :
    (s+p-(s+c)).natAbs = (p-c).natAbs ∧
    (s+p-(s+c))^2 = (p-c)^2 := by
  rw [show s+p-(s+c) = p-c by omega]
  exact ⟨rfl,rfl⟩

theorem saving (s c : Int) :
    (s+c).natAbs < s.natAbs ↔
    (s < 0 ∧ 0 < c ∧ c < -2*s) ∨ (0 < s ∧ -2*s < c ∧ c < 0) := by omega

-- A frozen prediction is a function only of the visible data.
theorem ambiguity {X Y : Type} (view : X → Y) (hidden : X → Int)
    (x y : X) (same : view x = view y) (p : Y → Int) :
    (hidden x - hidden y).natAbs ≤
      (p (view x) - hidden x).natAbs + (p (view y) - hidden y).natAbs := by
  rw [same]
  omega

def layer (e f : Nat) := max (omegaCount e) (omegaCount f)
theorem layerSign (e f : Nat) (u : mu e ≠ 0) (v : mu f ≠ 0) :
    mu e * mu f = (-1:Int)^layer e f * (-1:Int)^(min (omegaCount e) (omegaCount f)) := by
  rw [signOf e u,signOf f v,← Int.pow_add,← Int.pow_add]
  unfold layer
  congr 1
  omega

-- Keep the median of the entire row. Assign pairs only after this step.
abbrev Cell := Nat × Nat × Int × Int
def cells (x h d : Nat) : List Cell :=
  let es := (List.range (h+1)).filter fun e =>
    d < e && h < d*e && mu e != 0 && K ((6*x/(d*e))%72) != 0
  es.zipIdx.map fun (e,i) =>
    let k := K ((6*x/(d*e))%72)
    (e,omegaCount e,k,mu e * (if i<es.length/2 then 1 else -1) * (k.natAbs:Int))
def selected (k : Nat) (shared : Bool) (r : List Cell) : Int :=
  (r.map fun (e,a,u,w) =>
    if e%6 != 1 then 0 else
    (r.map fun (f,b,v,z) =>
      if f%6 = 5 ∧ max a b = k ∧ u*v < 0 ∧ orbit (e%13) ≠ orbit (f%13) ∧
        decide (1 < Nat.gcd e f) = shared then w*z else 0).sum).sum
def subtotal (x h k : Nat) (shared : Bool) :=
  (((List.range (h+1)).filter fun d => mu d != 0).map fun d =>
    selected k shared (cells x h d)).sum
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
theorem reinforces :
    55^2 ≤ 3*1009 ∧ 3*1009 < 56^2 ∧
    subtotal 1009 55 2 true = 15 ∧ subtotal 1009 55 2 false = 91 := by decide +kernel
theorem overshoots :
    97^2 ≤ 3*3137 ∧ 3*3137 < 98^2 ∧
    subtotal 3137 97 2 true = -192 ∧ subtotal 3137 97 2 false = 859 := by decide +kernel
#print axioms reinforces
#print axioms overshoots
#print axioms scoreTransfer
#print axioms saving
#print axioms ambiguity
#print axioms layerSign
end Garcia.Layers
