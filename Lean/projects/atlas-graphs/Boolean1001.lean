import Divisor24
namespace Boolean1001
abbrev Bits := Bool × Bool × Bool
def value (b : Bits) : ℕ :=
  (if b.1 then 7 else 1) * (if b.2.1 then 11 else 1) * (if b.2.2 then 13 else 1)
def step (x y : Bits) : Bool :=
  ((!x.1 && y.1) && x.2 == y.2) ||
  (x.1 == y.1 && !x.2.1 && y.2.1 && x.2.2 == y.2.2) ||
  (x.1 == y.1 && x.2.1 == y.2.1 && !x.2.2 && y.2.2)
theorem distinct : ∀ x y : Bits, value x = value y → x = y := by decide +kernel
theorem into : ∀ x : Bits, value x ∣ 1001 := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
theorem onto (d : ℕ) (h : d ∣ 1001) : ∃ x : Bits, value x = d := by
  have all : ∀ n : Fin 1002, n.val ∣ 1001 → ∃ x : Bits, value x = n.val := by decide +kernel
  exact all ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ h
theorem order : ∀ x y : Bits, value x ∣ value y ↔
    (x.1 = true → y.1 = true) ∧ (x.2.1 = true → y.2.1 = true) ∧
    (x.2.2 = true → y.2.2 = true) := by decide +kernel
theorem cube : ∀ x y : Bits, step x y = true ↔ Grid43.primeEdge (value x) (value y) := by
  decide +kernel
#print axioms distinct
#print axioms into
#print axioms onto
#print axioms order
#print axioms cube
end Boolean1001
