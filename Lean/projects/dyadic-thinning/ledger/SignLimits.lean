import ClockSign
namespace ClockSign
theorem identicalInterval (p c d m : ℤ) (hp : UnitSign p) (hc : UnitSign c)
    (hd : UnitSign d) (hm : m ≠ 0) :
    (-p)*d*m = -(p*c*m) ↔ c = d := by
  rcases hp with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hd with rfl|rfl <;> simp <;> omega
theorem ambiguous {α : Type} (f : α → Bool) (u v : α) (h : u = v)
    (y z : Bool) (ne : y ≠ z) : f u ≠ y ∨ f v ≠ z := by
  by_cases a : f u = y
  · right; rw [← h, a]; exact ne
  · exact Or.inl a
theorem specimen :
    (36 : ℤ)*(-19) < 0 ∧ (36 : ℤ)*18 > 0 ∧
    (7:ℕ)/36 = 32/36 ∧ (32:ℕ)/36 = 33/36 := by decide
#print axioms identicalInterval
#print axioms ambiguous
#print axioms specimen
end ClockSign
