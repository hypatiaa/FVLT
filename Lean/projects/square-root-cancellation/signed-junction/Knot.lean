import Init.Omega
namespace Knot2587
def C (n : Nat) : Int := ↑((n+5)/6) + ↑((n+1)/6)
def D (n : Nat) := C n - C (n/2)
def a (i : Nat) := D (i/3) - 2*D (i/6)
def b (i : Nat) := D (i/2) - 3*D (i/6)
theorem c6 (n : Nat) : C (n+6) = C n + 2 := by unfold C; omega
theorem d12 (n : Nat) : D (n+12) = D n + 2 := by
 unfold D
 rw [show (n+12)/2 = n/2+6 by omega,show n+12 = n+6+6 by omega,c6,c6,c6]; omega
theorem period (i : Nat) : a (i+72) = a i ∧ b (i+72) = b i := by
 unfold a b
 rw [show (i+72)/3=i/3+12+12 by omega,show (i+72)/6=i/6+12 by omega,show (i+72)/2=i/2+12+12+12 by omega]
 simp only [d12]; omega
theorem table : ∀ i : Fin 72, 0 ≤ a i.val * b i.val ∧ -5 ≤ a i.val + b i.val ∧ a i.val + b i.val ≤ 5 := by decide
theorem align (i : Nat) : 0 ≤ a i * b i ∧ -5 ≤ a i + b i ∧ a i + b i ≤ 5 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 72
    · exact table ⟨i,h⟩
    · have e := period (i-72)
      rw [Nat.sub_add_cancel (by omega : 72 ≤ i)] at e
      rw [e.1,e.2]
      exact ih (i-72) (by omega)
#print axioms align
end Knot2587
