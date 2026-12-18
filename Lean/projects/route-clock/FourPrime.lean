import Inheritance

namespace RouteWitness.Unrestricted

/-- Signed differences matter when a < c. The clock itself is natural-valued. -/
theorem four_prime_identity (a b c d : Nat) :
    clock 1 [a,b,c,d] = clock 1 [c,b,d,a] ↔
    ((a : Int) - c) * (b + 1) = (b : Int) * c * ((d : Int) - a) := by
  simp only [clock, Nat.one_mul, Nat.add_zero]
  rw [← Int.ofNat_inj]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  constructor <;> intro h <;> grind

/-- A collision must involve distinct words. Entries within a word may repeat. -/
theorem four_prime_collision {a b c d : Nat}
    (pa : Prime a) (pb : Prime b) (pc : Prime c) (pd : Prime d)
    (ne : [a,b,c,d] ≠ [c,b,d,a])
    (e : ((a : Int) - c) * (b + 1) = (b : Int) * c * ((d : Int) - a)) :
    Bad (a*b*c*d) := by
  refine ⟨[a,b,c,d],[c,b,d,a],?_,?_,?_,?_,(four_prime_identity a b c d).mpr e,ne⟩
  · simp [Factors,pa,pb,pc,pd]
  · simp [Factors,pa,pb,pc,pd]
  · simp only [List.prod_cons,List.prod_nil,Nat.mul_one,Nat.mul_assoc]
  · simp only [List.prod_cons,List.prod_nil,Nat.mul_one]
    ac_rfl

theorem parameter_family {a b c d m n : Nat}
    (pa : Prime a) (pb : Prime b) (pc : Prime c) (pd : Prime d)
    (hm : 0 < m) (ha : a = c + m*b) (hc : b+1 = n*c) (hd : d = a + m*n) :
    Bad (a*b*c*d) := by
  apply four_prime_collision pa pb pc pd
  · intro eq
    have u := (List.cons.inj eq).1
    have v := Nat.mul_pos hm (show 0 < b by have := pb.1; omega)
    omega
  · have x : (a : Int) - c = (m : Int)*b := by rw [ha]; simp; omega
    have y : (d : Int) - a = (m : Int)*n := by rw [hd]; simp; omega
    have z : (b : Int)+1 = (n : Int)*c := by omega
    rw [x,y,z]
    ac_rfl

theorem odd3315 : Bad 3315 :=
  parameter_family (a:=13) (b:=5) (c:=3) (d:=17) (m:=2) (n:=2)
    (test_sound (by decide)) (test_sound (by decide))
    (test_sound (by decide)) (test_sound (by decide)) (by decide) rfl rfl rfl

/-- If both subtractions were truncated on naturals, this would be a false match. -/
theorem truncated_counterexample :
    ((3 : Nat)-5)*(7+1) = 7*5*(2-3) ∧ clock 1 [3,7,5,2] ≠ clock 1 [5,7,2,3] := by
  decide +kernel

#print axioms truncated_counterexample
#print axioms four_prime_identity
#print axioms four_prime_collision
#print axioms parameter_family
#print axioms odd3315
end RouteWitness.Unrestricted
