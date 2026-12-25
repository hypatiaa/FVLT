import Fold29
import Mathlib.Analysis.Complex.Basic
open Balance29 ComplexConjugate
namespace Cubic30
noncomputable def mode (z a b c : ℂ) := a + z*b + z^2*c

theorem twoModes (z : ℂ) (hz : z^2+z+1=0) (hc : conj z = z^2)
    (a b c : ℤ) :
    ((a+b+c:ℤ):ℂ)^2 + 2 * (Complex.normSq (mode z a b c):ℂ)
      = 3 * ((a:ℂ)^2 + (b:ℂ)^2 + (c:ℂ)^2) := by
  have h3 : z^3=1 := by linear_combination (z-1)*hz
  have h4 : (z^2)^2=z := by linear_combination z*h3
  rw [← Complex.mul_conj]
  unfold mode
  push_cast
  simp only [map_add,map_mul,map_pow,map_intCast,hc,h4]
  linear_combination ((a:ℂ)*b+(a:ℂ)*c+(b:ℂ)*c)*2*hz +
    (2*(b:ℂ)^2+2*(c:ℂ)^2)*h3 + 2*(b:ℂ)*c*h4

theorem actualModes (X : ℕ) (z : ℂ) (hz : z^2+z+1=0) (hc : conj z = z^2) :
    ((∑ n ∈ Finset.Ioc (X/2) X, Disp23.c n : ℤ):ℂ)^2 +
    2 * (Complex.normSq (mode z (folded (v X) 1) (folded (v X) 7) (folded (v X) 5)):ℂ)
    = 3 * ((folded (v X) 1:ℂ)^2 + (folded (v X) 7:ℂ)^2 + (folded (v X) 5:ℂ)^2) := by
  rw [← classes, foldMass, add_right_comm]
  exact twoModes z hz hc _ _ _
#print axioms twoModes
#print axioms actualModes
end Cubic30
