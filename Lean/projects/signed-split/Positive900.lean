import Fiber900
namespace Fiber900
def obs (x : H) := (x.t,x.a.natAbs,x.b.natAbs)
def budget (x : H) := x.a.natAbs+x.b.natAbs
theorem upper (x : H) : (target x).natAbs ≤ budget x := by
  unfold budget target
  omega
theorem strictIff (x : H) : (target x).natAbs < budget x ↔
    (0 < x.a ∧ 0 < x.b) ∨ (x.a < 0 ∧ x.b < 0) := by
  unfold budget target
  omega
theorem sharp (x : H) : ∃ y : H, obs y = obs x ∧ (target y).natAbs = budget x := by
  have ha := x.ok.2.1
  have hb := x.ok.2.2
  simp [grid] at ha hb
  refine ⟨⟨x.t,x.a.natAbs,-(x.b.natAbs:Int),x.ok.1,?_,?_⟩,?_⟩
  all_goals simp [grid,obs,target,budget] <;> omega
theorem incompatible : obs plus = obs tie ∧ target plus = 2 ∧ target tie = 0 := by decide
#print axioms upper
#print axioms strictIff
#print axioms sharp
#print axioms incompatible
end Fiber900
