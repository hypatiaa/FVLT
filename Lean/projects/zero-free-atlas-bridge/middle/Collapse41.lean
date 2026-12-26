import Parity40
open Finset ArithmeticFunction Occupation
namespace Endpoint
noncomputable section
def sqfreeAF : ArithmeticFunction ℤ where
  toFun n := if Squarefree n then 1 else 0
  map_zero' := by simp

def sqMoebiusAF : ArithmeticFunction ℤ where
  toFun n := if n ≠ 0 ∧ Nat.sqrt n * Nat.sqrt n = n then moebius (Nat.sqrt n) else 0
  map_zero' := by simp

lemma square_collapse : sqfreeAF = sqMoebiusAF * (zeta : ArithmeticFunction ℤ) := by
  ext n
  rw [coe_mul_zeta_apply]
  by_cases e : n = 0
  · simp [e]
  change (if Squarefree n then (1 : ℤ) else 0) = _
  rw [← selector (X := n) (Nat.pos_of_ne_zero e) le_rfl]
  have sub : (roots n n).image (fun r => r*r) ⊆ n.divisors := by
    intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨by simpa [sq] using (root_mem (Nat.pos_of_ne_zero e) le_rfl).mp hr,e⟩
  rw [← sum_subset sub (f := sqMoebiusAF) (by
    intro d hd he
    have h : ¬(d ≠ 0 ∧ d.sqrt*d.sqrt = d) := by
      intro a
      apply he
      refine mem_image.mpr ⟨d.sqrt,(root_mem (Nat.pos_of_ne_zero e) le_rfl).mpr ?_,a.2⟩
      rw [sq,a.2]
      exact Nat.dvd_of_mem_divisors hd
    change (if d ≠ 0 ∧ d.sqrt*d.sqrt = d then moebius d.sqrt else 0) = _
    simp [h])]
  have inj : Function.Injective (fun r : ℕ => r*r) := by
    intro i j h
    simpa using congrArg Nat.sqrt h
  rw [sum_image inj.injOn]
  apply sum_congr rfl
  intro r hr
  have pos : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
  change moebius r = if r*r ≠ 0 ∧ (r*r).sqrt*(r*r).sqrt = r*r then moebius (r*r).sqrt else 0
  simp [pos.ne']

theorem collapse : sqfreeAF * moebius = sqMoebiusAF := by
  rw [square_collapse,mul_assoc,coe_zeta_mul_moebius,mul_one]
#print axioms collapse
end
end Endpoint
