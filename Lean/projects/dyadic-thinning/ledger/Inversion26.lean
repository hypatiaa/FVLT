import Incidence24
import LayerTail24
open Finset ArithmeticFunction Disp23 Disp24
namespace Disp26
def edge (X r i : ℕ) := band X i * band X (i+r)
def raw (X r d : ℕ) : ℤ := ∑ i ∈ range (X-X/2-r),
  if d ∣ X/2+1+i then edge X r i else 0
def part (X r : ℕ) (s : Finset ℕ) := ∑ d ∈ s, moebius d * raw X r d
def low (X r D : ℕ) := part X r (r.divisors.filter (· ≤ D))
def high (X r D : ℕ) := part X r (r.divisors.filter (fun d => ¬ d ≤ D))
theorem exactSplit (X r D : ℕ) (hr : 0 < r) :
    layer X r 1 = low X r D + high X r D := by
  unfold low high part
  rw [sum_filter_add_sum_filter_not]
  unfold layer raw
  simp only [mul_sum]
  rw [sum_comm (s := r.divisors)]
  apply sum_congr rfl
  intro i _
  let n := X/2+1+i
  have iden : (∑ d ∈ r.divisors, if d ∣ n then moebius d else 0) =
      if n.gcd r = 1 then (1:ℤ) else 0 := by
    have e : r.divisors.filter (fun d => d ∣ n) = (n.gcd r).divisors := by
      ext d
      simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
      have p := (Nat.gcd_pos_of_pos_right n hr).ne'
      have q := hr.ne'
      tauto
    rw [← sum_filter,e,← coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  have z := congrArg (fun a : ℤ => a * edge X r i) iden
  simp only [sum_mul] at z
  refine Eq.trans ?_ (z.symm.trans ?_)
  · unfold edge
    change (if n.gcd r = 1 then _ else _) = _
    split <;> simp
  · apply sum_congr rfl
    intro d _
    change _ = _ * (if d ∣ n then _ else _)
    split <;> simp
theorem rawCap (X r d : ℕ) : |raw X r d| ≤ ((X/d:ℕ):ℤ) := by
  unfold raw
  rw [← sum_filter]
  let s := (range (X-X/2-r)).filter fun i => d ∣ X/2+1+i
  have hc := multiples d X s (fun i => X/2+1+i) (by intro a b; simp) (by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have l := mem_range.mp a
    exact ⟨by omega,by omega,b⟩)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ s, (1:ℤ) := by
      apply sum_le_sum
      intro i _
      unfold edge band
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (unitC _)).trans (unitC _)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_one]; exact Int.ofNat_le.mpr hc
theorem energySplit (X H D : ℕ) (hh : 0 < H) :
    energy X H 1 = (∑ r ∈ shifts H, low X r D ^ 2) +
      (∑ r ∈ shifts H, high X r D ^ 2) + 2 * ∑ r ∈ shifts H, low X r D * high X r D := by
  unfold energy
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  rw [exactSplit X r D (hh.trans_le (mem_Ico.mp (mem_filter.mp hr).1).1)]
  ring
#print axioms exactSplit
#print axioms rawCap
#print axioms energySplit
end Disp26
