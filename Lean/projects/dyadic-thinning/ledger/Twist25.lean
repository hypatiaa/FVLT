import Layers24
open Finset Disp23 Disp24
namespace Disp25
def twist (n : ℕ) : ℤ := if n%3=1 then 1 else -1
def phase (r : ℕ) : ℤ := if r%3=0 then 1 else -1
theorem edge (n r : ℕ) :
    (twist n*c n)*(twist (n+r)*c (n+r)) = phase r*(c n*c (n+r)) := by
  have vanish (m : ℕ) (h : m%3=0) : c m = 0 := by
    have hn : ¬ m.Coprime 6 := by
      intro a
      have b : 3 ∣ m.gcd 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by decide)
      rw [a.gcd_eq_one] at b
      contradiction
    simp [c,hn]
  by_cases x : n%3=0
  · simp [vanish n x]
  by_cases y : (n+r)%3=0
  · simp [vanish _ y]
  have h : twist n * twist (n+r) = phase r := by
    unfold twist phase
    split_ifs <;> first | norm_num; done | omega
  rw [← h]; ring
def twisted (X r g : ℕ) : ℤ :=
  ∑ i ∈ range (X-X/2-r), if (X/2+1+i).gcd r = g then
    (twist (X/2+1+i)*band X i)*(twist (X/2+1+i+r)*band X (i+r)) else 0
theorem layerTwist (X r g : ℕ) : twisted X r g = phase r * layer X r g := by
  unfold twisted layer band
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Nat.add_assoc (X/2+1) i r, edge]
  split <;> simp
theorem energyTwist (X H g : ℕ) :
    ∑ r ∈ shifts H, twisted X r g ^ 2 = energy X H g := by
  unfold energy
  apply sum_congr rfl
  intro r _
  rw [layerTwist,mul_pow]
  have h : phase r ^ 2 = 1 := by unfold phase;split <;> norm_num
  rw [h,one_mul]
#print axioms edge
#print axioms layerTwist
#print axioms energyTwist
end Disp25
