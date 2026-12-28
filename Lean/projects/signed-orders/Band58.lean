import Mean58
open Finset ArithmeticFunction Wheel57 Mean58 Order58
namespace Band58
noncomputable section

def mask (A n : ℕ) : ℤ := if n.Coprime A then 1 else 0

theorem decompose (A B x : ℕ) (hb : B ≠ 0) (hc : B.Coprime A) :
    M A x = M (B*A) x + echoes (B*A) B x := by
  have h := resolution (mask A) B x hb (fun _ => 1)
  have he : readout (mask A) B x (fun _ => 1) = M A x := by
    unfold readout M
    apply sum_congr rfl
    intro n _
    by_cases c : n.Coprime A <;> simp [w, mask,c]
  rw [he] at h
  rw [h]
  trans ∑ d ∈ B.divisors, moebius d * M (B*A) (x/d)
  · apply sum_congr rfl
    intro d hd
    congr 1
    unfold rough M
    apply sum_congr rfl
    intro n _
    have c := hc.of_dvd_left (Nat.mem_divisors.mp hd).1
    simp only [mask,w,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,mul_one]
    split_ifs <;> simp_all
  · rw [← add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨one_dvd B,hb⟩),moebius_apply_one,one_mul,Nat.div_one]
    rfl

theorem original (x : ℕ) : M 6 x - M 6 (x/2) = M 3 x :=
  (insert_prime 3 x 2 Nat.prime_two (by decide)).symm

theorem aggregate (B x : ℕ) (hb : 1 < B) (hx : B ≤ x) (hc : B.Coprime 3) :
    avgSum (B*3) x (fun t => M 6 t - M 6 (t/2)) = 0 := by
  have h := opposite (B*3) B x hb hx
  unfold avgSum at *
  simp_rw [original, decompose 3 B _ (by omega) hc]
  rw [sum_add_distrib,h.1,h.2]
  decide

#print axioms decompose
#print axioms original
#print axioms aggregate
end
end Band58
