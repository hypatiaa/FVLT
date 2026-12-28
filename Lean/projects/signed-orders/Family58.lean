import Threshold58
open Order58 ArithmeticFunction
namespace Family58
noncomputable section
def pos (W n : ℕ) := W / n.gcd W % ord W n
theorem coordinates :
    ord (Nat.factorial 16) 4199 = 323 ∧ ord (Nat.factorial 16) 7315 = 19 ∧
    pos (Nat.factorial 17) 4199 = 8 ∧ pos (Nat.factorial 17) 7315 = 4 := by
  unfold pos ord
  decide

lemma exactOrder (m W d : ℕ) (hw : 0 < W) (hd : d ∣ W) (hc : m.Coprime W) :
    ord W (m*d) = m := by
  have cd := hc.of_dvd_right (Nat.div_dvd_of_dvd hd)
  have e := Nat.gcd_mul_left d m (W/d)
  rw [Nat.mul_div_cancel' hd, cd.gcd_eq_one, Nat.mul_one,Nat.mul_comm d m] at e
  rw [ord,e]
  exact Nat.mul_div_cancel m (Nat.pos_of_dvd_of_pos hd hw)

theorem family (m : ℕ) (hm : 0 < m) (hc : m.Coprime (Nat.factorial 17)) :
    m*385/2 < m*221 ∧ m*221 ≤ m*385 ∧
    (m*221).Coprime 6 ∧ (m*385).Coprime 6 ∧
    ord (Nat.factorial 17) (m*221) = m ∧ ord (Nat.factorial 17) (m*385) = m ∧
    moebius (m*221) = moebius m ∧ moebius (m*385) = -moebius m := by
  have c6 := hc.of_dvd_right (by decide : 6 ∣ Nat.factorial 17)
  have da : 221 ∣ Nat.factorial 17 := by decide
  have db : 385 ∣ Nat.factorial 17 := by decide
  refine ⟨by omega,by omega,c6.mul_left (by decide),c6.mul_left (by decide),
    exactOrder m _ _ (by decide) da hc, exactOrder m _ _ (by decide) db hc, ?_, ?_⟩
  · rw [isMultiplicative_moebius.map_mul_of_coprime (hc.of_dvd_right da)]
    change moebius m * moebius (13*17) = _
    simp (disch := decide) only [isMultiplicative_moebius.map_mul_of_coprime, moebius_apply_prime]
    ring
  · rw [isMultiplicative_moebius.map_mul_of_coprime (hc.of_dvd_right db)]
    change moebius m * moebius (5*(7*11)) = _
    simp (disch := decide) only [isMultiplicative_moebius.map_mul_of_coprime, moebius_apply_prime]
    ring
#print axioms family
#print axioms coordinates
end
end Family58
