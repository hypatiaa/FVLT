import Same58
open ArithmeticFunction Order58 Same58
namespace Threshold58
noncomputable section
theorem through16 {y x a b : ℕ} (hy : y ≤ 16)
    (sa : Squarefree a) (sb : Squarefree b) (ca : a.Coprime 6) (cb : b.Coprime 6)
    (la : x/2 < a) (ua : a ≤ x) (lb : x/2 < b) (ub : b ≤ x)
    (h : ord y.factorial a = ord y.factorial b) : moebius a = moebius b := by
  let d := a.gcd y.factorial
  let e := b.gcd y.factorial
  let m := ord y.factorial a
  have da : d ∣ a := Nat.gcd_dvd_left _ _
  have db : e ∣ b := Nat.gcd_dvd_left _ _
  have ha : m*d = a := Nat.div_mul_cancel da
  have hb : m*e = b := by
    change ord y.factorial a * e = b
    rw [h]
    exact Nat.div_mul_cancel db
  have s := same (m:=m) (x:=x) hy (Nat.gcd_dvd_right a _) (Nat.gcd_dvd_right b _)
    (sa.squarefree_of_dvd da) (sb.squarefree_of_dvd db) (ca.of_dvd_left da) (cb.of_dvd_left db)
    (by rwa [ha]) (by rwa [ha]) (by rwa [hb]) (by rwa [hb])
  have ra := isMultiplicative_moebius.map_mul_of_coprime
    (Nat.coprime_of_squarefree_mul (show Squarefree (m*d) by rwa [ha]))
  have rb := isMultiplicative_moebius.map_mul_of_coprime
    (Nat.coprime_of_squarefree_mul (show Squarefree (m*e) by rwa [hb]))
  rw [ha] at ra
  rw [hb] at rb
  rw [ra,rb,s]

theorem at17 :
    7315/2 < (4199:ℕ) ∧ (4199:ℕ) ≤ 7315 ∧
    Nat.Coprime 4199 6 ∧ Nat.Coprime 7315 6 ∧
    ord (Nat.factorial 17) 4199 = 19 ∧ ord (Nat.factorial 17) 7315 = 19 ∧
    moebius 4199 = -1 ∧ moebius 7315 = 1 := by
  have a : moebius 4199 = -1 := by
    change moebius (19*(13*17)) = -1
    simp (disch := decide) only [isMultiplicative_moebius.map_mul_of_coprime, moebius_apply_prime]
    decide
  have b : moebius 7315 = 1 := by
    change moebius (19*(5*(7*11))) = 1
    simp (disch := decide) only [isMultiplicative_moebius.map_mul_of_coprime, moebius_apply_prime]
    decide
  rw [a,b]
  unfold ord
  decide
#print axioms through16
#print axioms at17
end
end Threshold58
