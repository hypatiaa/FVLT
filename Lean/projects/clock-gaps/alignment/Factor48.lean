import Cell48
open ArithmeticFunction Rect43
namespace Factor48
theorem strip {p a b : ℕ} (hp : p.Prime) (ha : p.Coprime a) :
    moebius (p*a) * moebius b = -(moebius a * moebius b) := by
  rw [isMultiplicative_moebius.map_mul_of_coprime ha, moebius_apply_prime hp]
  ring
theorem singleton {p u t : ℕ} (hp : p.Prime) (hd : p ∣ u*(u+t))
    (h : Squarefree (u*(u+t))) (hc : u.Coprime (u+t)) :
    pairWeight t u = - moebius (u*(u+t)/p) := by
  let n := u*(u+t)
  have e : p*(n/p) = n := Nat.mul_div_cancel' hd
  have hh : p.Coprime (n/p) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    have hdiv : p*p ∣ n := e ▸ (mul_dvd_mul_left p d)
    exact hp.ne_one (Nat.isUnit_iff.mp (h p hdiv))
  unfold pairWeight
  rw [← isMultiplicative_moebius.map_mul_of_coprime hc]
  change moebius n = - moebius (n/p)
  calc
    _ = moebius (p*(n/p)) := congrArg _ e.symm
    _ = _ := by rw [isMultiplicative_moebius.map_mul_of_coprime hh, moebius_apply_prime hp, neg_one_mul]
#print axioms singleton
end Factor48
