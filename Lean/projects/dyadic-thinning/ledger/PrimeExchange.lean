import VernierTransfer
open ArithmeticFunction
namespace VernierFold
theorem exchange (d a b p q t n m : ℕ)
    (hp : p.Prime) (hq : q.Prime) (cp : p.Coprime t) (cq : q.Coprime t)
    (ca : a.Coprime (p*t)) (cb : b.Coprime (q*t))
    (eq : moebius a = moebius b) (same : phase n = phase m)
    (flip : clock n = -clock m) (i : ℕ) :
    (if phase n = i then moebius d * clock n * moebius (a*(p*t)) else 0) +
    (if phase m = i then moebius d * clock m * moebius (b*(q*t)) else 0) = 0 := by
  rw [same, StopRule.stripped _ _ ca, StopRule.stripped _ _ cb,
      StopRule.stripped _ _ cp, StopRule.stripped _ _ cq,
      moebius_apply_prime hp, moebius_apply_prime hq,eq,flip]
  split <;> ring

theorem witness :
    let N := 6*((100003^2+2)/3:ℕ)
    N/(5051*40837) = 96 ∧ N/(5051*82507) = 47 ∧
    phase 96 = phase 47 ∧ clock 96 = -clock 47 ∧
    clock 96 * moebius 40837 + clock 47 * moebius 82507 = 2 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have p : Nat.Prime 82507 := by norm_num
  have q : Nat.Prime 97 := by norm_num
  have w : Nat.Prime 421 := by norm_num
  rw [show (40837:ℕ) = 97*421 by decide, StopRule.stripped 97 421 (by decide),
    moebius_apply_prime p,moebius_apply_prime q,moebius_apply_prime w]
  decide
#print axioms exchange
#print axioms witness
end VernierFold
