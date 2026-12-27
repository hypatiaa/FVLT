import Mathlib
namespace Exchange
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
def x (k : ℕ) := (k*k+2)/3
def ok (n : ℕ) : Bool := n > 1 && n.gcd 6 == 1 && n.primeFactorsList.Nodup
def packet (k d : ℕ) : List ℕ :=
  ((List.range' (d+1) (2*x k/d - d))).filter fun e =>
    ok e && e ≤ k && k < d*e && 6*x k/(d*e) == 3 && 3 < e
def weight (n : ℕ) : ℤ := (-1 : ℤ)^n.primeFactorsList.length
def part (v : List ℕ) (small : Bool) :=
  ((v.filter fun n => decide (n.primeFactorsList.length ≤ 2) == small).map weight).sum

theorem reinforce : ok 379 = true ∧ 78*468 ≤ 100*379 ∧
    packet 468 379 = [383,385] ∧ Nat.gcd 383 385 = 1 ∧
    part [383,385] true = -1 ∧ part [383,385] false = -1 := by decide +kernel
theorem offset : ok 449 = true ∧ 78*554 ≤ 100*449 ∧
    packet 554 449 = [451,455] ∧ Nat.gcd 451 455 = 1 ∧
    part [451,455] true = 1 ∧ part [451,455] false = -1 := by decide +kernel

theorem noExchange {i j : ℕ} (cop : Nat.gcd i j = 1)
    (size : 2 < j.primeFactorsList.length) :
    ¬ ∃ a p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      ((i = a*p*q ∧ j = a*r) ∨ (j = a*p*q ∧ i = a*r)) := by
  rintro ⟨a,p,q,r,hp,hq,hr,h⟩
  have one : a = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← cop]
    apply Nat.dvd_gcd <;> rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [mul_assoc]
  subst a
  rcases h with ⟨_,rfl⟩|⟨rfl,_⟩
  · simp [Nat.primeFactorsList_prime hr] at size
  · rw [one_mul, (Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).length_eq] at size
    simp [Nat.primeFactorsList_prime hp,Nat.primeFactorsList_prime hq] at size

theorem obstruction : ¬ ∃ a p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      ((451 = a*p*q ∧ 455 = a*r) ∨ (455 = a*p*q ∧ 451 = a*r)) :=
  noExchange (by decide +kernel) (by decide +kernel)
#print axioms reinforce
#print axioms offset
#print axioms obstruction
end Exchange
