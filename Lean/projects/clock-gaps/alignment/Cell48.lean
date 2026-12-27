import Gate43
open ArithmeticFunction Rect43
namespace Cell48
def fast (n : ℕ) : ℤ := if n.primeFactorsList.Nodup then (-1)^n.primeFactorsList.length else 0
theorem correct {n : ℕ} (hn : n ≠ 0) : fast n = moebius n := by
  unfold fast
  by_cases h : Squarefree n
  · rw [ite_eq_left ((Nat.squarefree_iff_nodup_primeFactorsList hn).mp h), moebius_apply_of_squarefree h]
    rfl
  · rw [ite_eq_right (mt (Nat.squarefree_iff_nodup_primeFactorsList hn).mpr h)]
    simp [moebius,h]
def start (m : ℕ) := 4096+8*m+3
def term (k m : ℕ) : ℤ :=
  let a := start m
  let b := a+2
  if (a*b).Coprime 6 && a.Coprime b &&
     ((a.primeFactorsList ++ b.primeFactorsList).filter (· ≤ 8)).length == k
  then fast a * fast b else 0
def total (k : ℕ) := ((List.range 128).map (term k)).sum
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
theorem cell : total 0 = 4 ∧ total 1 = 1 := by decide +kernel
#print axioms cell
theorem local_gain : total 0 * total 1 = 4 ∧ (total 0 + total 1)^2 - total 0^2 = 9 := by
  rw [cell.1, cell.2]
  decide
theorem signs : term 0 125 = 1 ∧ term 1 98 = 1 ∧ term 1 107 = -1 ∧
    ((start 98)*(start 98+2)).primeFactorsList.filter (· ≤ 8) = [5] ∧
    ((start 107)*(start 107+2)).primeFactorsList.filter (· ≤ 8) = [5] := by decide +kernel
#print axioms correct
#print axioms local_gain
#print axioms signs
end Cell48
