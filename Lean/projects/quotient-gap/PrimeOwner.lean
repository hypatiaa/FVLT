import PrimeHits
open Finset GramLift Pulse
namespace PrimeWalk
noncomputable section

def byPrime (q : ℕ → ℕ) (i : ℕ) : ℝ :=
  if i.Coprime 6 then GramStrip.mu (q i * 6) (i / q i) else 0

theorem independent {q : ℕ → ℕ} {i : ℕ} (hi : 1 < i)
    (hp : (q i).Prime) (hd : q i ∣ i) : byPrime q i = parent i := by
  by_cases hc : i.Coprime 6
  · have e := GramStrip.primeFlip hp (hc.of_dvd_left hd) (i / q i)
    rw [Nat.div_mul_cancel hd] at e
    change f i = -GramStrip.mu (q i * 6) (i / q i) at e
    unfold byPrime
    rw [ite_eq_left hc]
    linarith [flip hi]
  · simp [byPrime,parent,hc]

theorem total (n : ℕ) (hn : 1 ≤ n) (h : ℝ) (q : ℕ → ℕ)
    (hQ : ∀ i ∈ band n 1, (q i).Prime ∧ q i ∣ i) :
    (∑ i ∈ band n 1, byPrime q i * remn n h (i-1)) = work n h := by
  apply sum_congr rfl
  intro i hi
  have a : n < i := by simpa [band] using (mem_Ioc.mp hi).1
  rw [independent (by omega : 1 < i) (hQ i hi).1 (hQ i hi).2]

theorem noReuse (n : ℕ) (hn : 1 ≤ n) (h : ℝ) (q : ℕ → ℕ)
    (hQ : ∀ i ∈ band n 1, (q i).Prime ∧ q i ∣ i) (s : ℕ → Prop) [DecidablePred s] :
    (∑ i ∈ (band n 1).filter (fun i => s (q i)), byPrime q i * remn n h (i-1)) +
    (∑ i ∈ (band n 1).filter (fun i => ¬s (q i)), byPrime q i * remn n h (i-1)) =
    work n h := by
  rw [sum_filter_add_sum_filter_not, total n hn h q hQ]

theorem converse (n h : ℕ) (hn : 1 ≤ n) (hh : 0 < h) {C : ℝ}
    (size : (h:ℝ)^2 ≤ 4*n) (hc : (count n h:ℝ)*(h:ℝ)^2 ≤ C*n) :
    -((C+4)/2)*n ≤ work n h := by
  have b := bound n (show 0 < (h:ℝ) by positivity) (top n)
  have r := pow_le_pow_left₀ (abs_nonneg _) b.le 2
  rw [sq_abs] at r
  have d : 0 ≤ diag n := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith [identity n h hn hh]
end
#print axioms independent
#print axioms total
#print axioms noReuse
#print axioms converse
end PrimeWalk
