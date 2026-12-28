import D55Dynamics
open D55Dynamics ArithmeticFunction Finset
namespace Restrict55
noncomputable section
def cut (p n : ℕ) : ℤ := if p ∣ n then 0 else moebius n
def M (x : ℕ) : ℤ := ∑ n ∈ Ioc 0 x, moebius n

lemma prime_factor (p n : ℕ) (hp : p.Prime) :
    moebius (p*n) = -cut p n := by
  by_cases hd : p ∣ n
  · have hn : ¬Squarefree (p*n) := by
      intro hs
      exact hp.ne_one (Nat.isUnit_iff.mp (hs p (mul_dvd_mul_left p hd)))
    simp [cut,hd,moebius_eq_zero_of_not_squarefree hn]
  · rw [isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hd),
      moebius_apply_prime hp]
    simp [cut,hd]

lemma weight (n : ℕ) : bandWeight n = if 2 ∣ n then 0 else cut 3 n := by
  have he : n.Coprime 6 ↔ ¬2 ∣ n ∧ ¬3 ∣ n := by
    rw [show 6 = 2*3 by decide,Nat.coprime_mul_iff_right,
      Nat.coprime_comm (m := 2), Nat.coprime_comm (m := 3),
      Nat.prime_two.coprime_iff_not_dvd,Nat.prime_three.coprime_iff_not_dvd]
  by_cases hs : Squarefree n
  · simp only [bandWeight,he,hs,true_and,cut]
    split_ifs <;> simp_all
  · simp [bandWeight,hs,cut,moebius_eq_zero_of_not_squarefree hs]

theorem step (x : ℕ) : V (x+1) - V x = cut 3 (x+1) := by
  rw [V_step_exact,weight]
  simp only [even_iff_two_dvd]
  by_cases hd : 2 ∣ x+1
  · rw [ite_eq_left hd,ite_eq_left hd,zero_sub,weight]
    obtain ⟨m,hm⟩ := hd
    rw [hm,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have h3 : 3 ∣ 2*m ↔ 3 ∣ m := by rw [Nat.prime_three.dvd_mul]; simp
    unfold cut
    simp only [prime_factor 2 m Nat.prime_two,h3,cut]
    split_ifs <;> simp_all
  · simp [hd]

theorem bridge (x : ℕ) : M x = V x - V (x/3) := by
  induction x with
  | zero => simp [M]
  | succ x ih =>
    have hm : M (x+1) = M x + moebius (x+1) := sum_Ioc_succ_top (Nat.zero_le x) _
    rw [hm,ih]
    have hx := step x
    by_cases hd : 3 ∣ x+1
    · have h1 : x+1 = 3*(x/3+1) := by omega
      have h2 : (x+1)/3 = x/3+1 := by omega
      have h3 : cut 3 (x+1) = 0 := by simp [cut,hd]
      have h4 := step (x/3)
      rw [h2,show moebius (x+1) = -cut 3 (x/3+1) by
        rw [h1,prime_factor _ _ Nat.prime_three]]
      omega
    · have h2 : (x+1)/3 = x/3 := by omega
      have h3 : cut 3 (x+1) = moebius (x+1) := by simp [cut,hd]
      rw [h2]
      omega
#print axioms bridge
end
end Restrict55
