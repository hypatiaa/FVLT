import TwoWire
namespace AtlasPairs.SupercharUnconditional.FixedHeight
open Finset
noncomputable section

theorem square_identity {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    wire (p*q) p + wire (p*q) q = wire (p*q) 1 + wire (p*q) (p*q) := by
  unfold wire allowed
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro a ha
  obtain ⟨ha1,ha2⟩ := mem_Ico.mp ha
  have hn : ¬ (p ∣ a ∧ q ∣ a) := by
    rintro ⟨h1,h2⟩
    exact (not_le_of_gt ha2) (Nat.le_of_dvd ha1
      (((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd h1 h2))
  simp only [Nat.coprime_mul_iff_right,
      show a.Coprime p ↔ ¬ p ∣ a from Nat.coprime_comm.trans hp.coprime_iff_not_dvd,
      show a.Coprime q ↔ ¬ q ∣ a from Nat.coprime_comm.trans hq.coprime_iff_not_dvd]
  have haone : a.Coprime 1 := Nat.coprime_one_right a
  split_ifs <;> first | ring1 | tauto

theorem square_cost {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    |wire (p*q) 1 - wire (p*q) (p*q)| ≤ 1/(p:ℝ) + 1/(q:ℝ) := by
  have e := prime_error hq.pos hp
  rw [Nat.mul_comm q p] at e
  have h := square_identity hp hq hne
  rw [show wire (p*q) 1 - wire (p*q) (p*q) =
    (wire (p*q) q - wire (p*q) (p*q)) + (wire (p*q) p - wire (p*q) (p*q)) by linarith]
  exact (abs_add_le _ _).trans (add_le_add e (prime_error hp.pos hq))

def balanced (K : ℝ) (m : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → m n = n ∨ (m n = 1 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    p < q ∧ n = p*q ∧ (q:ℝ) ≤ K*p)

theorem balanced_step {K : ℝ} (hk : 1 ≤ K) {m : ℕ → ℕ} (hm : balanced K m) (n : ℕ) :
    |wire (n+1) (m (n+1)) - (total (n+1) - total n)| ≤
    (K+1) * (2 * (Real.sqrt (n+1) - Real.sqrt n)) := by
  rw [step_wire]
  have hs := Real.sqrt_le_sqrt (show (n:ℝ) ≤ n+1 by linarith)
  have hk' : 0 < K+1 := by linarith
  rcases hm (n+1) (by omega) with he|⟨he,p,q,hp,hq,hlt,hprod,hbound⟩
  · rw [he,sub_self,abs_zero]; exact mul_nonneg hk'.le (by linarith)
  rw [he,hprod]
  apply (square_cost hp hq hlt.ne).trans
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hn : n+1 ≤ q^2 := by rw [sq]; exact hprod.le.trans (Nat.mul_le_mul_right _ hlt.le)
  have hr : Real.sqrt (n+1) ≤ q :=
    (Real.sqrt_le_iff.mpr ⟨hq'.le, by exact_mod_cast hn⟩)
  have hu : 1/(q:ℝ) ≤ 2 * (Real.sqrt (n+1) - Real.sqrt n) := by
    apply (div_le_iff₀ hq').mpr
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity),
      Real.sq_sqrt (show (0:ℝ) ≤ n by positivity),
      mul_nonneg (sub_nonneg.mpr hs) (show (0:ℝ) ≤ 2*q-(Real.sqrt (n+1)+Real.sqrt n) by linarith)]
  have hc : 1/(p:ℝ) ≤ K*(1/(q:ℝ)) := by field_simp; linarith
  linarith [mul_le_mul_of_nonneg_left hu hk'.le]

theorem balanced_variation {K : ℝ} (hk : 1 ≤ K) {m : ℕ → ℕ} (hm : balanced K m)
    (a b : ℕ) (hab : a ≤ b) :
    (∑ i ∈ Ico a b, |wire (i+1) (m (i+1)) - (total (i+1) - total i)|) ≤
    (K+1) * (2 * (Real.sqrt b - Real.sqrt a)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h]
    push_cast
    linarith [balanced_step hk hm b]

end
end AtlasPairs.SupercharUnconditional.FixedHeight


