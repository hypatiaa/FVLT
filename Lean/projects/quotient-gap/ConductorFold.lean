import GaussShift

namespace ConductorFold

variable {q : ℕ} [NeZero q]

theorem project (a b : ZMod q) (ha : IsUnit a) :
    (∑ χ : DirichletCharacter ℂ q, (1 + χ (-1)) * (χ a⁻¹ * χ b)) =
      (if a = b then (q.totient : ℂ) else 0) +
      (if a = -b then (q.totient : ℂ) else 0) := by
  exact GaussShift.parity a b ha

theorem difference (u v : ℤ) :
    2*v-u = v-(u-v) := by ring

theorem sumShells (F : ℕ → ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (F (j+1)-F j) = F k-F 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

def response (t j : ℕ) : ℤ := if j ≤ t then 2^j else 0

theorem rise (t j : ℕ) (hj : j < t) :
    response t (j+1)-response t j = 2^j := by
  simp only [response, show j+1 ≤ t by omega, hj.le, ↓reduceIte, pow_succ]
  ring

theorem last (t : ℕ) : response t (t+1)-response t t = -(2:ℤ)^t := by
  simp [response]

theorem fold (t k : ℕ) (h : t < k) :
    ∑ j ∈ Finset.range k, (response t (j+1)-response t j) = -1 := by
  rw [sumShells]
  simp [response, not_le.mpr h]

theorem uniqueExit (t i j : ℕ)
    (hi : i ≤ t ∧ ¬ i+1 ≤ t) (hj : j ≤ t ∧ ¬ j+1 ≤ t) : i = j := by
  omega

theorem variation (t : ℕ) :
    (∑ j ∈ Finset.range t, (2:ℤ)^j) + 2^t = 2*2^t-1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem width (n H Q : ℕ) (hh : H < 2*n) (hq : 2*H < 4*Q) :
    H-n < Q := by omega

theorem onlyMirror (a b n H Q : ℕ) (ha : n < a ∧ a ≤ H)
    (hb : n < b ∧ b ≤ H) (hw : H-n < Q) (hne : a ≠ b)
    (he : a % Q = b % Q ∨ Q ∣ a+b) : Q ∣ a+b := by
  rcases he with h | h
  · have xa := Nat.mod_add_div a Q
    have xb := Nat.mod_add_div b Q
    rcases lt_trichotomy (a/Q) (b/Q) with hlt | heq | hgt
    · have := Nat.mul_le_mul_left Q (show a/Q+1 ≤ b/Q by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · rw [heq] at xa
      omega
    · have := Nat.mul_le_mul_left Q (show b/Q+1 ≤ a/Q by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  · exact h

theorem partner (a b c n H Q : ℕ) (hb : n < b ∧ b ≤ H)
    (hc : n < c ∧ c ≤ H) (hw : H-n < Q)
    (hu : Q ∣ a+b) (hv : Q ∣ a+c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · have hd : Q ∣ c-b := by
      rw [show c-b = (a+c)-(a+b) by omega]
      exact Nat.dvd_sub hv hu
    have := Nat.le_of_dvd (by omega : 0 < c-b) hd
    omega
  · exact h
  · have hd : Q ∣ b-c := by
      rw [show b-c = (a+b)-(a+c) by omega]
      exact Nat.dvd_sub hu hv
    have := Nat.le_of_dvd (by omega : 0 < b-c) hd
    omega

theorem reflectionBound (V : Finset ℕ) (n H Q : ℕ) (g : ℕ → ℕ → ℤ)
    (hV : ∀ a ∈ V, n < a ∧ a ≤ H) (hw : H-n < Q)
    (hm : ∀ a ∈ V, ∀ b ∈ V, g a b ≠ 0 → Q ∣ a+b)
    (hg : ∀ a ∈ V, ∀ b ∈ V, |g a b| ≤ 2) :
    |∑ a ∈ V, ∑ b ∈ V, g a b| ≤ 2*(V.card : ℤ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ V, (2:ℤ) := by
      refine Finset.sum_le_sum fun a ha => ?_
      by_cases h : ∃ b ∈ V, g a b ≠ 0
      · obtain ⟨b,hb,hn⟩ := h
        rw [Finset.sum_eq_single_of_mem b hb]
        · exact hg a ha b hb
        · intro c hc hne
          by_contra he
          exact hne (partner a c b n H Q (hV c hc) (hV b hb) hw
            (hm a ha c hc he) (hm a ha b hb hn))
      · push Not at h
        rw [Finset.sum_eq_zero h]
        norm_num
    _ = _ := by simp [mul_comm]

theorem transfer (R m A B F D : ℤ) (he : R-m*A = -(A+B+F))
    (ha : |A| ≤ 2*D) (hb : |B| ≤ 2*D) :
    |R-m*A| ≤ |F|+4*D ∧ |F| ≤ |R-m*A|+4*D := by
  rw [he]
  simp only [abs_le] at ha hb
  simp only [abs_eq_max_neg]
  omega

end ConductorFold

#print axioms ConductorFold.project
#print axioms ConductorFold.difference
#print axioms ConductorFold.sumShells
#print axioms ConductorFold.rise
#print axioms ConductorFold.last
#print axioms ConductorFold.fold
#print axioms ConductorFold.uniqueExit
#print axioms ConductorFold.variation
#print axioms ConductorFold.width
#print axioms ConductorFold.onlyMirror
#print axioms ConductorFold.partner
#print axioms ConductorFold.reflectionBound
#print axioms ConductorFold.transfer
