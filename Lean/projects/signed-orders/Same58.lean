import Band58
open ArithmeticFunction Order58
namespace Same58
noncomputable section
lemma strip {d p k : ℕ} (hp : p.Prime) (hd : d ∣ p*k) :
    d ∣ k ∨ ∃ a, a ∣ k ∧ d = p*a := by
  by_cases h : p ∣ d
  · obtain ⟨a,rfl⟩ := h
    exact Or.inr ⟨a,Nat.dvd_of_mul_dvd_mul_left hp.pos hd,rfl⟩
  · exact Or.inl ((hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd)

lemma small {y d : ℕ} (hy : y ≤ 16) (hd : d ∣ y.factorial)
    (hs : Squarefree d) (hc : d.Coprime 6) : d ∣ 5005 := by
  have h : d ∣ 6^15 * (5*5*7*5005) :=
    hd.trans ((Nat.factorial_dvd_factorial hy).trans (by decide))
  have e := (hc.pow_right 15).dvd_of_dvd_mul_left h
  have drop (p k : ℕ) (hp : Nat.Prime p) (he : d ∣ p*k) (hpk : p ∣ k) : d ∣ k := by
    rcases strip hp he with h' | ⟨a,ha,rfl⟩
    · exact h'
    · exact (Nat.coprime_of_squarefree_mul hs).mul_dvd_of_dvd_of_dvd hpk ha
  have h1 := drop 5 (5*7*5005) Nat.prime_five e (by decide)
  have h2 := drop 5 (7*5005) Nat.prime_five h1 (by decide)
  exact drop 7 5005 (by decide) h2 (by decide)

def pos (d : ℕ) : Prop := d=1 ∨ (35 ≤ d ∧ d ≤ 143) ∨ d=5005
def neg (d : ℕ) : Prop := (5 ≤ d ∧ d ≤ 13) ∨ (385 ≤ d ∧ d ≤ 1001)
lemma table (d : ℕ) (hd : d ∣ 5005) :
    (pos d ∧ moebius d = 1) ∨ (neg d ∧ moebius d = -1) := by
  have h : d ∣ 5*(7*(11*(13*1))) := hd
  rcases strip (p:=5) (by decide) h with h1 | ⟨a,h1,rfl⟩
  all_goals rcases strip (p:=7) (by decide) h1 with h2 | ⟨b,h2,rfl⟩
  all_goals rcases strip (p:=11) (by decide) h2 with h3 | ⟨c,h3,rfl⟩
  all_goals rcases strip (p:=13) (by decide) h3 with h4 | ⟨e,h4,rfl⟩
  all_goals
    have he := Nat.eq_one_of_dvd_one h4
    rw [he]
    simp (disch := decide) only [isMultiplicative_moebius.map_mul_of_coprime,
      moebius_apply_prime,moebius_apply_one]
    unfold pos neg
    decide

theorem same {d e m x y : ℕ} (hy : y ≤ 16)
    (hd : d ∣ y.factorial) (he : e ∣ y.factorial)
    (sd : Squarefree d) (se : Squarefree e) (cd : d.Coprime 6) (ce : e.Coprime 6)
    (ld : x/2 < m*d) (ud : m*d ≤ x) (le : x/2 < m*e) (ue : m*e ≤ x) :
    moebius d = moebius e := by
  have a : d < e*2 := Nat.lt_of_mul_lt_mul_left (a:=m) (by rw [← Nat.mul_assoc]; omega)
  have b : e < d*2 := Nat.lt_of_mul_lt_mul_left (a:=m) (by rw [← Nat.mul_assoc]; omega)
  have h := table d (small hy hd sd cd)
  have k := table e (small hy he se ce)
  unfold pos neg at h k
  omega
#print axioms same
end
end Same58
