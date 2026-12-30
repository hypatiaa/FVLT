import ConductorFold

namespace Transverse

def cross (p r a b : ℕ) : Prop :=
  (a % p = b % p ∧ r ∣ a+b) ∨ (a % r = b % r ∧ p ∣ a+b)

theorem symmetric (p r a b : ℕ) (h : cross p r a b) : cross p r b a := by
  unfold cross at *
  rw [Nat.add_comm b a]
  grind

theorem same (p r a b c H : ℕ) (hc : p.Coprime r)
    (hb : 0 < b ∧ b ≤ H) (hd : 0 < c ∧ c ≤ H) (hw : 2*H < p*r)
    (u : a % p = b % p ∧ r ∣ a+b) (v : a % p = c % p ∧ r ∣ a+c) : b = c := by
  have hr : b % r = c % r := by
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) (show a+b ≡ a+c [MOD r] from
      (Nat.mod_eq_zero_of_dvd u.2).trans (Nat.mod_eq_zero_of_dvd v.2).symm)
  have he : b % (p*r) = c % (p*r) :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨u.1.symm.trans v.1,hr⟩
  rwa [Nat.mod_eq_of_lt (show b < p*r by omega),Nat.mod_eq_of_lt (show c < p*r by omega)] at he

theorem switch (p r a b c H : ℕ) (hc : p.Coprime r)
    (hb : 0 < b ∧ b ≤ H) (hd : 0 < c ∧ c ≤ H) (hw : 2*H < p*r)
    (u : a % p = b % p ∧ r ∣ a+b) (v : a % r = c % r ∧ p ∣ a+c) : False := by
  have hp : p ∣ b+c := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← u.1, ← Nat.add_mod, Nat.mod_eq_zero_of_dvd v.2]
  have hr : r ∣ b+c := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← v.1, ← Nat.add_mod, Nat.add_comm, Nat.mod_eq_zero_of_dvd u.2]
  have := Nat.le_of_dvd (by omega : 0 < b+c) (hc.mul_dvd_of_dvd_of_dvd hp hr)
  omega

theorem unique (p r a b c H : ℕ) (hc : p.Coprime r)
    (hb : 0 < b ∧ b ≤ H) (hd : 0 < c ∧ c ≤ H) (hw : 2*H < p*r)
    (u : cross p r a b) (v : cross p r a c) : b = c := by
  rcases u with u|u <;> rcases v with v|v
  · exact same p r a b c H hc hb hd hw u v
  · exact (switch p r a b c H hc hb hd hw u v).elim
  · exact (switch p r a c b H hc hd hb hw v u).elim
  · exact same r p a b c H hc.symm hb hd (by rwa [Nat.mul_comm r p]) u v

theorem budget (V : Finset ℕ) (g : ℕ → ℕ → ℤ)
    (hu : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, g a b ≠ 0 → g a c ≠ 0 → b = c)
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
        · intro c hcv hne
          by_contra he
          exact hne (hu a ha c hcv b hb he hn)
      · push Not at h
        rw [Finset.sum_eq_zero h]
        norm_num
    _ = _ := by simp [mul_comm]

theorem bound (V : Finset ℕ) (g : ℕ → ℕ → ℤ) (p r H : ℕ)
    (hc : p.Coprime r) (hw : 2*H < p*r) (hv : ∀ a ∈ V, 0 < a ∧ a ≤ H)
    (hs : ∀ a ∈ V, ∀ b ∈ V, g a b ≠ 0 → cross p r a b)
    (hg : ∀ a ∈ V, ∀ b ∈ V, |g a b| ≤ 2) :
    |∑ a ∈ V, ∑ b ∈ V, g a b| ≤ 2*(V.card : ℤ) := by
  apply budget V g _ hg
  intro a ha b hb c hd u v
  exact unique p r a b c H hc (hv b hb) (hv c hd) hw (hs a ha b hb u) (hs a ha c hd v)

theorem transfer (L T U D : ℤ) (he : L = T+U) (ht : |T| ≤ 2*D) :
    |L| ≤ |U|+2*D ∧ |U| ≤ |L|+2*D := by
  simp only [abs_le] at ht
  simp only [abs_eq_max_neg]
  omega

theorem collision :
    2*1558 < 16*243 ∧ 2*1558 < 128*27 ∧
    (919+1511)%1024 ≠ 0 ∧ (919+1513)%1024 ≠ 0 ∧
    cross 16 243 919 1511 ∧ cross 128 27 919 1513 ∧ 1511 ≠ 1513 := by
  unfold cross
  decide

theorem fan (a b c u v : ℤ) (h : b = -c) (hw : u = v) :
    a*b*u + a*c*v = 0 := by
  rw [h,hw]
  ring

end Transverse

#print axioms Transverse.collision
#print axioms Transverse.fan

#print axioms Transverse.symmetric
#print axioms Transverse.same
#print axioms Transverse.switch
#print axioms Transverse.unique
#print axioms Transverse.budget
#print axioms Transverse.bound
#print axioms Transverse.transfer
