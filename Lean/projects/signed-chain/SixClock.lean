import AtlasDirection

namespace SignedCut.Scales.Sieve.Gram

/-- Divisor expansion of the Ramanujan sum at conductor six. -/
def cSix (j : ℕ) : ℤ :=
  1 - (if 2 ∣ j then 2 else 0) - (if 3 ∣ j then 3 else 0) +
  (if 6 ∣ j then 6 else 0)

def prefixSix (z : ℕ) : ℤ :=
  (z : ℤ) - 2 * (↑(z/2) : ℤ) - 3 * (↑(z/3) : ℤ) + 6 * (↑(z/6) : ℤ)

theorem plusSix (z : ℕ) : prefixSix (z+6) = prefixSix z := by
  have h2 : (z+6)/2=z/2+3 := by omega
  have h3 : (z+6)/3=z/3+2 := by omega
  have h6 : (z+6)/6=z/6+1 := by omega
  unfold prefixSix
  rw [h2,h3,h6]
  push_cast
  ring

theorem stepSix (z : ℕ) : prefixSix z + cSix (z+1) = prefixSix (z+1) := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases h : z < 6
    · interval_cases z <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, z = k + 6 := ⟨z-6, by omega⟩
    have e : cSix (k+6+1) = cSix (k+1) := by
      unfold cSix
      simp only [show 2 ∣ k+6+1 ↔ 2 ∣ k+1 by omega,show 3 ∣ k+6+1 ↔ 3 ∣ k+1 by omega,
          show 6 ∣ k+6+1 ↔ 6 ∣ k+1 by omega]
    rw [plusSix,e,show k+6+1=k+1+6 by omega,plusSix]
    exact ih k (by omega)

theorem prefixSix_eq (z : ℕ) :
    (∑ i ∈ Finset.range z, cSix (i+1)) = prefixSix z := by
  induction z with
  | zero => simp [prefixSix]
  | succ z ih => rw [Finset.sum_range_succ,ih,stepSix]

def intervalSix (x h i : ℕ) : ℤ :=
  prefixSix (2^i * (x+h)) - prefixSix (2^i * x)

theorem prefixSix_four (z : ℕ) (hz : 2 ∣ z) :
    prefixSix (4*z) = prefixSix z := by
  obtain ⟨k,rfl⟩ := hz
  have step (a b : ℕ) : prefixSix (a+6*b) = prefixSix a := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.mul_succ,← Nat.add_assoc,plusSix,ih]
  rw [show 4*(2*k)=2*k+6*k by omega,step]

theorem intervalSix_period (x h i : ℕ) (hx : 2 ∣ 2^i*x) (hy : 2 ∣ 2^i*(x+h)) :
    intervalSix x h (i+2) = intervalSix x h i := by
  have e (z : ℕ) : 2^(i+2)*z = 4*(2^i*z) := by rw [pow_add]; ring
  unfold intervalSix
  rw [e,e,prefixSix_four _ hy,prefixSix_four _ hx]

theorem intervalSix_tail (x h i : ℕ) :
    intervalSix x h (i+1+2) = intervalSix x h (i+1) := by
  apply intervalSix_period <;> rw [pow_succ] <;> exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem intervalSix_even (x h i : ℕ) (hx : 2 ∣ x) (hh : 2 ∣ h) :
    intervalSix x h i = intervalSix x h (i%2) := by
  induction i using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more i hi _ =>
    rw [intervalSix_period x h i (dvd_mul_of_dvd_right hx _)
      (dvd_mul_of_dvd_right (dvd_add hx hh) _), hi, Nat.add_mod_right]

end SignedCut.Scales.Sieve.Gram


