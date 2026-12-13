import Mathlib

/-! OpenAI §§7–9, finite ingredients only. FVLT kernel v3.5.0 §8.7.
The wheel is indexed by integers. A coefficient of T d/dT log E_p
uses p-free DIVISORS of the output index, not its direct Möbius sign. -/
namespace FVLT.Probes
open ArithmeticFunction Finset
local notation "μ" => ArithmeticFunction.moebius

theorem spinor (n : ℕ) : μ n ≠ 0 ↔ Squarefree n := moebius_ne_zero_iff_squarefree

/-- Prime multiplicity survives when summing degrees over copies (§7.1). -/
theorem repeated_degree {p : ℕ} (hp : p.Prime) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    p^a * p^b = p^(a+b) ∧ μ (p^(a+b)) = 0 := by
  rw [moebius_apply_prime_pow hp (by omega : a+b ≠ 0)]
  exact ⟨(pow_add p a b).symm, by simp [show a+b ≠ 1 by omega]⟩

/-- §8. A formal split need only be fixed after recombination. -/
theorem split_signal {p : ℕ} [Fact p.Prime] (x : ZMod p) (u : Polynomial (ZMod p)) :
    u^p + (Polynomial.C x - u)^p = Polynomial.C x := by
  rw [← add_pow_char, add_sub_cancel, ← map_pow, ZMod.pow_card]

theorem formal_not_fixed {p : ℕ} [hp : Fact p.Prime] :
    (Polynomial.X : Polynomial (ZMod p))^p ≠ Polynomial.X := by
  intro h
  have e := congrArg Polynomial.natDegree h
  simp at e
  exact hp.out.ne_one e

/-- A whole composite clock cannot inherit one of its prime Frobenius rules. -/
theorem wheel35 : (2 : ZMod 35)^5 = 32 ∧ (2 : ZMod 35)^5 ≠ 2 ∧
    (2 : ZMod 5)^5 = 2 ∧ (2 : ZMod 7)^7 = 2 := by decide

def coeff (p n : ℕ) : ℤ := ∑ d ∈ n.divisors.filter (fun d => ¬ p ∣ d), μ d

/-- §9 p.66. Exact finite coefficient of the logarithmic derivative of
the Artin–Hasse product. No p-adic convergence or tag-pressure claim. -/
theorem prime_axis {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (h : ¬ p ∣ m) (a : ℕ) :
    coeff p (p^a * m) = if m = 1 then 1 else 0 := by
  have he : (p^a*m).divisors.filter (fun d => ¬ p ∣ d) = m.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,hn⟩
      exact ⟨((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right a).dvd_of_dvd_mul_left hd, hm⟩
    · rintro ⟨hd,_⟩
      exact ⟨⟨dvd_mul_of_dvd_right hd _, mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm⟩,
        fun hpd => h (hpd.trans hd)⟩
  rw [coeff, he, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
  rfl

/-- A tensor-sector address has zero direct weight, yet its axis is detected. -/
theorem silent_but_detected {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 2 ≤ a) :
    μ (p^a) = 0 ∧ coeff p (p^a) = 1 := by
  constructor
  · rw [moebius_apply_prime_pow hp (by omega)]
    simp [show a ≠ 1 by omega]
  · simpa using prime_axis hp (by decide : (1:ℕ) ≠ 0) hp.not_dvd_one a

/-- A finite product of scales can have the same angular character.
The axis probe retains the distinction between 5 and 5·7. -/
theorem vernier_axis :
    (∀ t : ℕ, (t:ℚ) * 5 / 35 = (t:ℚ) * 1 / 7) ∧
    coeff 7 35 = 0 ∧ coeff 7 7 = 1 ∧ μ 25 = 0 ∧ coeff 5 25 = 1 := by
  refine ⟨fun t => by ring, ?_, ?_, silent_but_detected (by decide : Nat.Prime 5) (by decide : 2 ≤ 2)⟩
  · simpa using prime_axis (by decide : Nat.Prime 7) (by decide : (5 : ℕ) ≠ 0)
      (by decide : ¬ 7 ∣ (5 : ℕ)) 1
  · simpa using prime_axis (by decide : Nat.Prime 7) (by decide : (1 : ℕ) ≠ 0)
      (by decide : ¬ 7 ∣ (1 : ℕ)) 1

#print axioms repeated_degree
#print axioms split_signal
#print axioms formal_not_fixed
#print axioms wheel35
#print axioms prime_axis
#print axioms silent_but_detected
#print axioms vernier_axis
end FVLT.Probes
