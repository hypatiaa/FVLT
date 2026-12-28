import Family58
import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.Wilson
open Order58 Family58 ArithmeticFunction
namespace Wilson59
noncomputable section
def loc (p d : ℕ) := pos (p-1).factorial (p*d)

theorem address {p d : ℕ} (hp : p.Prime) (hd : d ∣ (p-1).factorial) :
    ord (p-1).factorial (p*d) = p ∧
    (loc p d : ZMod p) * (d : ZMod p) = -1 := by
  let inst : Fact p.Prime := ⟨hp⟩
  have hc : p.Coprime (p-1).factorial := by
    rw [hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, ZMod.wilsons_lemma]
    exact neg_ne_zero.mpr one_ne_zero
  have h := exactOrder p _ d (Nat.factorial_pos _) hd hc
  refine ⟨h,?_⟩
  have e := Nat.gcd_mul_left d p ((p-1).factorial/d)
  rw [Nat.mul_div_cancel' hd, (hc.of_dvd_right (Nat.div_dvd_of_dvd hd)).gcd_eq_one,
    Nat.mul_one, Nat.mul_comm d p] at e
  rw [loc,pos,h,e,ZMod.natCast_mod,← Nat.cast_mul,Nat.div_mul_cancel hd,ZMod.wilsons_lemma]

theorem collision {p d e : ℕ} (hp : p.Prime) (hd : d ∣ (p-1).factorial)
    (he : e ∣ (p-1).factorial) :
    (loc p d : ZMod p) = (loc p e : ZMod p) ↔ d ≡ e [MOD p] := by
  let inst : Fact p.Prime := ⟨hp⟩
  have a := (address hp hd).2
  have b := (address hp he).2
  rw [← ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    rw [← h] at b
    have nz : (loc p d : ZMod p) ≠ 0 := by
      intro z; rw [z,zero_mul] at a
      exact (neg_ne_zero.mpr one_ne_zero) a.symm
    exact mul_left_cancel₀ nz (a.trans b.symm)
  · intro h
    rw [← h] at b
    have nz : (d : ZMod p) ≠ 0 := by
      intro z; rw [z,mul_zero] at a
      exact (neg_ne_zero.mpr one_ne_zero) a.symm
    exact mul_right_cancel₀ nz (a.trans b.symm)

theorem pair41 :
    loc 41 221 = 23 ∧ loc 41 221 = loc 41 385 ∧ ord (Nat.factorial 40) (41*221) = 41 ∧
    ord (Nat.factorial 40) (41*385) = 41 ∧
    ∀ f : ℕ → ℂ, moebius (41*221) * f (loc 41 221) +
      moebius (41*385) * f (loc 41 385) = 0 := by
  have h := family 41 (by decide) (by decide)
  have e : loc 41 221 = loc 41 385 := by unfold loc pos ord; decide
  refine ⟨by unfold loc pos ord; decide,e,by unfold ord; decide,by unfold ord; decide,?_⟩
  intro f
  rw [e,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2]
  push_cast
  ring
#print axioms address
#print axioms collision
#print axioms pair41
end
end Wilson59
