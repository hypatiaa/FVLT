import Mathlib.NumberTheory.Wilson
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
open Finset ArithmeticFunction
namespace Paper59
noncomputable section
def terms (B x : ℕ) := (Ioc 0 x).filter (fun k => k.Coprime B)
def M (x : ℕ) : ℝ := ∑ n ∈ Ioc 0 x, (moebius n : ℝ)
def S (B x : ℕ) : ℝ := ∑ k ∈ terms B x, M (x/k) / k
def j (r : ℕ) : ℝ := ∏ q ∈ r.primeFactors, (1 - 1 / (q:ℝ)^2)
def energy (B x : ℕ) := ∑ r ∈ terms B x, j r * S B (x/r) ^ 2

theorem indices (p : ℕ) (hp : p.Prime) :
    terms (p-1).factorial p = {1,p} := by
  let inst : Fact p.Prime := ⟨hp⟩
  have c : p.Coprime (p-1).factorial := by
    rw [hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, ZMod.wilsons_lemma]
    exact neg_ne_zero.mpr one_ne_zero
  ext k
  simp only [terms,mem_filter,mem_Ioc,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    by_cases e : k = p
    · exact Or.inr e
    left
    by_contra hn
    exact Nat.not_coprime_of_dvd_of_dvd (show 1 < k by omega) (dvd_refl k)
      (Nat.dvd_factorial h1 (by omega)) h3
  · rintro (rfl|rfl)
    · exact ⟨⟨Nat.zero_lt_one,hp.one_le⟩,Nat.coprime_one_left _⟩
    · exact ⟨⟨hp.pos,le_rfl⟩,c⟩

lemma m_one : M 1 = 1 := by
  have h : Ioc 0 (1:ℕ) = {1} := by ext; simp
  simp [M,h]

lemma s_one (B : ℕ) : S B 1 = 1 := by
  have h : terms B 1 = {1} := by
    ext k
    simp only [terms,mem_filter,mem_Ioc,mem_singleton]
    exact ⟨fun h => by omega, by rintro rfl; simp⟩
  simp [S,h,m_one]

theorem scalar (p : ℕ) (hp : p.Prime) :
    S (p-1).factorial p = M p + 1 / p := by
  rw [S,indices p hp,sum_insert (by simpa using hp.ne_one.symm),sum_singleton]
  simp [Nat.div_self hp.pos,m_one]

theorem first_prime (p : ℕ) (hp : p.Prime) :
    energy (p-1).factorial p = (M p)^2 + 2 * M p / p + 1 := by
  rw [energy,indices p hp,sum_insert (by simpa using hp.ne_one.symm),sum_singleton,
      Nat.div_one, Nat.div_self hp.pos,scalar p hp,s_one]
  simp [j,hp.primeFactors,div_eq_mul_inv]
  ring
#print axioms first_prime
end
end Paper59
