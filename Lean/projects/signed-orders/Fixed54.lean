import CommonFibre50
import Mathlib.NumberTheory.Bertrand
open Finset ArithmeticFunction
namespace Fixed54
def width (K a : ℕ) := min (K+1) (2*(K+1-a))
def mass (a : ℕ) : ℤ := if a.Coprime 6 then moebius a else 0
def grid (K : ℕ) := Icc 1 K
def other (K a : ℕ) := ∏ b ∈ (grid K).erase a, b
def term (K a : ℕ) : ℤ := mass a * ↑(width K a * other K a)
def numerator (K : ℕ) : ℤ := ∑ a ∈ grid K, term K a

lemma witness (K : ℕ) (hk : 5 ≤ K) : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ≤ K ∧ K+1 < 2*p := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul ((K+1)/2) (by omega)
  have hne : p ≠ 2*((K+1)/2) := by
    intro he
    have hd : 2 ∣ p := ⟨_,he⟩
    rcases hp.eq_one_or_self_of_dvd 2 hd with h|h <;> omega
  exact ⟨p,hp,by omega,by omega,by omega⟩

theorem nonzero (K : ℕ) (hk : 5 ≤ K) : numerator K ≠ 0 := by
  obtain ⟨p,hp,h3,hk',hbig⟩ := witness K hk
  have hg : p ∈ grid K := mem_Icc.mpr ⟨by omega,hk'⟩
  have ho : ¬p ∣ other K p := by
    intro hd
    obtain ⟨i,hi,hi'⟩ := (hp.prime.dvd_finsetProd_iff (fun b : ℕ => b)).mp hd
    obtain ⟨hne,him⟩ := mem_erase.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp him
    change p ∣ i at hi'
    obtain ⟨k,rfl⟩ := hi'
    have ht : 2 ≤ k := by
      by_contra! h
      rcases (show k = 0 ∨ k = 1 by omega) with h0|h1
      · rw [h0,mul_zero] at hl
        omega
      · rw [h1,mul_one] at hne
        contradiction
    have := Nat.mul_le_mul_left p ht
    omega
  have h2 : ¬p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have hw : ¬p ∣ width K p := by
    unfold width
    rw [min_eq_right (by omega)]
    apply hp.not_dvd_mul h2
    intro hd
    have := Nat.le_of_dvd (show 0 < K+1-p by omega) hd
    omega
  have hc : p.Coprime 6 := by
    rw [hp.coprime_iff_not_dvd]
    exact hp.not_dvd_mul (n := 3) h2 (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega)
  have ht : ¬(p : ℤ) ∣ term K p := by
    rw [term,mass,ite_eq_left hc,moebius_apply_prime hp,neg_one_mul,dvd_neg,Int.natCast_dvd_natCast]
    exact hp.not_dvd_mul hw ho
  have hd : (p : ℤ) ∣ ∑ a ∈ (grid K).erase p, term K a := by
    apply dvd_sum
    intro a ha
    apply dvd_mul_of_dvd_right
    rw [Int.natCast_dvd_natCast]
    apply dvd_mul_of_dvd_right
    exact dvd_prod_of_mem (fun b : ℕ => b) (mem_erase.mpr ⟨(mem_erase.mp ha).1.symm,hg⟩)
  intro he
  unfold numerator at he
  rw [← add_sum_erase _ _ hg] at he
  exact ht ((dvd_add_left hd).mp (he.symm ▸ dvd_zero _))
def coeff (K : ℕ) : ℚ :=
  ∑ a ∈ grid K, (mass a : ℚ) * width K a / (2 * (K+1 : ℚ) * a)
theorem coeff_nonzero (K : ℕ) (hk : 5 ≤ K) : coeff K ≠ 0 := by
  have he : (numerator K : ℚ) =
      (2 * ((K : ℚ)+1) * ((∏ b ∈ grid K, b : ℕ) : ℚ)) * coeff K := by
    unfold numerator coeff
    rw [Int.cast_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro a ha
    have ha' : (a : ℚ) ≠ 0 := by
      have hh := (mem_Icc.mp ha).1
      exact_mod_cast (show a ≠ 0 by omega)
    rw [← mul_prod_erase (grid K) (fun b => b) ha]
    unfold term other
    push_cast
    field_simp
  intro h
  rw [h,mul_zero] at he
  exact nonzero K hk (by exact_mod_cast he)
#print axioms coeff_nonzero
#print axioms nonzero
end Fixed54
