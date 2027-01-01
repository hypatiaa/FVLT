import SiblingGap
open Finset
namespace SingletonGap
variable {ι κ : Type*}

theorem missing (L r G : ℝ) (hl : 2*r ≤ L) (hg : L ≤ G + 3/2*r) :
    L ≤ 4*G := by linarith

theorem deficit (b : Finset ι) (ok : ι → Prop) [DecidablePred ok]
    (L : ℝ) (G : ι → ℝ) (hn : ∀ i ∈ b, 0 ≤ G i)
    (hm : ∀ i ∈ b, ¬ok i → L ≤ 4 * G i) :
    (b.card:ℝ)*L ≤ ((b.filter ok).card:ℝ)*L + 4*∑ i ∈ b, G i := by
  have a : ∑ _i ∈ b, L ≤ ∑ i ∈ b, ((if ok i then L else 0) + 4 * G i) := by
    apply sum_le_sum
    intro i hi
    split
    · linarith [hn i hi]
    · rename_i e; simpa using hm i hi e
  simpa only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum] using a

theorem sparse (s : Finset κ) (b : Finset ι) (L M : ℝ) (G : κ → ι → ℝ)
    (hb : 0 < (b.card:ℝ))
    (hl : ∀ j ∈ s, (b.card:ℝ)*L ≤ 8 * ∑ i ∈ b, G j i)
    (hg : ∀ i ∈ b, ∑ j ∈ s, G j i ≤ M) :
    (s.card:ℝ)*L ≤ 8*M := by
  have a := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at a
  have c := sum_le_sum hg
  rw [sum_const,nsmul_eq_mul] at c
  apply (mul_le_mul_iff_right₀ hb).mp
  linarith

theorem sign (v : ℤ) : (-v) + v = 0 := by ring
theorem unchanged (P B U k : ℤ) :
    (B-P+(U-((-k)+k)))^2 = (B-P+U)^2 := by ring

theorem uniqueLarge {d e p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : 0 < e) (hle : e < p) (eq : d*p = e*q) : p = q ∧ d = e := by
  have z : p ∣ e*q := eq ▸ dvd_mul_left p d
  have u := (hp.dvd_mul.mp z).resolve_left (fun a => (not_lt_of_ge (Nat.le_of_dvd he a)) hle)
  have v := (Nat.prime_dvd_prime_iff_eq hp hq).mp u
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hp.pos eq⟩
theorem separate {b c : ℕ} (h : ¬ 11 ∣ b) : 35*b ≠ 385*c := by
  intro e
  apply h
  exact ⟨c, by omega⟩

theorem channels (u a b : ℤ) (ha : a^2 = 1) (hb : b^2 = 1) (hu : u^2 = 1) :
    ((-u)*a + u*b)^2 = 2*(1-a*b) := by
  rw [show -u*a + u*b = u*(b-a) by ring, mul_pow,hu]
  nlinarith

theorem phaseLock (p q : ℕ) :
    (35*p % 6 = 385*q % 6) ↔ (p+q)%6=0 := by omega

#print axioms separate
#print axioms channels
#print axioms phaseLock
#print axioms missing
#print axioms deficit
#print axioms sparse
#print axioms sign
#print axioms unchanged
#print axioms uniqueLarge
end SingletonGap
