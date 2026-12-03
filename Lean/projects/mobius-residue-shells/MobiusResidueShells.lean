import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.NormNum

/-! Signed divisor measures on finite shells. A weight can select a residue,
a cutoff, or both. The summation variable is a divisor of the shell. -/

namespace FVLT.MobiusResidueShells
open ArithmeticFunction UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius

def signedSum (N : ℕ) (w : ℕ → ℤ) : ℤ :=
  ∑ d ∈ N.divisors, μ d * w d

def balance (N m r : ℕ) : ℤ :=
  signedSum N fun d => if d % m = r then 1 else 0

/-- Squarefree divisors are unchanged by taking the radical. -/
theorem signedSum_radical {N : ℕ} (hN : N ≠ 0) (w : ℕ → ℤ) :
    signedSum N w = signedSum (radical N) w := by
  symm
  apply Finset.sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans radical_dvd_self, hN⟩
  · intro d hd hout
    have hns : ¬ Squarefree d := by
      intro hs
      exact hout (Nat.mem_divisors.mpr ⟨(dvd_radical_iff hs.isRadical hN).2
        (Nat.dvd_of_mem_divisors hd), radical_ne_zero⟩)
    simp [moebius_eq_zero_of_not_squarefree hns]

theorem balance_radical {N : ℕ} (hN : N ≠ 0) (m r : ℕ) :
    balance N m r = balance (radical N) m r :=
  signedSum_radical hN _

/-- The same cutoff is applied on both sides before comparing a tooth. -/
theorem cutoff_balance_radical {N : ℕ} (hN : N ≠ 0) (X m r : ℕ) :
    signedSum N (fun d => if d ≤ X ∧ d % m = r then 1 else 0) =
    signedSum (radical N) (fun d => if d ≤ X ∧ d % m = r then 1 else 0) :=
  signedSum_radical hN _

theorem balance_raise_existing {N p : ℕ} (hN : N ≠ 0) (hp : p ≠ 0)
    (hd : p ∣ N) (m r : ℕ) : balance (p * N) m r = balance N m r := by
  rw [balance_radical (mul_ne_zero hp hN), radical_mul_of_dvd hd, ← balance_radical hN]

/-- Multiplication of addresses is inverted by taking the gcd with each shell. -/
theorem recover_address {A B u v : ℕ} (h : A.Coprime B) (hu : u ∣ A) (hv : v ∣ B) :
    ((u * v).gcd A, (u * v).gcd B) = (u, v) := by
  apply Prod.ext
  · change (u * v).gcd A = u
    rw [Nat.mul_comm, Nat.gcd_mul_of_coprime_of_dvd (h.symm.coprime_dvd_left hv) hu]
  · exact Nat.gcd_mul_of_coprime_of_dvd (h.coprime_dvd_left hu) hv

theorem signedSum_coprime {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (h : A.Coprime B)
    (w : ℕ → ℤ) : signedSum (A * B) w =
      ∑ u ∈ A.divisors, ∑ v ∈ B.divisors, μ u * μ v * w (u * v) := by
  unfold signedSum
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij (fun uv : ℕ × ℕ => uv.1 * uv.2)
  · intro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hu)
      (Nat.dvd_of_mem_divisors hv), mul_ne_zero hA hB⟩
  · intro ⟨u,v⟩ huv ⟨s,t⟩ hst heq
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hst
    rw [← recover_address h (Nat.dvd_of_mem_divisors hu) (Nat.dvd_of_mem_divisors hv),
      ← recover_address h (Nat.dvd_of_mem_divisors hs) (Nat.dvd_of_mem_divisors ht)]
    exact congrArg (fun d : ℕ => (d.gcd A, d.gcd B)) heq
  · intro d hd
    exact ⟨(d.gcd A, d.gcd B), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., hA⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., hB⟩⟩,
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime h).2 (Nat.dvd_of_mem_divisors hd)⟩
  · intro ⟨u,v⟩ huv
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
    simp only
    rw [isMultiplicative_moebius.map_mul_of_coprime ((h.coprime_dvd_left
      (Nat.dvd_of_mem_divisors hu)).coprime_dvd_right (Nat.dvd_of_mem_divisors hv))]

/-- The signed balance in one product tooth, with both factor addresses explicit. -/
theorem balance_coprime {A B : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (h : A.Coprime B)
    (m r : ℕ) : balance (A * B) m r =
      ∑ u ∈ A.divisors, ∑ v ∈ B.divisors,
        μ u * μ v * (if (u * v) % m = r then 1 else 0) :=
  signedSum_coprime hA hB h _

/-- A new prime sends a second copy of every address to p*d with opposite sign. -/
theorem signedSum_new_prime {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) (hf : ¬ p ∣ N)
    (w : ℕ → ℤ) : signedSum (p * N) w =
      signedSum N w - signedSum N (fun d => w (p * d)) := by
  rw [signedSum_coprime hp.ne_zero hN (hp.coprime_iff_not_dvd.mpr hf)]
  simp [hp.divisors, Ne.symm hp.ne_one, moebius_apply_prime hp, signedSum,
    sub_eq_add_neg, Finset.sum_neg_distrib]

/-- This version also covers primes dividing the wheel modulus. -/
theorem balance_new_prime {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) (hf : ¬ p ∣ N)
    (m r : ℕ) : balance (p * N) m r = balance N m r -
      signedSum N (fun d => if (p * d) % m = r then 1 else 0) :=
  signedSum_new_prime hN hp hf _

theorem signedSum_raise_existing {N p : ℕ} (hN : N ≠ 0) (hp : p ≠ 0)
    (hd : p ∣ N) (w : ℕ → ℤ) : signedSum (p * N) w = signedSum N w := by
  rw [signedSum_radical (mul_ne_zero hp hN), radical_mul_of_dvd hd, ← signedSum_radical hN]

/-- Sum of the absolute signed balances over all teeth of a wheel. -/
def unmatched (N m : ℕ) : ℤ :=
  ∑ r ∈ Finset.range m, |balance N m r|

/-- The two shells have the same signed value at every tooth of every wheel. -/
theorem doubled_720720 (m r : ℕ) : balance 1441440 m r = balance 720720 m r :=
  balance_raise_existing (N := 720720) (p := 2) (by decide) (by decide) (by decide) m r

/-- Adding the 13-seat to 55440 makes a second, sign-reversed copy. -/
theorem append_13 (m r : ℕ) : balance 720720 m r = balance 55440 m r -
    signedSum 55440 (fun d => if (13 * d) % m = r then 1 else 0) :=
  balance_new_prime (N := 55440) (p := 13) (by decide) (by decide) (by decide) m r

/-! To replay the numerical examples efficiently in the kernel, enumerate
squarefree divisors by choosing whether to include each prime. -/
private def primeFold : List ℕ → (ℕ → ℤ) → ℤ
  | [], w => w 1
  | p :: ps, w => primeFold ps w - primeFold ps (fun d => w (p * d))

private theorem fold_cons {N p : ℕ} {ps : List ℕ} (hN : N ≠ 0)
    (hp : p.Prime) (hf : ¬ p ∣ N) (ih : ∀ w, signedSum N w = primeFold ps w) :
    ∀ w, signedSum (p * N) w = primeFold (p :: ps) w := by
  intro w
  rw [signedSum_new_prime hN hp hf, ih, ih, primeFold]

private theorem fold_2310 : ∀ w, signedSum 2310 w = primeFold [2,3,5,7,11] w := by
  change ∀ w, signedSum (2*(3*(5*(7*(11*1))))) w = _
  repeat' apply fold_cons (by decide) (by decide) (by decide)
  simp [signedSum, primeFold]

private theorem fold_55440 : ∀ w, signedSum 55440 w = primeFold [2,3,5,7,11] w := by
  intro w
  change signedSum (2*(2*(2*(3*2310)))) w = _
  repeat' rw [signedSum_raise_existing (by decide) (by decide) (by decide)]
  exact fold_2310 w

private theorem fold_720720 : ∀ w, signedSum 720720 w = primeFold [13,2,3,5,7,11] w :=
  fold_cons (N := 55440) (p := 13) (by decide) (by decide) (by decide) fold_55440

theorem unmatched_55440_mod29 : unmatched 55440 29 = 24 := by
  simp only [unmatched, balance, fold_55440]
  decide

theorem unmatched_720720_mod29 : unmatched 720720 29 = 36 := by
  simp only [unmatched, balance, fold_720720]
  decide

theorem unmatched_1441440_mod29 : unmatched 1441440 29 = 36 := by
  simpa only [unmatched, doubled_720720] using unmatched_720720_mod29

/-- The entire support of the signed divisor measure is the radical's divisor set. -/
theorem support_eq_radical_divisors {N : ℕ} (hN : N ≠ 0) :
    N.divisors.filter (fun d => μ d ≠ 0) = (radical N).divisors := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, moebius_ne_zero_iff_squarefree]
  constructor
  · rintro ⟨⟨hd,_⟩,hs⟩
    exact ⟨(dvd_radical_iff hs.isRadical hN).2 hd, radical_ne_zero⟩
  · rintro ⟨hd,_⟩
    exact ⟨⟨hd.trans radical_dvd_self, hN⟩, Squarefree.squarefree_of_dvd hd squarefree_radical⟩

theorem shell_divisor_counts :
    (55440 : ℕ).divisors.card = 120 ∧ (720720 : ℕ).divisors.card = 240 ∧
    (1441440 : ℕ).divisors.card = 288 := by
  change (16*(9*(5*(7*11))) : ℕ).divisors.card = 120 ∧
    (16*(9*(5*(7*(11*13)))) : ℕ).divisors.card = 240 ∧
    (32*(9*(5*(7*(11*13)))) : ℕ).divisors.card = 288
  simp (disch := decide) only [Nat.Coprime.card_divisors_mul]
  decide

/-- The cutoff-16 clock period is the least common multiple of ticks 1 through 16. -/
theorem clock_period_16 : (Finset.Icc 1 16).lcm id = (720720 : ℕ) := by decide

theorem shell_support_counts :
    ((55440 : ℕ).divisors.filter (fun d => μ d ≠ 0)).card = 32 ∧
    ((720720 : ℕ).divisors.filter (fun d => μ d ≠ 0)).card = 64 ∧
    ((1441440 : ℕ).divisors.filter (fun d => μ d ≠ 0)).card = 64 := by
  have h₁ : radical (55440 : ℕ) = 2*(3*(5*(7*11))) := by
    change radical (2*(2*(2*(3*(2*(3*(5*(7*11))))))) : ℕ) = _
    iterate 4 rw [radical_mul_of_dvd (by decide)]
    simp (disch := exact Nat.coprime_iff_isRelPrime.mp (by decide)) only [radical_mul]
    simp (disch := exact Nat.prime_iff.mp (by decide)) only [radical_of_prime, normalize_eq]
  have h₂ : radical (720720 : ℕ) = 2*(3*(5*(7*(11*13)))) := by
    change radical (55440 * 13 : ℕ) = _
    rw [radical_mul (Nat.coprime_iff_isRelPrime.mp (by decide)), h₁,
      radical_of_prime (Nat.prime_iff.mp (by decide : Nat.Prime 13))]
    decide
  have h₃ : radical (1441440 : ℕ) = radical (720720 : ℕ) :=
    radical_mul_of_dvd (a := 2) (b := 720720) (by decide)
  simp (disch := decide) only [support_eq_radical_divisors, h₃, h₁, h₂,
    Nat.Coprime.card_divisors_mul]
  decide

end FVLT.MobiusResidueShells
