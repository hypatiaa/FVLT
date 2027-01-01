import RosZero
noncomputable section
namespace RosZero
open RosetteSmallPrime.ClockFourth Finset

private theorem wheel_growth {X p : ℕ} (hp : p ∈ primes X) : X < wheel X p * p := by
  simpa only [wheel, pow_succ] using Nat.lt_pow_succ_log_self (mem_filter.mp hp).2.1.one_lt X

theorem period_growth {X : ℕ} {s : Finset ℕ} (hs : s ⊆ primes X) (hne : s.Nonempty) :
    X ^ s.card < period X * ∏ p ∈ s, p := by
  have hw : ∏ p ∈ s, wheel X p ≤ period X :=
    prod_le_prod_of_subset_of_one_le hs (fun _ hp _ => Nat.succ_le_of_lt
      (pow_pos (mem_filter.mp hp).2.1.pos _))
  obtain ⟨p,hp⟩ := hne
  have hx : 0 < X := (Nat.mul_pos (mem_filter.mp (hs hp)).2.1.pos
    (mem_filter.mp (hs hp)).2.1.pos).trans_le (mem_filter.mp (hs hp)).2.2
  calc
    X ^ s.card = ∏ _ ∈ s, X := (prod_const X).symm
    _ < ∏ q ∈ s, wheel X q * q := by
      rw [← prod_erase_mul _ _ hp, ← prod_erase_mul s (fun q => wheel X q * q) hp]
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (wheel_growth (hs hp))
        (prod_pos (fun _ _ => hx)))
      exact Nat.mul_le_mul_right _ (prod_le_prod fun q hq =>
        (wheel_growth (hs (mem_of_mem_erase hq))).le)
    _ ≤ _ := by rw [prod_mul_distrib]; exact Nat.mul_le_mul_right _ hw

theorem period_235 {X : ℕ} (hX : 25 ≤ X) : X^3 < period X * 30 := by
  have hs : ({2,3,5} : Finset ℕ) ⊆ primes X := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;>
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by decide, by omega⟩
  have h := period_growth hs (by simp)
  simpa using h

private theorem square_aux (k : ℕ) : (k+4)*(k+4) ≤ 2^(k+4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+4 = (k+4)+1 by omega, pow_succ]
    nlinarith

theorem wheel_min {X p : ℕ} (hX : 9 ≤ X) (hp : p ∈ primes X) :
    Nat.log 2 X + 1 ≤ wheel X p := by
  have h : Nat.log 2 X * Nat.log 2 X ≤ X := by
    by_cases h4 : 4 ≤ Nat.log 2 X
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h4
      apply le_trans _ (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
      rw [hk, Nat.add_comm 4 k]
      exact square_aux k
    · exact (Nat.mul_le_mul (show Nat.log 2 X ≤ 3 by omega) (show Nat.log 2 X ≤ 3 by omega)).trans hX
  have hqp := wheel_growth hp
  have hq : p < wheel X p := Nat.lt_of_mul_lt_mul_right ((mem_filter.mp hp).2.2.trans_lt hqp)
  by_contra! hn
  have hn' : wheel X p ≤ Nat.log 2 X := by omega
  exact (not_lt_of_ge ((Nat.mul_le_mul hn' (hq.le.trans hn')).trans h)) hqp

theorem total_digits {X d : ℕ} (hd : d ∈ support X) :
    ∑ p ∈ primes X, d.factorization p ≤ Nat.log 2 X := by
  obtain ⟨h1,hs⟩ := mem_filter.mp hd
  obtain ⟨hd1,hx⟩ := mem_Icc.mp h1
  have he : ∑ p ∈ d.primeFactors, d.factorization p = ∑ p ∈ primes X, d.factorization p :=
    sum_subset hs (by
      intro p _ h
      rw [← Nat.support_factorization] at h
      exact Finsupp.notMem_support_iff.mp h)
  rw [← he]
  apply Nat.le_log_of_pow_le (by decide)
  rw [← prod_pow_eq_pow_sum]
  exact (prod_le_prod (s := d.primeFactors) (g := fun p => p ^ d.factorization p) fun p hp =>
      Nat.pow_le_pow_left (Nat.mem_primeFactors.mp hp).1.two_le _).trans
    ((Nat.prod_primeFactors_pow_factorization (by omega : d ≠ 0)).symm.le.trans hx)

theorem frequency_gap {X d : ℕ} (hX : 9 ≤ X) (hd : d ∈ support X) (hne : d ≠ 1) :
    1 / (X:ℝ) ≤ (index X d:ℝ) / period X ∧
    (index X d:ℝ) / period X ≤ 1 - 1 / (X:ℝ) := by
  have hw (p : ℕ) (hp : p ∈ primes X) : stride X p * wheel X p = period X :=
    prod_erase_mul (primes X) (wheel X) hp
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hq : 0 < (period X:ℝ) := by exact_mod_cast NeZero.pos (period X)
  let k := Nat.log 2 X
  constructor
  · have hne' : d.primeFactors.Nonempty := by
      by_contra! h
      have hd1 := (mem_Icc.mp (mem_filter.mp hd).1).1
      have e := Nat.prod_primeFactors_pow_factorization (by omega : d ≠ 0)
      rw [h, prod_empty] at e
      exact hne e
    obtain ⟨p,hp⟩ := hne'
    have hp' := (mem_filter.mp hd).2 hp
    obtain ⟨hpp,hdiv,hd0⟩ := Nat.mem_primeFactors.mp hp
    have hl : stride X p ≤ index X d :=
      (Nat.le_mul_of_pos_left _ (hpp.factorization_pos_of_dvd hd0 hdiv)).trans
        (single_le_sum (f := fun q => d.factorization q * stride X q)
          (fun _ _ => Nat.zero_le _) hp')
    rw [div_le_div_iff₀ hx hq, one_mul]
    exact_mod_cast calc
      period X = stride X p * wheel X p := (hw p hp').symm
      _ ≤ index X d * X := Nat.mul_le_mul hl (Nat.pow_log_le_self p (by omega : X ≠ 0))
  · have he : index X d * (k+1) ≤ k * period X := by
      unfold index
      rw [sum_mul]
      apply le_trans _ (Nat.mul_le_mul_right (period X) (total_digits hd))
      rw [sum_mul]
      apply sum_le_sum
      intro p hp
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (wheel_min hX hp)).trans (hw p hp).le)
    have hk : (k:ℝ)+1 ≤ X := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.log_lt_self 2 (by omega : X ≠ 0))
    have hk' : (0:ℝ) < k+1 := by positivity
    calc
      (index X d:ℝ) / period X ≤ (k:ℝ) / (k+1) := by
        rw [div_le_div_iff₀ hq hk']
        exact_mod_cast he
      _ = 1 - 1 / ((k:ℝ)+1) := by field_simp; ring
      _ ≤ _ := sub_le_sub_left (one_div_le_one_div_of_le hk' hk) _

end RosZero
#print axioms RosZero.period_growth
#print axioms RosZero.period_235
#print axioms RosZero.total_digits
#print axioms RosZero.wheel_min
#print axioms RosZero.frequency_gap

