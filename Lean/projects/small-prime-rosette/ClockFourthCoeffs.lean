import ClockFourth
import CoreArithmetic

namespace RosetteSmallPrime.ClockFourth

open Finset Rosette.CoreArithmetic

private theorem shift_sum {A : Type*} [AddCommMonoid A] (m : ℕ) (f : ℕ → A) :
    ∑ j ∈ range m, f (j+1) = ∑ j ∈ Icc 1 m, f j := by
  apply sum_bij (fun j _ => j+1)
  · intro j hj
    simp only [mem_range] at hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j _ k _ h
    omega
  · intro k hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    exact ⟨k-1,mem_range.mpr (by omega),by omega⟩
  · simp

theorem mertens_eq_clock (X d : ℕ) :
    (mertens (X/d) : ℝ) = mertensCoefficient X d := by
  rw [mertens_eq, Int.cast_sum, mertensCoefficient]
  exact shift_sum (X/d) (fun j => ((ArithmeticFunction.moebius j : ℤ) : ℝ))

private theorem isSmall_iff {X d : ℕ} :
    small X d = true ↔ d.primeFactors ⊆ primes X := by
  rw [Rosette.CoreArithmetic.small_iff]
  constructor
  · intro h p hp
    have hsq := h p (by simpa using hp)
    have pp := Nat.prime_of_mem_primeFactors hp
    have hgt := pp.two_le
    exact mem_filter.mpr ⟨mem_range.mpr (by nlinarith),pp,hsq⟩
  · intro h p hp
    exact (mem_filter.mp (h (by simpa using hp))).2.2

private theorem sum_range_list {A : Type*} [AddCommMonoid A] (m : ℕ) (f : ℕ → A) :
    ((List.range m).map f).sum = ∑ j ∈ range m, f j := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, sum_range_succ, ih]

theorem index_in_support {X : ℕ} {x : ℕ × ℤ} (hx : x ∈ coeffs X) : x.1 ∈ support X := by
  obtain ⟨d,a⟩ := x
  obtain ⟨hp,hX,_,hs,_⟩ := (mem_coeffs X d a).mp hx
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hX⟩,isSmall_iff.mp
    ((Rosette.CoreArithmetic.small_iff X d).mpr hs)⟩

private theorem filtered_sum {A B : Type*} [AddCommMonoid B]
    (l : List A) (p : A → Bool) (f : A → B) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases ha : p a <;> simp [ha,ih]

/-- The executable coefficient table drops exactly the zero-weight smooth indices. -/
theorem sum_coeffs {A : Type*} [AddCommMonoid A]
    (X : ℕ) (f : ℕ → ℤ → A) (hz : ∀ d, f d 0 = 0) :
    ((coeffs X).map fun v => f v.1 v.2).sum =
      ∑ d ∈ support X, f d (mertens (X/d)) := by
  unfold coeffs
  rw [filtered_sum,List.map_map,sum_range_list]
  change (∑ j ∈ range X,
    if small X (j+1) && decide (mertens (X/(j+1)) ≠ 0) then
      f (j+1) (mertens (X/(j+1))) else 0) = _
  rw [shift_sum X (fun d => if small X d && decide (mertens (X/d) ≠ 0) then
    f d (mertens (X/d)) else 0),support, sum_filter]
  apply sum_congr rfl
  intro d _
  have h := isSmall_iff (X := X) (d := d)
  by_cases hs : small X d = true <;> by_cases hm : mertens (X/d) = 0 <;>
    simp_all

theorem energy_eq_sum (X : ℕ) :
    (energy (coeffs X) : ℝ) = ∑ d ∈ support X, (mertensCoefficient X d)^2 := by
  unfold energy
  rw [sum_coeffs X (fun _ a => a*a) (by simp),Int.cast_sum]
  simp [mertens_eq_clock, sq]

private theorem raw_bucket (X n : ℕ) (g : ℤ → ℤ) (hg : g 0 = 0) :
    ((coeffs X).map fun x => ((coeffs X).map fun y =>
        if x.1*y.1 = n then g (x.2*y.2) else 0).sum).sum =
      ∑ d ∈ support X, ∑ e ∈ support X,
        if d*e = n then g (mertens (X/d)*mertens (X/e)) else 0 := by
  let f : ℕ → ℤ → ℤ := fun d a => ((coeffs X).map fun y =>
    if d*y.1 = n then g (a*y.2) else 0).sum
  have hz : ∀ d, f d 0 = 0 := by simp [f,hg]
  rw [sum_coeffs X f hz]
  apply sum_congr rfl
  intro d _
  exact sum_coeffs X (fun e b => if d*e = n then g (mertens (X/d)*b) else 0)
    (by simp [hg])

theorem signedBucket_eq_coefficient (X n : ℕ) :
    (signedBucket (coeffs X) n : ℝ) = coefficient (support X) (mertensCoefficient X) n := by
  unfold signedBucket coefficient
  rw [raw_bucket X n (fun z => z) rfl,Finset.sum_product]
  simp [mertens_eq_clock, apply_ite]

theorem unsignedBucket_eq_coefficient (X n : ℕ) :
    (unsignedBucket (coeffs X) n : ℝ) =
      coefficient (support X) (fun d => |mertensCoefficient X d|) n := by
  unfold unsignedBucket coefficient
  rw [raw_bucket X n abs abs_zero,Finset.sum_product]
  simp [mertens_eq_clock,abs_mul, apply_ite]

/-- The loss from discarding Möbius signs is exactly the product of opposite
signed masses in every product class, summed over the actual spectrum. -/
theorem fair_sign_saving {X : ℕ} (hX : 8 ≤ X) :
    (∑ t : ZMod (period X), ‖clock (support X) (frequency X)
      (fun d => |mertensCoefficient X d|) t‖^4) / period X -
      (∑ t : ZMod (period X), ‖clock (support X) (frequency X)
        (mertensCoefficient X) t‖^4) / period X =
      4 * ∑ n ∈ products (support X),
        (posBucket (coeffs X) n : ℝ) * (negBucket (coeffs X) n : ℝ) := by
  have hn : (period X : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (period X)
  rw [small_prime_fourth hX, mul_div_cancel_left₀ _ hn, fair_fourth hX,
    ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [← unsignedBucket_eq_coefficient, ← signedBucket_eq_coefficient, ← mul_assoc]
  exact_mod_cast signed_saving (coeffs X) n

end RosetteSmallPrime.ClockFourth
