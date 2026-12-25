import Incidence26
open Finset ArithmeticFunction Disp23 Disp24 Disp26
namespace Disp27
def binVal (X r d : ℕ) : ℤ := if d ∣ r then moebius d * raw X r d else 0
theorem atShift (X r D : ℕ) (hr : 0 < r) :
    low X r D = ∑ d ∈ Icc 1 D, binVal X r d := by
  unfold low part binVal
  rw [← sum_filter]
  congr 1
  ext d
  simp only [mem_filter,Nat.mem_divisors,mem_Icc]
  exact ⟨fun z => ⟨⟨Nat.pos_of_dvd_of_pos z.1.1 hr,z.2⟩,z.1.1⟩,fun z => ⟨⟨z.2,hr.ne'⟩,z.1.2⟩⟩
def diag (X D : ℕ) (R : Finset ℕ) := ∑ r ∈ R, ∑ d ∈ Icc 1 D, binVal X r d ^ 2
def off (X D : ℕ) (R : Finset ℕ) := ∑ r ∈ R, ∑ d ∈ Icc 1 D,
  ∑ e ∈ (Icc 1 D).erase d, binVal X r d * binVal X r e
theorem splitEnergy (X D : ℕ) (R : Finset ℕ) (hr : ∀ r ∈ R, 0 < r) :
    ∑ r ∈ R, low X r D ^ 2 = diag X D R + off X D R := by
  unfold diag off
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r h
  rw [atShift X r D (hr r h),sq,sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum, ← add_sum_erase _ _ hd,sq]
theorem crossCap (X D K : ℕ) (R : Finset ℕ) (hr : ∀ r ∈ R, 0 < r)
    (hk : ∀ r ∈ R, r.divisors.card ≤ K) :
    off X D R ≤ ((K:ℤ)-1)*diag X D R := by
  have h : ∑ r ∈ R, low X r D ^ 2 ≤ (K:ℤ)*diag X D R := by
    unfold diag
    rw [mul_sum]
    apply sum_le_sum
    intro r h
    let s := r.divisors.filter (· ≤ D)
    have a := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℤ)) (fun d => moebius d * raw X r d)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at a
    have size : s.card ≤ K := (card_filter_le _ _).trans (hk r h)
    refine a.trans (mul_le_mul (by exact_mod_cast size) ?_ (by positivity) (by positivity))
    have sub : s ⊆ Icc 1 D := by
      intro d hd
      obtain ⟨m,n⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp m).1 (hr r h),n⟩
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun d => binVal X r d ^ 2) sub (by intros; positivity))
    apply sum_le_sum
    intro d hd
    simp [binVal,(Nat.mem_divisors.mp (mem_filter.mp hd).1).1]
  rw [splitEnergy X D R hr] at h
  linarith
#print axioms atShift
#print axioms splitEnergy
#print axioms crossCap
end Disp27
