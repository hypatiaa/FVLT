import Inversion26
open Finset ArithmeticFunction Disp23 Disp24
namespace Disp26
noncomputable def spill (X r d : ℕ) : ℝ :=
  if d ∣ r then ((moebius d:ℝ)*(raw X r d:ℝ))^2 else 0
theorem shiftCap (X r H D K : ℕ) (hr : r ∈ shifts H) (hh : 0 < H)
    (hk : r.divisors.card ≤ K) :
    (high X r D:ℝ)^2 ≤ K * ∑ d ∈ Ioc D (2*H), spill X r d := by
  let s := r.divisors.filter (fun d => ¬ d ≤ D)
  have a := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun d => (moebius d:ℝ)*(raw X r d:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at a
  unfold high part
  push_cast
  have size : s.card ≤ K := (card_filter_le _ _).trans hk
  refine a.trans (mul_le_mul (by exact_mod_cast size) ?_ (by positivity) (by positivity))
  have sub : s ⊆ Ioc D (2*H) := by
    intro d hd
    obtain ⟨m,n⟩ := mem_filter.mp hd
    obtain ⟨l,u⟩ := mem_Ico.mp (mem_filter.mp hr).1
    exact mem_Ioc.mpr ⟨by omega,(Nat.le_of_dvd (hh.trans_le l) (Nat.mem_divisors.mp m).1).trans u.le⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=spill X r) sub (by intros; unfold spill; split <;> positivity))
  apply sum_le_sum
  intro d hd
  simp [spill,(Nat.mem_divisors.mp (mem_filter.mp hd).1).1]
theorem column (X H d : ℕ) (hh : 0 < H) (hd : 0 < d) :
    ∑ r ∈ shifts H, spill X r d ≤ (2*(H:ℝ)/d)*((X:ℝ)/d)^2 := by
  let s := (shifts H).filter fun r => d ∣ r
  have hc := multiples d (2*H) s id Function.injective_id (by
    intro r hr
    obtain ⟨a,b⟩ := mem_filter.mp hr
    have t := mem_Ico.mp (mem_filter.mp a).1
    exact ⟨hh.trans_le t.1,t.2.le,b⟩)
  unfold spill
  rw [← sum_filter]
  calc
    _ ≤ ∑ _r ∈ s, ((X:ℝ)/d)^2 := by
      apply sum_le_sum
      intro r _
      rw [← sq_abs,abs_mul]
      have u : |(moebius d:ℝ)| ≤ 1 := by
        rcases moebius_eq_or d with h|h|h <;> simp [h]
      have a : |(raw X r d:ℝ)| ≤ ((X/d:ℕ):ℝ) := by simpa only [Int.cast_abs,Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr (rawCap X r d)
      apply pow_le_pow_left₀ (by positivity)
      refine ((mul_le_of_le_one_left (abs_nonneg _) u).trans a).trans ?_
      apply (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr
      exact_mod_cast Nat.div_mul_le_self X d
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr
      exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hc
theorem errorBound (X H D K : ℕ) (hh : 0 < H) (hd : 0 < D) (hb : D ≤ 2*H)
    (hk : ∀ r ∈ shifts H, r.divisors.card ≤ K) :
    ∑ r ∈ shifts H, (high X r D:ℝ)^2 ≤ (K:ℝ)*(2*H*(X:ℝ)^2/D^2) := by
  refine (sum_le_sum (fun r hr => shiftCap X r H D K hr hh (hk r hr))).trans ?_
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ d ∈ Ioc D (2*H), (2*(H:ℝ)*X^2/D)*(1/(d:ℝ)^2) := by
      apply sum_le_sum
      intro d h
      have a := (mem_Ioc.mp h).1
      have p := hd.trans a
      apply (column X H d hh p).trans
      have b := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(H:ℝ))
        (by positivity : (0:ℝ)<D) (by exact_mod_cast a.le : (D:ℝ) ≤ d)
      exact (mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans (le_of_eq (by ring))
    _ ≤ _ := by
      rw [← mul_sum]
      have z := (telescoping D _ hd hb).trans (sub_le_self _ (by positivity))
      exact (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2*(H:ℝ)*X^2/D)).trans (le_of_eq (by ring))
#print axioms shiftCap
#print axioms column
#print axioms errorBound
end Disp26
