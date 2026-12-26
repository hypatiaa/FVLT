import Mathlib
open Finset ArithmeticFunction
namespace Occupation
def roots (X n : ℕ) := (Icc 1 X.sqrt).filter fun d => d^2 ∣ n

lemma root_mem {X n d : ℕ} (hn : 0 < n) (hx : n ≤ X) :
    d ∈ roots X n ↔ d^2 ∣ n := by
  simp only [roots,mem_filter,mem_Icc,Nat.le_sqrt]
  refine ⟨And.right,fun h => ⟨⟨?_,?_⟩,h⟩⟩
  · by_contra! e
    simp [show d=0 by omega] at h
    omega
  · simpa [sq] using (Nat.le_of_dvd hn h).trans hx

lemma selector {X n : ℕ} (hn : 0 < n) (hx : n ≤ X) :
    ∑ d ∈ roots X n, moebius d = if Squarefree n then 1 else 0 := by
  split
  next h =>
    have eq : roots X n = {1} := by
      ext d
      rw [root_mem hn hx,mem_singleton]
      exact ⟨fun e => Nat.isUnit_iff.mp (h d (by simpa [sq] using e)), by rintro rfl;simp⟩
    simp [eq]
  next h =>
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    let s := (roots X n).filter fun d => ¬p ∣ d
    let t := (roots X n).filter fun d => p ∣ d
    have inc : s.image (p*·) ⊆ t := by
      intro a ha
      obtain ⟨d,m,rfl⟩ := mem_image.mp ha
      obtain ⟨r,c⟩ := mem_filter.mp m
      refine mem_filter.mpr ⟨(root_mem hn hx).mpr ?_,dvd_mul_right _ _⟩
      rw [mul_pow]
      exact ((hp.coprime_iff_not_dvd.mpr c).pow 2 2).mul_dvd_of_dvd_of_dvd
        (by simpa [sq] using hd) ((root_mem hn hx).mp r)
    have z : ∑ d ∈ t, moebius d = ∑ d ∈ s, -moebius d := by
      rw [← sum_subset inc (f := moebius) (by
        intro a ha he
        obtain ⟨r,⟨d,rfl⟩⟩ := mem_filter.mp ha
        apply moebius_eq_zero_of_not_squarefree
        intro sf
        apply he
        refine mem_image.mpr ⟨d,mem_filter.mpr ⟨(root_mem hn hx).mpr
          (dvd_trans (by rw [mul_pow];exact dvd_mul_left _ _) ((root_mem hn hx).mp r)),?_⟩,rfl⟩
        intro e
        exact hp.ne_one (Nat.isUnit_iff.mp (sf p (Nat.mul_dvd_mul_left _ e))))]
      rw [sum_image (show Function.Injective (p*·) from fun _ _ e =>
        Nat.eq_of_mul_eq_mul_left hp.pos e).injOn]
      apply sum_congr rfl
      intro d hd'
      rw [isMultiplicative_moebius.map_mul_of_coprime
        (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hd').2),moebius_apply_prime hp,neg_one_mul]
    rw [← sum_filter_add_sum_filter_not _ (fun d => p ∣ d),z,sum_neg_distrib]
    exact neg_add_cancel _

def slab (X : ℕ) := Ioc (X/2) X
def alt (f : ℕ → ℤ) (X : ℕ) :=
  ∑ n ∈ slab X, (-1 : ℤ)^cardFactors n * (moebius n * f n)

lemma expand (f : ℕ → ℤ) (X : ℕ) :
    alt f X = ∑ d ∈ Icc 1 X.sqrt, moebius d *
      ∑ n ∈ (slab X).filter (fun n => d^2 ∣ n), f n := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  obtain ⟨l,u⟩ := mem_Ioc.mp hn
  have h := selector (by omega : 0 < n) u
  unfold roots at h
  rw [sum_filter] at h
  simp only [mul_ite,mul_zero]
  have e := congrArg (fun z => z*f n) h
  simp only [sum_mul,ite_mul,zero_mul,one_mul] at e
  rw [e]
  by_cases s : Squarefree n
  · rw [← mul_assoc,← moebius_apply_of_squarefree s,← sq,moebius_sq_eq_one_of_squarefree s,
      one_mul,ite_eq_left s]
  · simp [s,moebius_eq_zero_of_not_squarefree s]

lemma multiples (f : ℕ → ℤ) (X d : ℕ) (hd : 0 < d) :
    ∑ n ∈ (slab X).filter (fun n => d ∣ n), f n =
      ∑ m ∈ Ioc (X/2/d) (X/d), f (d*m) := by
  have eq : (slab X).filter (fun n => d ∣ n) =
      (Ioc (X/2/d) (X/d)).image (d*·) := by
    ext n
    simp only [slab,mem_filter,mem_Ioc,mem_image,Nat.div_lt_iff_lt_mul hd,
      Nat.le_div_iff_mul_le hd]
    constructor
    · rintro ⟨⟨l,u⟩,m,rfl⟩
      exact ⟨m,by rw [mul_comm];exact ⟨l,u⟩,rfl⟩
    · rintro ⟨m,⟨l,u⟩,rfl⟩
      exact ⟨by rw [mul_comm];exact ⟨l,u⟩,dvd_mul_right _ _⟩
  rw [eq,sum_image (show Function.Injective (d*·) from fun _ _ e =>
      Nat.eq_of_mul_eq_mul_left hd e).injOn]

lemma periodBound (f : ℕ → ℤ) (T : ℕ) (ht : 0 < T)
    (per : ∀ n, f (n+T) = f n) (hz : ∑ n ∈ range T, f n = 0)
    (bd : ∀ n, |f n| ≤ 1) (N : ℕ) : |∑ n ∈ range N, f n| ≤ (T : ℤ) := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    by_cases l : n < T
    · apply le_trans (abs_sum_le_sum_abs _ _)
      apply le_trans (sum_le_sum (fun i _ => bd i))
      simp [l.le]
    · have e := sum_range_add f T (n-T)
      rw [Nat.add_sub_of_le (by omega : T ≤ n),hz,zero_add] at e
      rw [e]
      simpa only [Nat.add_comm T,per] using (show |∑ i ∈ range (n-T), f (i+T)| ≤ (T : ℤ) by
        simp only [per];exact ih (n-T) (by omega))

theorem parityBound (f : ℕ → ℤ) (T : ℕ) (ht : 0 < T)
    (per : ∀ n, f (n+T) = f n) (hz : ∑ n ∈ range T, f n = 0)
    (bd : ∀ n, |f n| ≤ 1) (mul : ∀ m n, f (m*n) = f m * f n)
    (X : ℕ) : |alt f X| ≤ 2*(T : ℤ)*X.sqrt := by
  rw [expand]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b := ∑ _d ∈ Icc 1 X.sqrt, 2*(T : ℤ))
  · apply sum_le_sum
    intro d hd
    have pos : 0 < d := (mem_Icc.mp hd).1
    rw [multiples f X (d^2) (by positivity)]
    simp only [mul,← mul_sum,abs_mul]
    have trim (z y : ℤ) (h : |z| ≤ 1) : |z| * |y| ≤ |y| := by
      simpa using mul_le_mul_of_nonneg_right h (abs_nonneg y)
    have trim' (z y : ℤ) (h : |z| ≤ 1) (hy : 0 ≤ y) : |z| * y ≤ y := by
      simpa using mul_le_mul_of_nonneg_right h hy
    apply le_trans (trim' (moebius d) _ abs_moebius_le_one (by positivity))
    apply le_trans (trim _ _ (bd _))
    let L := X/2/d^2
    let R := X/d^2
    have le : L ≤ R := Nat.div_le_div_right (by omega)
    have eq : Ioc L R = Ico (L+1) (R+1) := by ext; simp
    change |∑ n ∈ Ioc L R, f n| ≤ _
    rw [eq,sum_Ico_eq_sub f (by omega)]
    have p := periodBound f T ht per hz bd
    have := p (L+1)
    have := p (R+1)
    apply le_trans (abs_sub _ _)
    omega
  · simp [Nat.card_Icc,mul_comm]
#print axioms parityBound
def part (f : ℕ → ℤ) (X r : ℕ) :=
  ∑ n ∈ (slab X).filter (fun n => cardFactors n % 2 = r), moebius n * f n
def total (f : ℕ → ℤ) (X : ℕ) := ∑ n ∈ slab X, moebius n * f n
theorem identities (f : ℕ → ℤ) (X : ℕ) :
    total f X = part f X 0 + part f X 1 ∧
    alt f X = part f X 0 - part f X 1 := by
  simp only [total,part,alt,sum_filter,← sum_add_distrib,← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro n _
  all_goals
    have e : (-1 : ℤ)^cardFactors n = (-1 : ℤ)^(cardFactors n % 2) := by
      conv => lhs; rw [← Nat.mod_add_div (cardFactors n) 2,pow_add,pow_mul]
      simp
    have h : cardFactors n % 2 = 0 ∨ cardFactors n % 2 = 1 := by omega
    rcases h with h|h <;> simp [e,h]

theorem eitherHalf (f : ℕ → ℤ) (T : ℕ) (ht : 0 < T)
    (per : ∀ n, f (n+T) = f n) (hz : ∑ n ∈ range T, f n = 0)
    (bd : ∀ n, |f n| ≤ 1) (mul : ∀ m n, f (m*n) = f m * f n)
    (X : ℕ) : ∀ r < 2, |total f X - 2*part f X r| ≤ 2*(T : ℤ)*X.sqrt := by
  intro r hr
  have h := parityBound f T ht per hz bd mul X
  obtain ⟨u,v⟩ := identities f X
  rw [v] at h
  rw [u]
  rw [abs_le] at h ⊢
  interval_cases r <;> norm_num <;> omega
#print axioms eitherHalf
end Occupation
