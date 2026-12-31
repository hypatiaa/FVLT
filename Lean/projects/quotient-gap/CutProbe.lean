import PrimeGram
open Finset CutTwin
namespace CutProbe

theorem width (t a h : ℕ) (ha : 0 < a) (ht : t ≤ 2*a*a) :
    t/a ≤ t/(a+h)+2*h := by
  have he : t/a ≤ 2*a := (Nat.div_le_iff_le_mul ha).mpr (by omega)
  have hb : t < (t/(a+h)+1)*(a+h) := (Nat.div_lt_iff_lt_mul (by omega : 0 < a+h)).mp (by omega)
  by_contra! h0
  have hw := Nat.mul_le_mul_right a h0
  have hl := Nat.mul_le_mul_right h (show t/(a+h)+1 ≤ 2*a by omega)
  nlinarith [Nat.div_mul_le_self t a, Nat.mul_pos ha (show 0 < h by
    by_contra! hh
    simp [show h=0 by omega] at h0)]

def cut (t a i : ℕ) : ℤ := if a*i ≤ t then 1 else 0

theorem jump (t a h i : ℕ) (ha : 0 < a) :
    cut t a i - cut t (a+h) i = if t/(a+h) < i ∧ i ≤ t/a then 1 else 0 := by
  have e (k : ℕ) (hk : 0 < k) : k*i ≤ t ↔ i ≤ t/k := by
    rw [Nat.le_div_iff_mul_le hk,mul_comm]
  have h0 := Nat.mul_le_mul_right i (show a ≤ a+h by omega)
  unfold cut
  simp only [← e a ha,show t/(a+h) < i ↔ ¬ (a+h)*i ≤ t by
    rw [e (a+h) (by omega),not_le]]
  split_ifs <;> omega

theorem edge (t a h : ℕ) (V : Finset ℕ) (s : ℕ → ℤ)
    (ha : 0 < a) (ht : t ≤ 2*a*a) (hs : ∀ i ∈ V, |s i| ≤ 1) :
    |∑ i ∈ V, s i * (cut t a i - cut t (a+h) i)| ≤ 2*(h:ℤ) := by
  let A := V.filter (fun i => t/(a+h) < i ∧ i ≤ t/a)
  have hw := width t a h ha ht
  have hc : A.card ≤ (range (2*h)).card := by
    apply card_le_card_of_injOn (fun i => t/a-i)
    · intro i hi
      have := (mem_filter.mp (show i ∈ A from hi)).2
      apply mem_range.mpr
      change t/a-i < 2*h
      omega
    · intro i hi j hj eq
      have := (mem_filter.mp (show i ∈ A from hi)).2
      have := (mem_filter.mp (show j ∈ A from hj)).2
      change t/a-i = t/a-j at eq
      omega
  simp only [jump t a h _ ha,mul_ite,mul_one,mul_zero,← sum_filter]
  calc
    _ ≤ ∑ i ∈ A, |s i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ A, (1:ℤ) := sum_le_sum fun i hi => hs i (mem_filter.mp hi).1
    _ = (A.card:ℤ) := by simp
    _ ≤ _ := by rw [card_range] at hc; exact_mod_cast hc

theorem kernel (n a i : ℕ) :
    K n i a = 1 + cut (2*n*n) a i - cut (3*n*n/2) a i := by
  have e : a*i ≤ 3*n*n/2 ↔ 2*i*a ≤ 3*n*n := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),show a*i*2=2*i*a by ring]
  unfold K cut
  simp only [e]
  have f : a*i ≤ 2*n*n ↔ 2*i*a ≤ 4*n*n := by constructor <;> intro h <;> nlinarith
  have hh : 3*n*n ≤ 4*n*n := by nlinarith
  simp only [f]
  split_ifs <;> omega

theorem projection (n a h : ℕ) (V : Finset ℕ) (s : ℕ → ℤ)
    (ha : 0 < a) (hn : n ≤ a) (hs : ∀ i ∈ V, |s i| ≤ 1) :
    |row n s V a - row n s V (a+h)| ≤ 4*(h:ℤ) := by
  have hu : 2*n*n ≤ 2*a*a := by nlinarith
  have hl0 : 3*n*n ≤ 2*(2*a*a) := by nlinarith
  have hl : 3*n*n/2 ≤ 2*a*a := by omega
  have x := abs_le.mp (edge _ a h V s ha hu hs)
  have y := abs_le.mp (edge _ a h V s ha hl hs)
  unfold row
  simp only [kernel,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at x y ⊢
  rw [abs_le]
  omega

theorem budget (W x y B H : ℤ) (hx : |x| ≤ 4*H) (hy : |y| ≤ 4*H)
    (hw : |W| ≤ B) :
    -(B+16*H^2) ≤ W-x^2 ∧ -(B+16*H^2) ≤ -W-y^2 := by
  rw [abs_le] at hx hy hw
  constructor <;> nlinarith

theorem recover (W x y B : ℤ) (hp : -B ≤ W-x^2) (hn : -B ≤ -W-y^2) :
    |W| ≤ B := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

theorem positive (n : ℕ) (V : Finset ℕ) :
    (V.card : ℤ)^2 ≤ W n (fun _ => 1) V := by
  calc
    _ = ∑ _i ∈ V, ∑ _j ∈ V, (1:ℤ) := by simp [pow_two]
    _ ≤ _ := by
      unfold W row
      apply sum_le_sum
      intro i _
      rw [one_mul]
      apply sum_le_sum
      intro j _
      unfold K
      split <;> norm_num

theorem blind (n a b c d : ℕ)
    (haa : K n a a = 1) (hab : K n a b = 1) (hbb : K n b b = 2)
    (hcc : K n c c = 2) (hcd : K n c d = 2) (hdd : K n d d = 1)
    (hac : K n a c = 2) (had : K n a d = 2)
    (hbc : K n b c = 2) (hbd : K n b d = 2) :
    K n a a - 2*K n a b + K n b b = 1 ∧
    K n c c - 2*K n c d + K n d d = -1 ∧
    K n a c - K n a d - K n b c + K n b d = 0 := by omega

theorem preserve (n a b : ℕ) (V : Finset ℕ) (s t : ℕ → ℤ)
    (h : ∀ i ∈ V, K n i a ≠ K n i b → s i = t i) :
    row n s V a - row n s V b = row n t V a - row n t V b := by
  unfold row
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases e : K n i a = K n i b
  · simp [e]
  · rw [h i hi e]

theorem control (n : ℕ) (V E : Finset ℕ) (s : ℕ → ℤ)
    (hs : ∀ i ∈ V, s i = 1 ∨ s i = -1) (he : ∀ i ∈ V, i ∉ E → s i = 1) :
    (V.card : ℤ)^2 - 8*E.card*V.card ≤ W n s V := by
  let f (i : ℕ) : ℤ := if i ∈ E then 1 else 0
  have hf : (∑ i ∈ V, f i) ≤ (E.card:ℤ) := by
    unfold f
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast card_le_card (show V.filter (fun i => i ∈ E) ⊆ E from
      fun _ hi => (mem_filter.mp hi).2)
  have ht : (∑ i ∈ V, ∑ j ∈ V, (1-4*f i-4*f j)) ≤ W n s V := by
    unfold W row
    apply sum_le_sum
    intro i hi
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have hh : K n j i = 1 ∨ K n j i = 2 := by unfold K; split <;> simp
    have aux (a : ℕ) (ha : a ∈ V) :
        (s a = 1 ∧ f a = 0) ∨ (s a = 1 ∧ f a = 1) ∨ (s a = -1 ∧ f a = 1) := by
      by_cases e : a ∈ E
      · simp [f,e,hs a ha]
      · simp [f,e,he a ha e]
    rcases aux i hi with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
      rcases aux j hj with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩ <;>
      simp only [a,b,c,d] <;> omega
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at ht
  nlinarith [mul_le_mul_of_nonneg_left hf (Int.natCast_nonneg V.card)]

end CutProbe

#print axioms CutProbe.width
#print axioms CutProbe.jump
#print axioms CutProbe.edge
#print axioms CutProbe.kernel
#print axioms CutProbe.projection
#print axioms CutProbe.budget
#print axioms CutProbe.recover
#print axioms CutProbe.positive
#print axioms CutProbe.blind
#print axioms CutProbe.preserve
#print axioms CutProbe.control
