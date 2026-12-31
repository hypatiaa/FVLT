import ContactMean
open Finset RawCut
namespace OffsetMean

theorem window (n a t T : ℕ) (ha : 0 < a) :
    edge (T*n*n) a = t ↔ 2*a*t ≤ T*n*n ∧ T*n*n < 2*a*(t+1) := by
  unfold edge
  rw [mul_comm (2*a) t,mul_comm (2*a) (t+1),
    ← Nat.le_div_iff_mul_le (by omega : 0<2*a),
    ← Nat.div_lt_iff_lt_mul (by omega : 0<2*a)]
  omega

theorem inside (n a b t : ℕ) (ha : 0<a) (hb : 0<b) :
    (edge (3*n*n) a = t ∧ edge (4*n*n) b = t) ↔
    (max (4*a) (3*b))*t ≤ 6*n*n ∧ 6*n*n < (min (4*a) (3*b))*(t+1) := by
  rw [window n a t 3 ha,window n b t 4 hb]
  rcases le_total (4*a) (3*b) with h|h
  · rw [max_eq_right h,min_eq_left h]
    have x := Nat.mul_le_mul_right t h
    have y := Nat.mul_le_mul_right (t+1) h
    constructor
    · rintro ⟨⟨_,u⟩,v,_⟩
      constructor <;> nlinarith
    · rintro ⟨u,v⟩
      constructor <;> constructor <;> nlinarith
  · rw [max_eq_left h,min_eq_right h]
    have x := Nat.mul_le_mul_right t h
    have y := Nat.mul_le_mul_right (t+1) h
    constructor
    · rintro ⟨⟨u,_⟩,_,v⟩
      constructor <;> nlinarith
    · rintro ⟨u,v⟩
      constructor <;> constructor <;> nlinarith

theorem offsets (f : ℕ → ℤ) (t h : ℕ) (hh : h ≤ t) :
    ∑ m ∈ Ioc (t-h) t, f m = ∑ i ∈ range h, f (t-i) := by
  symm
  apply sum_bij' (fun i _ => t-i) (fun m _ => t-m)
  · intro i hi
    simp at hi ⊢
    omega
  · intro m hm
    simp at hm ⊢
    omega
  · intro i hi
    simp at hi
    omega
  · intro m hm
    simp at hm
    omega
  · intros
    rfl

def correction (S T : Finset ℕ) (H : ℕ) (c : ℕ → ℕ → ℤ)
    (v : ℕ → ℕ → ℤ) (mask : ℕ → ℕ → ℕ → ℤ) :=
  ∑ n ∈ S, ∑ t ∈ T, c n t * ∑ i ∈ range H, v i t * mask i t n

theorem regroup (S T : Finset ℕ) (H : ℕ) (c : ℕ → ℕ → ℤ)
    (v : ℕ → ℕ → ℤ) (mask : ℕ → ℕ → ℕ → ℤ) :
    correction S T H c v mask =
    ∑ i ∈ range H, ∑ t ∈ T, v i t * ∑ n ∈ S, c n t * mask i t n := by
  unfold correction
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro n _
  ring

theorem transfer (S T : Finset ℕ) (H : ℕ) (c : ℕ → ℕ → ℤ)
    (v : ℕ → ℕ → ℤ) (mask : ℕ → ℕ → ℕ → ℤ) (D : ℤ)
    (hv : ∀ i ∈ range H, ∀ t ∈ T, |v i t| ≤ 1)
    (h : ∀ i ∈ range H, ∑ t ∈ T, |∑ n ∈ S, c n t * mask i t n| ≤ D) :
    |correction S T H c v mask| ≤ H*D := by
  rw [regroup]
  apply le_trans (abs_sum_le_sum_abs _ _)
  suffices (∑ i ∈ range H, |∑ t ∈ T, v i t * ∑ n ∈ S, c n t * mask i t n|) ≤
      ∑ _i ∈ range H, D by simpa using this
  apply sum_le_sum
  intro i hi
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (h i hi)
  apply sum_le_sum
  intro t ht
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hv i hi t ht) (abs_nonneg _)).trans (by rw [one_mul])

end OffsetMean

#print axioms OffsetMean.window
#print axioms OffsetMean.inside
#print axioms OffsetMean.offsets
#print axioms OffsetMean.regroup
#print axioms OffsetMean.transfer
