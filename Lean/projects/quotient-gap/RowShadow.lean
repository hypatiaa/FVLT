import CutProbe
open Finset CutTwin
namespace RowShadow

def exposed (T : Finset ℕ) (t a h : ℕ) :=
  T.filter fun i => t/(a+h) < i ∧ i ≤ t/a

theorem count (T : Finset ℕ) (t a h : ℕ) (ha : 0 < a) (ht : t ≤ 2*a*a) :
    (exposed T t a h).card ≤ 2*h := by
  have hw := CutProbe.width t a h ha ht
  unfold exposed
  suffices e : (T.filter fun i => t/(a+h) < i ∧ i ≤ t/a).card ≤ (range (2*h)).card by
    simpa using e
  apply card_le_card_of_injOn (fun i => t/a-i)
  · intro i hi
    have := (mem_filter.mp hi).2
    apply mem_range.mpr
    change t/a-i < 2*h
    omega
  · intro i hi j hj e
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    change t/a-i = t/a-j at e
    omega

theorem flat (T : Finset ℕ) (t a h i x : ℕ) (ha : 0 < a)
    (hi : i ∈ T) (he : i ∉ exposed T t a h) (hx : a ≤ x ∧ x ≤ a+h) :
    CutProbe.cut t i x = CutProbe.cut t i a := by
  have e : ¬ (t/(a+h) < i ∧ i ≤ t/a) := fun k => he (mem_filter.mpr ⟨hi,k⟩)
  have low := Nat.mul_le_mul_left i hx.1
  have up := Nat.mul_le_mul_left i hx.2
  have p : i ≤ t/a ↔ i*a ≤ t := Nat.le_div_iff_mul_le ha
  have q : i ≤ t/(a+h) ↔ i*(a+h) ≤ t := Nat.le_div_iff_mul_le (by omega)
  unfold CutProbe.cut
  split_ifs <;> omega

def mask (T : Finset ℕ) (n a h : ℕ) :=
  exposed T (2*n*n) a h ∪ exposed T (3*n*n/2) a h

theorem size (T : Finset ℕ) (n a h : ℕ) (ha : 0 < a) (hn : n ≤ a) :
    (mask T n a h).card ≤ 4*h := by
  have hu : 2*n*n ≤ 2*a*a := by nlinarith
  have ht : 3*n*n ≤ 2*(2*a*a) := by nlinarith
  have hl : 3*n*n/2 ≤ 2*a*a := by omega
  unfold mask
  exact le_trans (card_union_le _ _) (by
    have := count T _ a h ha hu
    have := count T _ a h ha hl
    omega)

theorem hidden (V T : Finset ℕ) (n a h i : ℕ) (f : ℕ → ℤ)
    (ha : 0 < a) (hi : i ∈ T) (he : i ∉ mask T n a h)
    (hf : ∀ x ∈ V, f x ≠ 0 → a ≤ x ∧ x ≤ a+h) (hz : ∑ x ∈ V, f x = 0) :
    row n f V i = 0 := by
  calc
    _ = ∑ x ∈ V, f x * K n a i := by
      apply sum_congr rfl
      intro x hx
      by_cases z : f x = 0
      · simp [z]
      have p := flat T (2*n*n) a h i x ha hi (fun e => he (mem_union_left _ e)) (hf x hx z)
      have q := flat T (3*n*n/2) a h i x ha hi (fun e => he (mem_union_right _ e)) (hf x hx z)
      rw [CutProbe.kernel,CutProbe.kernel,p,q]
    _ = 0 := by rw [← sum_mul,hz,zero_mul]

theorem two (T : Finset ℕ) (n a b h k : ℕ) (hn : 0 < n) (ha : n ≤ a) (hb : n ≤ b) :
    (mask T n a h ∪ mask T n b k).card ≤ 4*(h+k) := by
  exact le_trans (card_union_le _ _) (by
    have := size T n a h (by omega) ha
    have := size T n b k (by omega) hb
    omega)

theorem mixed (n : ℕ) (V : Finset ℕ) (s f g p q : ℕ → ℤ) (m k B : ℤ)
    (h : ∀ a ∈ V, ∀ b ∈ V, f a ≠ 0 → g b ≠ 0 → K n a b = 1+p a*q b)
    (hf : ∑ i ∈ V, f i = 0) (hp : ∑ i ∈ V, f i*p i = 2*m)
    (hq : ∑ j ∈ V, g j*q j = 2*k)
    (z : |W n s V| ≤ B) (l : |W n (fun i => s i + f i) V| ≤ B)
    (r : |W n (fun i => s i + g i) V| ≤ B)
    (b : |W n (fun i => s i + f i + g i) V| ≤ B) : 2*|m*k| ≤ B := by
  have := ZoneCube.response n V s f g p q m k h hf hp hq
  rw [abs_le] at z l r b
  rw [mul_assoc (8:ℤ)] at this
  rcases le_total 0 (m*k) with e|e
  · rw [abs_of_nonneg e]; omega
  · rw [abs_of_nonpos e]; omega

theorem peak (N e x y : ℕ) (hs : 0 < e) (he : e ≤ N)
    (hx : 150*N+e ≤ x ∧ x ≤ 150*N+2*e) (hy : 169*N+e ≤ y ∧ y ≤ 169*N+2*e) :
    K (130*N) x y = 2 := by
  have lo := Nat.mul_le_mul hx.1 hy.1
  have hi := Nat.mul_le_mul hx.2 hy.2
  have h : 3*(130*N)*(130*N) < 2*x*y ∧ 2*x*y ≤ 4*(130*N)*(130*N) := by
    constructor <;> nlinarith [Nat.mul_pos hs hs]
  simp [K,h]

theorem miss (N e x y : ℕ) (hx : x ≤ 150*N+2*e) (hy : y ≤ 169*N+2*e)
    (h : x+4*e ≤ 150*N ∨ y+4*e ≤ 169*N) : K (130*N) x y = 1 := by
  have z : 2*x*y ≤ 3*(130*N)*(130*N) := by
    rcases h with h|h
    · nlinarith [Nat.mul_le_mul h hy,Nat.mul_le_mul_right (4*e) hy]
    · nlinarith [Nat.mul_le_mul hx h,Nat.mul_le_mul_right (4*e) hx]
  simp [K,not_lt.mpr z]

end RowShadow

#print axioms RowShadow.count
#print axioms RowShadow.flat
#print axioms RowShadow.size
#print axioms RowShadow.hidden
#print axioms RowShadow.two
#print axioms RowShadow.mixed
#print axioms RowShadow.peak
#print axioms RowShadow.miss
