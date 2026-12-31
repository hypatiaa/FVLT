import PrimePack
open Finset CutTwin PrimeGram
namespace PrimeReturn

def prefixSum (V : Finset ℕ) (g : ℕ → ℤ) (a t : ℕ) :=
  ∑ i ∈ V, g i * CutProbe.cut t a i

theorem splitRow (V : Finset ℕ) (g : ℕ → ℤ) (n a : ℕ) :
    row n g V a = (∑ i ∈ V, g i) + prefixSum V g a (2*n*n) -
      prefixSum V g a (3*n*n/2) := by
  simp only [row,CutProbe.kernel,prefixSum,mul_sub,mul_add,mul_one,
    sum_sub_distrib,sum_add_distrib]

def form (n : ℕ) (A V : Finset ℕ) (s g : ℕ → ℤ) :=
  ∑ a ∈ A, s a * row n g V a

theorem splitForm (n : ℕ) (A L R : Finset ℕ) (s g : ℕ → ℤ) (h : Disjoint L R) :
    form n A (L ∪ R) s g = form n A L s g + form n A R s g := by
  simp only [form,addRow n _ g L R h,mul_add,sum_add_distrib]

theorem error (n : ℕ) (A V : Finset ℕ) (s g : ℕ → ℤ) (D : ℤ)
    (hs : ∀ a ∈ A, |s a| ≤ 1) (ht : |∑ i ∈ V, g i| ≤ D)
    (hp : ∀ a ∈ A, ∀ t, |prefixSum V g a t| ≤ D) :
    |form n A V s g| ≤ A.card * (3*D) := by
  calc
    _ ≤ ∑ a ∈ A, |s a * row n g V a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ A, 3*D := by
      apply sum_le_sum
      intro a ha
      rw [abs_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (hs a ha) (abs_nonneg _))
      rw [one_mul,splitRow,abs_le]
      have := abs_le.mp (hp a ha (2*n*n))
      have := abs_le.mp (hp a ha (3*n*n/2))
      have := abs_le.mp ht
      omega
    _ = _ := by simp

theorem compensate (n : ℕ) (A L R : Finset ℕ) (s g : ℕ → ℤ) (D : ℤ)
    (h : Disjoint L R) (hs : ∀ a ∈ A, |s a| ≤ 1)
    (ht : |∑ i ∈ L ∪ R, g i| ≤ D)
    (hp : ∀ a ∈ A, ∀ t, |prefixSum (L ∪ R) g a t| ≤ D) :
    |form n A L s g + form n A R s g| ≤ A.card * (3*D) := by
  rw [← splitForm n A L R s g h]
  exact error n A _ s g D hs ht hp

theorem returnSign (n : ℕ) (L R : Finset ℕ) (s : ℕ → ℤ) (D : ℤ)
    (h : Disjoint L R) (hs : ∀ a ∈ L ∪ R, |s a| ≤ 1)
    (ht : |∑ i ∈ L ∪ R, s i| ≤ D)
    (hp : ∀ a ∈ L ∪ R, ∀ t, |prefixSum (L ∪ R) s a t| ≤ D) :
    |W n s R - W n s L| ≤ (L.card + R.card : ℤ)*(3*D) := by
  have a := compensate n L L R s s D h (fun i hi => hs i (mem_union_left _ hi)) ht
    (fun i hi => hp i (mem_union_left _ hi))
  have b := compensate n R L R s s D h (fun i hi => hs i (mem_union_right _ hi)) ht
    (fun i hi => hp i (mem_union_right _ hi))
  unfold form at a b
  rw [swap n s R L] at b
  rw [abs_le] at a b ⊢
  unfold W
  constructor <;> linarith

theorem matrix (ll lr rl rr main d u v : ℤ)
    (a : |ll-main| ≤ d) (b : |ll+lr| ≤ u)
    (c : |ll+rl| ≤ v) (e : |rl+rr| ≤ u) :
    |lr+main| ≤ d+u ∧ |rl+main| ≤ d+v ∧ |rr-main| ≤ d+u+v := by
  simp only [abs_le] at *
  omega

theorem dominant (P : Finset ℕ) (n : ℕ) (cross E : ℤ)
    (h : |PrimePack.pack P n + cross| ≤ E) :
    -54*(P.card:ℤ)^2-E ≤ cross ∧ cross ≤ -48*(P.card:ℤ)^2+E := by
  rw [abs_le] at h
  have := PrimePack.growth P n
  constructor <;> linarith

end PrimeReturn

#print axioms PrimeReturn.splitRow
#print axioms PrimeReturn.splitForm
#print axioms PrimeReturn.error
#print axioms PrimeReturn.compensate
#print axioms PrimeReturn.returnSign
#print axioms PrimeReturn.matrix
#print axioms PrimeReturn.dominant
