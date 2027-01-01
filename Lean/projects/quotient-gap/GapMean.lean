import Mathlib
namespace GapMean
open Finset
noncomputable section

def box (f : ℕ → ℝ) (J i : ℕ) := (∑ d ∈ range J, f (i+d)) / J

theorem trim (f : ℕ → ℝ) (u : ∀ i, f i ≤ 1) (m J d : ℕ) (a : d ≤ J) :
    (∑ i ∈ range (m+J), f i) - J ≤ ∑ i ∈ range m, f (i+d) := by
  have left : ∑ i ∈ range d, f i ≤ (d:ℝ) := by
    simpa using sum_le_sum (s := range d) (fun i _ => u i)
  have right : ∑ i ∈ range (J-d), f (d+m+i) ≤ ((J-d:ℕ):ℝ) := by
    simpa using sum_le_sum (s := range (J-d)) (fun i _ => u (d+m+i))
  rw [show m+J = d+m+(J-d) by omega, sum_range_add, sum_range_add f d m]
  rw [Nat.cast_sub a] at right
  simp_rw [Nat.add_comm d] at *
  linarith

theorem mass (f : ℕ → ℝ) (u : ∀ i, f i ≤ 1) (m J : ℕ) (p : 0<J) :
    (∑ i ∈ range (m+J), f i) - J ≤ ∑ i ∈ range m, box f J i := by
  unfold box
  rw [← sum_div, sum_comm, le_div_iff₀ (by positivity)]
  have v := sum_le_sum (s := range J) (fun d hd => trim f u m J d (mem_range.mp hd).le)
  simp only [sum_const, card_range, nsmul_eq_mul] at v
  rw [mul_comm]
  exact v

theorem shortCost (f : ℕ → ℝ) (u : ∀ i, f i ≤ 1) (m J : ℕ) (p : 0<J)
    (h : ℝ) (a : 2*(J:ℝ) ≤ h) (b : ∑ i ∈ range (m+J), f i = h) :
    h^2 ≤ 4*m*(∑ i ∈ range m, (box f J i)^2) := by
  have v := mass f u m J p
  rw [b] at v
  have c : (∑ i ∈ range m, box f J i)^2 ≤ m*(∑ i ∈ range m, (box f J i)^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℝ)) (box f J)
  have k : h^2 ≤ (2*(∑ i ∈ range m, box f J i))^2 := by
    gcongr <;> linarith
  nlinarith

theorem upper (f : ℕ → ℝ) (u : ∀ i, -1 ≤ f i) (m J : ℕ) (p : 0<J) :
    ∑ i ∈ range m, box f J i ≤ (∑ i ∈ range (m+J), f i) + J := by
  have v := mass (fun i => -f i) (fun i => by linarith [u i]) m J p
  simp only [box, sum_neg_distrib, neg_div] at v
  unfold box
  linarith

theorem harmonic {ι : Type} (s : Finset ι) (m E : ι → ℝ) (h : ℝ)
    (a : ∀ i ∈ s, 0 < m i) (b : ∀ i ∈ s, h^2 ≤ 4*m i*E i) :
    (∑ i ∈ s, h^2/m i) ≤ 4*∑ i ∈ s, E i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [div_le_iff₀ (a i hi)]
  nlinarith [b i hi]

theorem hits {ι : Type} (s : Finset ι) (m E : ι → ℝ) (h : ℝ)
    (a : ∀ i ∈ s, 0 ≤ m i) (c : ∀ i ∈ s, 0 ≤ E i)
    (b : ∀ i ∈ s, h^2 ≤ 4*m i*E i) :
    (s.card*h)^2 ≤ 4*(∑ i ∈ s, m i)*(∑ i ∈ s, E i) := by
  have d : (s.card:ℝ)*|h| ≤ ∑ i ∈ s, Real.sqrt (m i)*Real.sqrt (4*E i) := by
    have t := sum_le_sum (s := s) (f := fun _ => |h|)
      (g := fun i => Real.sqrt (m i)*Real.sqrt (4*E i)) (fun i hi => by
        rw [← Real.sqrt_mul (a i hi), ← Real.sqrt_sq_eq_abs]
        apply Real.sqrt_le_sqrt
        nlinarith [b i hi])
    simpa using t
  have t := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (m i)) (fun i => Real.sqrt (4*E i))
  rw [sum_congr rfl (fun i hi => Real.sq_sqrt (a i hi)),
      sum_congr rfl (fun i hi => Real.sq_sqrt (show 0 ≤ 4*E i by linarith [c i hi])),
      ← mul_sum] at t
  have l := pow_le_pow_left₀ (by positivity) d 2
  rw [mul_pow, sq_abs, ← mul_pow] at l
  nlinarith

theorem edge (a b : ℝ) : 2*|a*b| ≤ a^2+b^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b]

theorem charge {ι : Type} (s : Finset ι) (e d : ι → ℝ) (K : ℝ)
    (u : ∀ i ∈ s, 0 ≤ e i) (v : ∀ i ∈ s, d i ≤ K) :
    (∑ i ∈ s, d i*e i) ≤ K*∑ i ∈ s, e i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (v i hi) (u i hi)

theorem transfer (P near far cost : ℝ) (a : P ≤ 4*(near+far))
    (b : 4*(near+far) ≤ 9*P) (c : |near| ≤ cost) :
    P ≤ 4*(far+cost) ∧ 4*far ≤ 9*P+4*cost := by
  rw [abs_le] at c
  constructor <;> linarith
end
theorem rowCost {ι : Type} (s : Finset ι) (b : ι → ℝ) (x : ℝ) :
    2*(∑ i ∈ s, |x*b i|) ≤ s.card*x^2 + ∑ i ∈ s, (b i)^2 := by
  rw [mul_sum]
  have k := sum_le_sum (s := s) (fun i _ => edge x (b i))
  simpa only [sum_add_distrib, sum_const, nsmul_eq_mul] using k

theorem scaledCost (D R E X : ℝ) (e : 0 ≤ E)
    (a : D ≤ R) (v : R*E ≤ X) : (2*D+1)*E ≤ 2*X+E := by
  nlinarith [mul_le_mul_of_nonneg_right a e]

theorem gapTail {ι : Type} (s : Finset ι) (m E : ι → ℝ) (h D : ℝ)
    (a : ∀ i ∈ s, m i ≤ D) (c : ∀ i ∈ s, 0 ≤ E i)
    (b : ∀ i ∈ s, h^2 ≤ 4*m i*E i) :
    s.card*h^2 ≤ 4*D*(∑ i ∈ s, E i) := by
  rw [mul_sum]
  have v := sum_le_sum (s := s) (f := fun _ => h^2) (g := fun i => 4*D*E i)
    (fun i hi => by nlinarith [b i hi,mul_le_mul_of_nonneg_right (a i hi) (c i hi)])
  simpa using v
theorem triangleLower {ι : Type} (s : Finset ι) (v : ι → ℝ) :
    (∑ i ∈ s, v i)^2 ≤ s.card*(∑ i ∈ s, (v i)^2) := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) v

theorem triangleUpper {ι : Type} (s : Finset ι) (v : ι → ℝ) (h : ℝ)
    (a : ∀ i ∈ s, |v i| ≤ h) :
    ∑ i ∈ s, (v i)^2 ≤ s.card*h^2 := by
  have t := sum_le_sum (s := s) (f := fun i => (v i)^2) (g := fun _ => h^2)
    (fun i hi => by simpa using pow_le_pow_left₀ (abs_nonneg _) (a i hi) 2)
  simpa using t

theorem shortTriangle (h W mass tri m : ℝ)
    (hp : 0 < h) (wp : 0 < W) (x : h ≤ 2*mass)
    (a : (W*mass)^2 ≤ m*(W*tri)) (b : m ≤ 2*W) (z : 0 ≤ tri) :
    h^2 ≤ 8*tri := by
  have u : (W*mass)^2 ≤ 2*W*(W*tri) :=
    a.trans (mul_le_mul_of_nonneg_right b (by positivity))
  have v : mass^2 ≤ 2*tri := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos wp)
    nlinarith
  nlinarith

theorem singleWidth (h W N p q T : ℝ)
    (a : W=h^2) (b : p*h^2 ≤ 8*T) (c : q*W ≤ N)
    (d : W*T ≤ (N+(p+q)*W)*h^2) (w : 0 < W) :
    (p+q)*h^2 ≤ 8*T+N ∧ T ≤ N+(p+q)*h^2 := by
  subst W
  constructor
  · nlinarith
  · exact le_of_mul_le_mul_left (by linarith) w

theorem mixed (A B C : ℝ) :
    (A+B+C)^2 = A^2+B^2+C^2+2*(A*B+B*C+C*A) := by ring

theorem offset (D M E : ℝ) (e : E = D+M) (p : 0 ≤ E) (d : 0 < D) :
    |1+M/D| = E/D := by
  rw [← div_self (ne_of_gt d), ← add_div, ← e, abs_of_nonneg (by positivity)]
end GapMean
#print axioms GapMean.trim
#print axioms GapMean.mass
#print axioms GapMean.shortCost
#print axioms GapMean.upper
#print axioms GapMean.harmonic
#print axioms GapMean.hits
#print axioms GapMean.edge
#print axioms GapMean.charge
#print axioms GapMean.transfer
#print axioms GapMean.rowCost
#print axioms GapMean.scaledCost
#print axioms GapMean.gapTail
#print axioms GapMean.triangleLower
#print axioms GapMean.triangleUpper
#print axioms GapMean.shortTriangle
#print axioms GapMean.singleWidth
#print axioms GapMean.mixed
#print axioms GapMean.offset
