import RoughStrip
noncomputable section
open Finset
namespace OneProduct

def lift (s : Finset ℕ) (M : ℝ) (b J : ℕ → ℝ) :=
  ∑ a ∈ s, (3*(a:ℝ)/M) * b a * J a

theorem center (s : Finset ℕ) (M t h : ℝ) (b J : ℕ → ℝ)
    (hm : M ≠ 0) (ha : ∀ a ∈ s, 0 < a) :
    lift s M b J - 3*t^2*h =
    (∑ a ∈ s, (3*(a:ℝ)/M)*b a*(J a - t*h/a)) +
      3*t*h/M*((∑ a ∈ s, b a) - t*M) := by
  have eq : lift s M b J = (∑ a ∈ s, (3*(a:ℝ)/M)*b a*(J a - t*h/a)) +
      3*t*h/M*(∑ a ∈ s, b a) := by
    unfold lift
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a hmem
    have h0 : (a:ℝ) ≠ 0 := by exact_mod_cast (ha a hmem).ne'
    field_simp
    ring
  rw [eq]
  field_simp
  ring

theorem discrepancy (s : Finset ℕ) (M t h E : ℝ) (b J : ℕ → ℝ)
    (hm : 0 < M) (ha : ∀ a ∈ s, 0 < a ∧ (a:ℝ) ≤ 2*M)
    (hJ : ∀ a ∈ s, |J a - t*h/a| ≤ E)
    (hb : |(∑ a ∈ s, b a) - t*M| ≤ E) :
    |lift s M b J - 3*t^2*h| ≤
      6*(∑ a ∈ s, |b a|)*E + |3*t*h/M| * E := by
  rw [center s M t h b J hm.ne' (fun a i => (ha a i).1)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_sum, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro a i
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3*(a:ℝ)/M)]
    have hd : 3*(a:ℝ)/M ≤ 6 := (div_le_iff₀ hm).mpr (by linarith [(ha a i).2])
    exact mul_le_mul (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) (hJ a i)
      (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

theorem repair (A C T m E F : ℝ)
    (hc : |C-m| ≤ E) (ht : |T-m| ≤ F) :
    |(A-C)-(A-T)| ≤ E+F := by
  rw [show (A-C)-(A-T) = -(C-T) by ring, abs_neg]
  exact (abs_sub_le _ m _).trans (add_le_add hc (by rwa [abs_sub_comm]))

theorem merge (s : Finset (ℕ × ℕ)) (v b w : ℕ → ℝ) :
    (∑ p ∈ s, v p.1 * b p.2) - (∑ p ∈ s, w p.1 * b p.1 * b p.2) =
      ∑ p ∈ s, (v p.1 - w p.1*b p.1)*b p.2 := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  ring

theorem balance (U M n : ℝ) (hu : 0 < U) (hn : n = M^2)
    (hs : M = U^2) : n*U*M = n^2/U := by
  rw [hn,hs]
  field_simp

theorem asymmetric (s : Finset ℕ) (M t h E F A C r : ℝ) (J : ℕ → ℝ)
    (hm : 0 < M) (card : (s.card:ℝ) = M)
    (ha : ∀ a ∈ s, 0 < a ∧ (a:ℝ) ≤ 2*M)
    (hJ : ∀ a ∈ s, |J a - t*h/a| ≤ E)
    (hc : |C - (-3*t*r*h)| ≤ F) :
    |(A-C) - (A + lift s M (fun _ => r) J)| ≤ F + 6*(M*|r|)*E := by
  have hsum : (∑ _a ∈ s, r) = M*r := by simp [card]
  have eq : lift s M (fun _ => r) J - 3*t*r*h =
      ∑ a ∈ s, (3*(a:ℝ)/M)*r*(J a - t*h/a) := by
    have w := center s M t h (fun _ => r) J hm.ne' (fun a i => (ha a i).1)
    simp only [hsum] at w
    have aux : 3*t*h/M*(M*r-t*M) = 3*t*r*h-3*t^2*h := by field_simp
    rw [aux] at w
    linarith
  rw [← sub_neg_eq_add A]
  refine repair A C _ (-3*t*r*h) F _ hc ?_
  rw [show -(lift s M (fun _ => r) J) - -3*t*r*h = -(lift s M (fun _ => r) J - 3*t*r*h) by ring, abs_neg, eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have cst : 6*(M*|r|)*E = ∑ _a ∈ s, 6*|r| * E := by
    rw [sum_const, nsmul_eq_mul, card]; ring
  rw [cst]
  apply sum_le_sum
  intro a i
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3*(a:ℝ)/M)]
  have hd : 3*(a:ℝ)/M ≤ 6 := (div_le_iff₀ hm).mpr (by linarith [(ha a i).2])
  exact mul_le_mul (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) (hJ a i)
    (abs_nonneg _) (by positivity)

theorem separated (a e M : ℕ) (ha : M < a) (h : a * e < M^2) : e < M := by
  by_contra! hn
  rw [sq] at h
  exact (not_lt_of_ge (Nat.mul_le_mul ha.le hn)) h

theorem restore (s : Finset ℕ) (M r : ℝ) (f : ℕ → ℝ)
    (hm : 0 < M) (card : (s.card:ℝ) = M) (ha : ∀ a ∈ s, 0 < a) :
    (∑ a ∈ s, (f a + r*a/M)/a) = (∑ a ∈ s, f a/a) + r := by
  have he : (∑ _a ∈ s, r/M) = r := by
    rw [sum_const,nsmul_eq_mul,card]
    field_simp
  calc
    _ = ∑ a ∈ s, (f a/a + r/M) := by
      apply sum_congr rfl
      intro a i
      have h0 : (a:ℝ) ≠ 0 := by exact_mod_cast (ha a i).ne'
      field_simp
    _ = _ := by rw [sum_add_distrib,he]

#print axioms restore
#print axioms separated
#print axioms asymmetric
#print axioms center
#print axioms discrepancy
#print axioms repair
#print axioms merge
#print axioms balance
end OneProduct
