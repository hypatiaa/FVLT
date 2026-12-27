import D45.Core
open Rect43 Finset Shift44 ArithmeticFunction
open scoped Classical
namespace Cube45
noncomputable section
def sig (t u : ℕ) := (u*(u+t)).primeFactors
def bit (t u p : ℕ) : ℤ := if p ∈ sig t u then -1 else 1
def twist (t u : ℕ) (M : Finset ℕ) : ℤ := ∏ p ∈ M, bit t u p

theorem distinct {L g t u v : ℕ} (hu : u ∈ band L g t) (hv : v ∈ band L g t)
    (hne : u ≠ v) : sig t u ≠ sig t v := by
  intro he
  have h := congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) he
  simp only [sig,Nat.prod_primeFactors_of_squarefree (horizontal hu),Nat.prod_primeFactors_of_squarefree (horizontal hv)] at h
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact (Nat.mul_lt_mul_of_lt_of_lt h' (show u+t < v+t by omega)).ne h
  · exact (Nat.mul_lt_mul_of_lt_of_lt h' (show v+t < u+t by omega)).ne h.symm

theorem orth (P : Finset ℕ) (t u v : ℕ) :
    (∑ M ∈ P.powerset, twist t u M * twist t v M) =
      if P ∩ sig t u = P ∩ sig t v then (2:ℤ)^P.card else 0 := by
  simp only [twist, ← prod_mul_distrib, ← prod_one_add]
  split_ifs with h
  · have e : ∀ p ∈ P, 1 + bit t u p * bit t v p = (2:ℤ) := by
      intro p hp
      have a : p ∈ P ∩ sig t u ↔ p ∈ P ∩ sig t v := by rw [h]
      simp only [mem_inter,hp,true_and] at a
      simp only [bit,a]
      split <;> norm_num
    rw [prod_congr rfl e, prod_const]
  · by_contra hn
    apply h
    ext p
    by_cases hp : p ∈ P
    · have e : 1 + bit t u p * bit t v p ≠ 0 := fun z => hn (prod_eq_zero hp z)
      simp only [mem_inter,hp,true_and]
      unfold bit at e
      split_ifs at e <;> simp_all
    · simp [hp]

theorem averaged {L g t : ℕ} (A P : Finset ℕ) (ha : A ⊆ band L g t)
    (hp : ∀ u ∈ A, sig t u ⊆ P) :
    (∑ M ∈ P.powerset, (∑ u ∈ A, pairWeight t u * twist t u M)^2) =
      (A.card:ℤ) * 2^P.card := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply Eq.trans _ (show (∑ _u ∈ A, (2:ℤ)^P.card) = _ by simp)
  apply sum_congr rfl
  intro u hu
  rw [sum_comm, sum_eq_single_of_mem u hu]
  · have e : pairWeight t u ^ 2 = 1 := by
      obtain ⟨a,b⟩ := (Nat.squarefree_mul (show u.Coprime (u+t) by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (ha hu)
        exact (mem_filter.mp hx).2.2.2.2.2.2.2.2)).mp (horizontal (ha hu))
      simp only [pairWeight,mul_pow,moebius_sq, a,b, ↓reduceIte, one_mul]
    simp_rw [mul_mul_mul_comm (pairWeight t u) (twist t u _) (pairWeight t u), ← sq (pairWeight t u),e,one_mul]
    rw [orth,ite_eq_left rfl]
  · intro v hv hne
    simp_rw [mul_mul_mul_comm (pairWeight t v) (twist t v _) (pairWeight t u)]
    rw [← mul_sum,orth,inter_eq_right.mpr (hp u hu),inter_eq_right.mpr (hp v hv),ite_eq_right (distinct (ha hv) (ha hu) hne),mul_zero]

theorem split_change (a b : ℤ) : a^2+b^2-(a+b)^2 = -2*a*b := by ring
theorem periodic_pair (a h p : ℕ) (f : ℕ → ℤ) (hf : ∀ n, f n ^ 2 = 1) (hdiv : p ∣ h) :
    f (a%p) * f ((a+h)%p) = 1 := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv,add_zero,Nat.mod_mod,← sq,hf]
theorem periodic_step (a q h s p : ℕ) (f : ℕ → ℤ) (hs : p ∣ s) :
    f ((a+q*s)%p)*f ((a+q*s+h)%p) = f (a%p)*f ((a+h)%p) := by
  have e : ∀ x, (x+q*s)%p = x%p := by
    intro x
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hs q),add_zero,Nat.mod_mod]
  rw [e,show a+q*s+h=a+h+q*s by omega,e]
theorem rowSplit (l r ql qr : ℤ) : (l+r)*(l+r)-(ql+qr) = (l*l-ql)+(r*r-qr)+2*l*r := by ring
theorem orbitEnergy (a b c : ℤ) : 3*(a*a+b*b+c*c) = (a+b+c)*(a+b+c)+(a-b)*(a-b)+(b-c)*(b-c)+(c-a)*(c-a) := by ring
end
end Cube45
