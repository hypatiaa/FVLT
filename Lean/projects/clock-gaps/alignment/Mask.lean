import Trim
open Finset ArithmeticFunction Actual Trim39
open scoped Classical
namespace Mask40

def w (m u : ℕ) : ℤ := if u.Coprime m then moebius u else 0

theorem pair (m t u : ℕ) :
    (if eligible m u (u+t) then moebius u * moebius (u+t) else 0) =
      w (m*t) u * w m (u+t) := by
  unfold eligible w
  simp only [Nat.coprime_self_add_right, Nat.coprime_mul_iff_right]
  by_cases a : Squarefree u
  · by_cases b : Squarefree (u+t)
    · simp only [a,b,true_and]
      split_ifs <;> simp_all
    · simp [b, moebius_eq_zero_of_not_squarefree b]
  · simp [a, moebius_eq_zero_of_not_squarefree a]

theorem reduction (s : Finset ℕ) (Y L g t : ℕ)
    (band : ∀ u ∈ s, g*u < 2*Y) :
    let r := (s.filter (fun u => eligible (6*g) u (u+t)))
    let b := r.filter (fun u => g*u/L = g*(u+t)/L)
    |D b t| ≤ |∑ u ∈ s, w (6*g*t) u * w (6*g) (u+t)| +
      |A b t| + (((2*Y/L+1)*t : ℕ) : ℤ) := by
  intro r b
  let P := fun u : ℕ => g*u/L = g*(u+t)/L
  let f := fun u : ℕ => moebius u * moebius (u+t)
  let c := r.filter (fun u => ¬ P u)
  have h : A b t + D b t + ∑ u ∈ c, f u = ∑ u ∈ s, w (6*g*t) u * w (6*g) (u+t) := by
    rw [Actual.identity]
    change (∑ u ∈ r.filter P, f u) + (∑ u ∈ r.filter (fun u => ¬P u), f u) = _
    rw [sum_filter_add_sum_filter_not]
    unfold r
    rw [sum_filter]
    exact sum_congr rfl fun u _ => pair _ _ _
  have hc : |∑ u ∈ c, f u| ≤ (((2*Y/L+1)*t : ℕ) : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ u ∈ c, |f u| ≤ 1 := by
      intro u _
      unfold f
      rw [abs_mul]
      exact (mul_le_mul abs_moebius_le_one abs_moebius_le_one (abs_nonneg _) (by decide)).trans (by decide)
    apply (sum_le_card_nsmul c (fun u => |f u|) 1 h1).trans
    rw [nsmul_eq_mul, mul_one]
    exact_mod_cast lost r L g t Y (fun u hu => band u (mem_filter.mp hu).1)
  rw [← h]
  generalize A b t = a
  generalize D b t = d
  generalize ∑ u ∈ c, f u = z at *
  rw [abs_le] at hc
  have h1 := abs_le.mp (le_refl |a+d+z|)
  have h2 := abs_le.mp (le_refl |a|)
  rw [abs_le]
  constructor <;> omega

#print axioms reduction

theorem sparse (s P : Finset ℕ) (t Z R : ℕ) (hR : 0 < R)
    (large : ∀ p ∈ P, R ≤ p) (band : ∀ u ∈ s, u+t ≤ Z) :
    (s.filter (fun u => ∃ p ∈ P, p ∣ u+t)).card ≤ P.card * (Z/R+1) := by
  let S := fun p => s.filter fun u => p ∣ u+t
  have h : s.filter (fun u => ∃ p ∈ P, p ∣ u+t) ⊆ P.biUnion S := by
    intro u hu
    obtain ⟨a,p,b,c⟩ := mem_filter.mp hu
    exact mem_biUnion.mpr ⟨p,b,mem_filter.mpr ⟨a,c⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro p hp
  have h₁ := large p hp
  have h₂ : (S p).card ≤ (range (Z/R+1)).card := by
    apply card_le_card_of_injOn (fun u => (u+t)/p)
    · intro u hu
      have a := band u (mem_filter.mp hu).1
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_div_right a).trans
        (Nat.div_le_div_left h₁ hR)))
    · intro u hu v hv he
      have a := Nat.div_mul_cancel (mem_filter.mp hu).2
      have b := Nat.div_mul_cancel (mem_filter.mp hv).2
      change (u+t)/p = (v+t)/p at he
      rw [he, b] at a
      omega
  simpa using h₂

theorem removeLarge (s P : Finset ℕ) (t Z R : ℕ) (hR : 0 < R)
    (large : ∀ p ∈ P, R ≤ p) (band : ∀ u ∈ s, u+t ≤ Z)
    (f : ℕ → ℤ) (bound : ∀ u ∈ s, |f u| ≤ 1) :
    |(∑ u ∈ s, f u) - ∑ u ∈ s with ¬ (∃ p ∈ P, p ∣ u+t), f u| ≤
      ((P.card * (Z/R+1) : ℕ) : ℤ) := by
  let Q := fun u => ∃ p ∈ P, p ∣ u+t
  have e := sum_filter_add_sum_filter_not s Q f
  rw [← e, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply (sum_le_card_nsmul (s.filter Q) (fun u => |f u|) 1
    (fun u hu => bound u (mem_filter.mp hu).1)).trans
  rw [nsmul_eq_mul,mul_one]
  exact_mod_cast sparse s P t Z R hR large band
#print axioms removeLarge
end Mask40
