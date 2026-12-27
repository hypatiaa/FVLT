import Actual
open Finset ArithmeticFunction Actual Ratio38
namespace Trim39

theorem lost (s : Finset ℕ) (L g t Y : ℕ)
    (band : ∀ u ∈ s, g*u < 2*Y) :
    (s.filter (fun u => g*u/L ≠ g*(u+t)/L)).card ≤ (2*Y/L+1)*t := by
  by_cases ht : t = 0
  · simp [ht]
  let f := fun u : ℕ => (g*u/L, u%t)
  have aux : ∀ u v : ℕ, g*v/L ≠ g*(v+t)/L → f u = f v → u/t ≤ v/t := by
    intro u v hu h
    have he := congrArg Prod.fst h
    have hm := congrArg Prod.snd h
    change g*u/L = g*v/L at he
    change u%t = v%t at hm
    by_contra! hq
    have hh := Nat.mul_le_mul_left t (show v/t+1 ≤ u/t by omega)
    rw [Nat.mul_add, mul_one] at hh
    have a := Nat.mod_add_div u t
    have b := Nat.mod_add_div v t
    have hv : v+t ≤ u := by omega
    have h1 : g*(v+t)/L ≤ g*u/L := Nat.div_le_div_right (Nat.mul_le_mul_left g hv)
    have h2 : g*v/L ≤ g*(v+t)/L := Nat.div_le_div_right (Nat.mul_le_mul_left g (Nat.le_add_right v t))
    exact hu (by omega)
  have hh := card_le_card_of_injOn f (s := s.filter (fun u => g*u/L ≠ g*(u+t)/L))
      (t := range (2*Y/L+1) ×ˢ range t) (by
        intro u h
        have hu := band u (mem_filter.mp h).1
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hu.le)),
          mem_range.mpr (Nat.mod_lt _ (by omega))⟩) (by
        intro u hu v hv he
        have a := aux u v (mem_filter.mp hv).2 he
        have b := aux v u (mem_filter.mp hu).2 he.symm
        have hm : u%t = v%t := congrArg Prod.snd he
        have eq := le_antisymm a b
        have h := Nat.mod_add_div u t
        rw [hm, eq, Nat.mod_add_div] at h
        exact h.symm)
  simpa using hh

theorem trim (s : Finset ℕ) (L g t Y : ℕ) (band : ∀ u ∈ s, g*u < 2*Y) :
    |A s t - A (s.filter (fun u => g*u/L = g*(u+t)/L)) t| ≤
      2 * (((2*Y/L+1)*t : ℕ) : ℤ) := by
  let P := fun u : ℕ => g*u/L = g*(u+t)/L
  have h : A (s.filter P) t + A (s.filter (fun u => ¬ P u)) t = A s t :=
    sum_filter_add_sum_filter_not s P (fun u => (E u t).1)
  rw [← h, add_sub_cancel_left]
  unfold A
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _u ∈ s.filter (fun u => ¬ P u), (2 : ℤ) := by
      apply sum_le_sum
      intro u _
      unfold E
      rw [(primeRead _ _ _ _ (fun h => moebius_apply_prime (of_decide_eq_true h))
        (fun h => moebius_apply_prime (of_decide_eq_true h))).1, abs_neg]
      have a := abs_moebius_le_one (n := u)
      have b := abs_moebius_le_one (n := u+t)
      refine (abs_add_le _ _).trans ?_
      have h0 : |(0:ℤ)| = 0 := abs_zero
      split_ifs <;> omega
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast lost s L g t Y band) (by decide)

#print axioms trim

def eligible (m u v : ℕ) : Prop :=
  Squarefree u ∧ Squarefree v ∧ u.Coprime m ∧ v.Coprime m ∧ u.Coprime v

open scoped Classical
def shift (m u v : ℕ) : ℤ :=
  if u.Prime ∧ v.Coprime m then moebius v else 0

theorem read (u t m : ℕ) (hm : 0 < m) (ht : 0 < t) (a : m < u) (b : t < u) :
    (if eligible m u (u+t) then (E u t).1 else 0) =
    -(shift m u (u+t) + shift m (u+t) u) := by
  classical
  have hp : ∀ n : ℕ, n.Prime → Squarefree n := by
    intro n h
    by_contra hn
    have hz := moebius_eq_zero_of_not_squarefree hn
    rw [moebius_apply_prime h] at hz
    omega
  have hc : ∀ n : ℕ, n.Prime → m < n → n.Coprime m :=
    fun n h e => h.coprime_iff_not_dvd.mpr fun d => (Nat.not_le.mpr e) (Nat.le_of_dvd hm d)
  have h1 : u.Prime → u.Coprime (u+t) := by
    intro h
    rw [add_comm, Nat.coprime_add_self_right]
    exact h.coprime_iff_not_dvd.mpr fun d => (Nat.not_le.mpr b) (Nat.le_of_dvd ht d)
  have h2 : (u+t).Prime → u.Coprime (u+t) := by
    intro h
    exact (h.coprime_iff_not_dvd.mpr fun d => by
      have := Nat.le_of_dvd (show 0 < u by omega) d
      omega).symm
  split
  next h =>
    unfold E
    rw [(primeRead _ _ _ _ (fun h => moebius_apply_prime (of_decide_eq_true h))
        (fun h => moebius_apply_prime (of_decide_eq_true h))).1]
    have h3 : u.Coprime m := h.2.2.1
    have h4 : (u+t).Coprime m := h.2.2.2.1
    simp [shift]
    split_ifs <;> first | rfl | tauto
  next h =>
    have l : shift m u (u+t) = 0 := by
      unfold shift
      split
      next k => exact moebius_eq_zero_of_not_squarefree fun e => h ⟨hp _ k.1, e, hc _ k.1 a, k.2, h1 k.1⟩
      next => rfl
    have r : shift m (u+t) u = 0 := by
      unfold shift
      split
      next k => exact moebius_eq_zero_of_not_squarefree fun e => h ⟨e, hp _ k.1, k.2, hc _ k.1 (by omega), h2 k.1⟩
      next => rfl
    simp [l, r]

theorem bridge (s : Finset ℕ) (L g t Y : ℕ) (hg : 0 < g) (ht : 0 < t)
    (band : ∀ u ∈ s, g*u < 2*Y ∧ 6*g < u ∧ t < u) :
    let r := s.filter (fun u => eligible (6*g) u (u+t))
    |-(∑ u ∈ s, (shift (6*g) u (u+t) + shift (6*g) (u+t) u)) -
      A (r.filter (fun u => g*u/L = g*(u+t)/L)) t| ≤
      2 * (((2*Y/L+1)*t : ℕ) : ℤ) := by
  intro r
  have h : A r t = -(∑ u ∈ s, (shift (6*g) u (u+t) + shift (6*g) (u+t) u)) := by
    unfold A r
    rw [sum_filter, ← sum_neg_distrib]
    exact sum_congr rfl fun u hu => read u t _ (by omega) ht (band u hu).2.1 (band u hu).2.2
  rw [← h]
  exact trim r L g t Y fun u hu => (band u (mem_filter.mp hu).1).1

#print axioms bridge
end Trim39
