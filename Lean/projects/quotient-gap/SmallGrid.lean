import Transverse

namespace SmallGrid

def proj (p t i : ℕ) : ℤ := if i ≤ t then (p : ℤ)^i else 0

def shell (p t : ℕ) : ℕ → ℤ
  | 0 => proj p t 0
  | i+1 => proj p t (i+1) - proj p t i

theorem initial (p t : ℕ) : shell p t 0 = 1 := by simp [shell, proj]

theorem expired (p t i : ℕ) (h : t < i) : shell p t (i+1) = 0 := by
  simp [shell, proj, not_le.mpr h, show ¬ i+1 ≤ t by omega]

theorem total (p t : ℕ) : ∑ i ∈ Finset.range (t+2), shell p t i = 0 := by
  rw [Finset.sum_range_succ', initial]
  simp only [shell]
  rw [ConductorFold.sumShells]
  simp [proj]

theorem full (t s : ℕ) :
    ∑ i ∈ Finset.range (t+2), ∑ j ∈ Finset.range (s+2),
      shell 2 t i * shell 3 s j = 0 := by
  simp_rw [← Finset.mul_sum, total, mul_zero, Finset.sum_const_zero]

def grid (t s N : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (t+2), ∑ j ∈ Finset.range (s+2),
    if 12*2^i*3^j ≤ N then shell 2 t i * shell 3 s j else 0

theorem inside (t s N : ℕ) (h : 12*2^(t+1)*3^(s+1) ≤ N) :
    grid t s N = 0 := by
  unfold grid
  refine Eq.trans ?_ (full t s)
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have u : (2:ℕ)^i ≤ 2^(t+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have v : (3:ℕ)^j ≤ 3^(s+1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ite_eq_left ((Nat.mul_le_mul (Nat.mul_le_mul_left 12 u) v).trans h)

theorem outside (t s N : ℕ) (h : grid t s N ≠ 0) :
    N < 6*(12*2^t*3^s) := by
  by_contra! hn
  apply h
  apply inside
  rw [show 12*2^(t+1)*3^(s+1) = 6*(12*2^t*3^s) by ring]
  exact hn

theorem complement (t s N : ℕ) (h : 6*(12*2^t*3^s) ≤ N) :
    grid t s N - shell 2 t 0 * shell 3 s 0 = -1 := by
  rw [initial, initial, inside t s N (by convert h using 1; ring)]
  norm_num

theorem mass (x : ℤ) (t s N : ℕ) (h : 6*(12*2^t*3^s) ≤ N) :
    |x*(grid t s N - shell 2 t 0 * shell 3 s 0)| = |x| := by
  rw [complement t s N h]
  simp

theorem absoluteFloor {α : Type} (E : Finset α) (g : α → ℤ) (t s : α → ℕ) (N : ℕ)
    (h : ∀ a ∈ E, 6*(12*2^(t a)*3^(s a)) ≤ N) (hg : ∀ a ∈ E, 1 ≤ |g a|) :
    (E.card : ℤ) ≤ ∑ a ∈ E, |g a*(grid (t a) (s a) N - shell 2 (t a) 0 * shell 3 (s a) 0)| := by
  calc
    _ = ∑ _a ∈ E, (1:ℤ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [mass _ _ _ _ (h a ha)]
      exact hg a ha

theorem split {α : Type} (E : Finset α) (g K : α → ℤ) :
    (∑ a ∈ E, g a * K a) - (∑ a ∈ E, g a * (K a - 1)) = ∑ a ∈ E, g a := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem budget (L T U D : ℤ) (he : L = T+U) (ht : |T| ≤ 2*D) :
    |L| ≤ |U|+2*D ∧ |U| ≤ |L|+2*D :=
  Transverse.transfer L T U D he ht

end SmallGrid

#print axioms SmallGrid.initial
#print axioms SmallGrid.expired
#print axioms SmallGrid.total
#print axioms SmallGrid.full
#print axioms SmallGrid.inside
#print axioms SmallGrid.outside
#print axioms SmallGrid.complement
#print axioms SmallGrid.mass
#print axioms SmallGrid.absoluteFloor
#print axioms SmallGrid.split
#print axioms SmallGrid.budget
