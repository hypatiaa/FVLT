import Mixed
open Finset Mixed
namespace Cap
def obeys (U : ℕ) (w : ℕ → ℤ) : Prop :=
  (∀ i, |w i| ≤ 1) ∧ ∀ n m : ℕ, Squarefree n → Squarefree m →
    let a := cut U n
    let b := cut U m
    (0 < a*b ∧ cross a b (w n) (w m) ≤ 0) ∨
    (a*b < 0 ∧ 0 ≤ cross a b (w n) (w m))

theorem freeSigns {U : ℕ} (hu : 1 ≤ U) (w : ℕ → ℤ) (h : ∀ i, |w i| ≤ 1) :
    obeys U w := ⟨h,fun n m hn hm => equalCutDirection hu hn hm _ _ (h n) (h m)⟩

def bad (T : Finset ℕ) (s : ℕ → Finset Pair) (B : ℤ) (w : ℕ → ℤ) :=
  T.filter fun t => B < corr (s t) w

theorem sharp {U : ℕ} (hu : 1 ≤ U) (T : Finset ℕ) (s : ℕ → Finset Pair)
    (B : ℤ) (G : ℕ) :
    (∀ w, obeys U w → (bad T s B w).card ≤ G) ↔
    (T.filter fun t => B < ((s t).card : ℤ)).card ≤ G := by
  constructor
  · intro h
    simpa [bad,corr] using h (fun _ => 1) (freeSigns hu _ (by simp))
  · intro h w hw
    refine le_trans (card_le_card ?_) h
    intro t ht
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨ht, lt_of_lt_of_le lt ?_⟩
    calc
      corr (s t) w ≤ ∑ _p ∈ s t, (1:ℤ) := by
        apply sum_le_sum
        intro p _
        exact le_trans (le_abs_self _) (by rw [abs_mul]; simpa using mul_le_mul (hw.1 p.1) (hw.1 p.2) (abs_nonneg _) (by decide))
      _ = _ := by simp

theorem noDilation {Y n k : ℕ} (hn : Y ≤ n) (hk : 2 ≤ k) : 2*Y ≤ k*n :=
  Nat.mul_le_mul hk hn

theorem cycle (x y z : ℤ) (hy : y*y = 1) : (x*y)*(y*z) = x*z := by
  calc
    _ = x*(y*y)*z := by ring
    _ = _ := by rw [hy,mul_one]

#print axioms sharp
#print axioms freeSigns
#print axioms noDilation
#print axioms cycle
def phase6 (i : ℕ) : ℤ := if i % 6 = 1 then 1 else -1

theorem phaseObeys {U : ℕ} (hu : 1 ≤ U) : obeys U phase6 := by
  apply freeSigns hu
  intro i
  unfold phase6
  split <;> decide

theorem lockedGap (s : Finset Pair) (h : ∀ p ∈ s, p.1 % 6 = p.2 % 6) :
    corr s phase6 = s.card := by
  calc
    corr s phase6 = ∑ _p ∈ s, (1:ℤ) := by
      refine sum_congr rfl fun p hp => ?_
      unfold phase6
      rw [h p hp]
      split <;> decide
    _ = _ := by simp

theorem jointSufficient (K : ℤ) (T : Finset ℕ) (s : ℕ → Finset Pair) (B : ℤ) (G : ℕ)
    (w : ℕ → ℤ) (h : ∀ R ⊆ T, R.card = G+1 →
    ∑ t ∈ R, K * corr (s t) w ≤ (R.card : ℤ)*B) :
    (T.filter fun t => B < K * corr (s t) w).card ≤ G := by
  by_contra! fail
  obtain ⟨R,sub,size⟩ := exists_subset_card_eq (Nat.succ_le_of_lt fail)
  have small := h R (sub.trans (filter_subset _ _)) size
  have pos : R.Nonempty := card_pos.mp (by omega)
  have high : (∑ _t ∈ R, B) < ∑ t ∈ R, K * corr (s t) w :=
    sum_lt_sum_of_nonempty pos fun t ht => (mem_filter.mp (sub ht)).2
  simp only [sum_const,nsmul_eq_mul] at high
  exact (not_lt_of_ge small) high

#print axioms phaseObeys
#print axioms lockedGap
#print axioms jointSufficient
end Cap
