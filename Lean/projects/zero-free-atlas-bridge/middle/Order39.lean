import Exchange39
open Finset
namespace PrimitiveAtlas
open scoped Classical
noncomputable section

theorem idle (fs : List (ℕ → ℕ)) (n : ℕ) :
    firstSwap fs n = n ↔ ∀ f ∈ fs, f n = n := by
  induction fs with
  | nil => simp [firstSwap]
  | cons f fs ih =>
    by_cases e : f n = n <;> simp [firstSwap,e,ih]

def still (fs : List (ℕ → ℕ)) (s : Finset ℕ) := s.filter fun n => firstSwap fs n = n
def outside (fs : List (ℕ → ℕ)) (s : Finset ℕ) := s.filter fun n => firstSwap fs n ∉ s

lemma splitSum {w : ℕ → ℂ} {fs : List (ℕ → ℕ)} (h : goodList w fs) (s : Finset ℕ) :
    ∑ n ∈ outside fs s, w n + ∑ n ∈ still fs s, w n = ∑ n ∈ s, w n := by
  have sub : still fs s ⊆ survivors fs s := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,Or.inl (mem_filter.mp hn).2⟩
  have eq : survivors fs s \ still fs s = outside fs s := by
    ext n
    simp only [survivors,still,outside,mem_filter,mem_sdiff]
    by_cases e : firstSwap fs n = n <;> simp [e]
  rw [← eq,sum_sdiff sub,← residual h s]

theorem exitInvariant {w : ℕ → ℂ} {fs gs : List (ℕ → ℕ)} (h : goodList w fs)
    (g : goodList w gs) (p : fs.Perm gs) (s : Finset ℕ) :
    ∑ n ∈ outside fs s, w n = ∑ n ∈ outside gs s, w n := by
  have eq : still fs s = still gs s := by
    ext n
    simp only [still,mem_filter,idle,p.mem_iff]
  apply add_right_cancel (b := ∑ n ∈ still fs s, w n)
  rw [splitSum h,eq,splitSum g]
#print axioms exitInvariant
end
end PrimitiveAtlas
