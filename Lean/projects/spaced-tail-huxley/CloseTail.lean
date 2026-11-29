import DyadicKernel
import Mass
import Sixth
import GridMixed

namespace AtlasLog.Huxley
open Finset LowerEdgeTrilinear EqualBudget EqualMixed GridMixed DyadicKernel
noncomputable section

def Majorant (N : ℝ) (d : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, ‖a n‖ ≤ (n.divisors.card : ℝ)^d

def massBound (N : ℝ) (d : ℕ) := (1+Real.log (2*N))^(2^(d*2))
def tailBound (C N W Q : ℝ) (d : ℕ) := 16*(C*massBound N d)^3*logWeight (Q*W^4)
def levels (N : ℝ) (d : ℕ) := ⌈((d:ℝ)+1)*Real.log (2*N)/Real.log 2⌉₊

theorem height_le_levels {N : ℝ} (hn : 1≤N) {d : ℕ} {a : ℕ → ℂ} (h : Majorant N d a) :
    height N a ≤ 2^levels N d := by
  have npos : 0 < 2*N := by linarith
  have lb : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : ((Ioc ⌊N⌋₊ ⌊2*N⌋₊).card:ℝ) ≤ 2*N := by
    rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans (Nat.floor_le npos.le)
  calc height N a ≤ ∑ _n ∈ Ioc ⌊N⌋₊ ⌊2*N⌋₊, (2*N)^d := by
         apply sum_le_sum; intro n hn'
         have hp : (n.divisors.card : ℝ) ≤ 2*N := by
           calc _ ≤ (n:ℝ) := by exact_mod_cast Nat.card_divisors_le_self n
                _ ≤ _ := (Nat.cast_le.mpr (mem_Ioc.mp hn').2).trans (Nat.floor_le npos.le)
         exact (h n hn').trans (pow_le_pow_left₀ (by positivity) hp d)
       _ ≤ (2*N)^(d+1) := by simp only [sum_const, nsmul_eq_mul, pow_succ]; rw [mul_comm ((2*N)^d)]; gcongr
       _ ≤ _ := by
         apply (Real.log_le_log_iff (pow_pos npos _) (by positivity)).mp
         rw [Real.log_pow, Real.log_pow]
         have hh := (div_le_iff₀ lb).mp (Nat.le_ceil (((d:ℝ)+1)*Real.log (2*N)/Real.log 2))
         simpa [levels] using hh

theorem spaced_tail {C N W Q : ℝ} (hc : 1≤C) (hn : 1≤N) (hq : 0<Q)
    (kernel_est : ∀ t : ℝ,
      (|t|≤N/2 → ‖kernel N t‖ ≤ C*(N/(1+|t|))) ∧
      ‖kernel N t‖ ≤ C*(N/(1+|t|)+Real.sqrt |t|))
    (d : ℕ) (a : ℕ → ℂ) (h : Majorant N d a) :
    SpacedTail N W Q (tailBound C N W Q d) a := by
  intro χ T lo hi j s large sep
  let G := massBound N d
  have hg : 1≤G := one_le_pow₀ (by linarith [Real.log_nonneg (show 1≤2*N by linarith)]) 
  have e : energy N a χ ≤ G := by
    rw [energy_eq]
    exact DivisorMass.twisted_dyadic_mass hn d a χ h
  have bound := count_from_kernel s N T ((2:ℝ)^j) G C (fun x y => ‖kernel N (y-x)‖)
    (zero_lt_one.trans_le hn) (hq.trans_le lo).le (by positivity) hg hc sep
    (fun t ht => (large t ht).2.1) (by
      intro f fs
      exact (gram_poly N a χ f ((2:ℝ)^j) (by positivity) (fun t ht => (large t (fs ht)).2.2)).trans
        (mul_le_mul_of_nonneg_right e (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)))
    (fun x _ y _ small => by simpa only [abs_sub_comm y x] using (kernel_est (y-x)).1 (by simpa [abs_sub_comm] using small))
    (fun x _ y _ => by simpa only [abs_sub_comm y x] using (kernel_est (y-x)).2)
  apply bound.trans
  have mono : logWeight T ≤ logWeight (Q*W^4) := by
    unfold logWeight
    gcongr
  unfold tailBound
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mono (by positivity))
  have ht : 0 ≤ T := (hq.trans_le lo).le
  unfold tail
  exact add_nonneg (by positivity) (mul_nonneg ht (le_min (by positivity) (by positivity)))

/-- Fully instantiated finite count with one absolute kernel constant. -/
theorem uniform_spaced_tail : ∃ C : ℝ, 1≤C ∧ ∀ (N W Q : ℝ), 1≤N → 0<Q →
    ∀ (d : ℕ) (a : ℕ → ℂ), Majorant N d a →
      SpacedTail N W Q (tailBound C N W Q d) a := by
  obtain ⟨C,hc,k⟩ := kernel_bounds
  exact ⟨C,hc,fun N _ _ hn hq d a h => spaced_tail hc hn hq (k N hn) d a h⟩

/-- The equal-length mixed moment with (3.7) as its sole oscillation input. -/
theorem equal_mixed_moment : ∃ C : ℝ, 1≤C ∧ ∀ (X W Q K : ℝ) (d : ℕ) (a b v : ℕ → ℂ),
    1≤X → 1≤W → 0<Q → 0≤K → W≤X^(1/40000:ℝ) → Q≤X^(247/600:ℝ) →
    let N := X^(1/3:ℝ)
    Majorant N d a → Majorant N d b → Majorant N d v → HighFrequency N W Q K v →
    MixedMoment X N N N W Q (2+(levels N d:ℝ)*(3*tailBound C N W Q d)*(4*K+8)) a b v := by
  obtain ⟨C,hc,all⟩ := uniform_spaced_tail
  refine ⟨C,hc,?_⟩
  intro X W Q K d a b v hx hw hq hk wm qm
  dsimp only
  intro ma mb mv high
  have hn : 1 ≤ X^(1/3:ℝ) := Real.one_le_rpow hx (by norm_num)
  have pp : 0 ≤ tailBound C (X^(1/3:ℝ)) W Q d := by
    unfold tailBound massBound
    have := Real.log_nonneg (show 1≤2*X^(1/3:ℝ) by linarith)
    have := weight_nonneg (T := Q*W^4)
    positivity
  exact AtlasLog.GridMixed.equal_mixed_of_spaced X W Q K _ _ a b v hx hw hq hk pp wm qm
    (height_le_levels hn ma) (height_le_levels hn mb) (height_le_levels hn mv) high
    (all _ W Q hn hq d a ma) (all _ W Q hn hq d b mb) (all _ W Q hn hq d v mv)

end
end AtlasLog.Huxley
