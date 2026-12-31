import SlotPower
import LaneTail
open LaneFold PrimeLanes ArithmeticFunction
noncomputable section
namespace StarLane

def raw (t : ℝ) (d : ℕ) : ℂ :=
  (moebius d : ℂ) * Complex.exp (↑(-t * Real.log d) * Complex.I) / d

def Star (a b : ℕ) (t E : ℝ) :=
  ∀ m : ℕ, 0 < m → ∀ c ∈ Finset.range m, ‖cell (Finset.Ioc a b) (raw t) m c‖ ≤ E

theorem marked (a b r m c : ℕ) (t E : ℝ) (e : 0 ≤ E) (s : Star a b t E)
    (pos : 0 < m) (dv : 6 ∣ m) (hc : c ∈ Finset.range m) :
    ‖cell (Finset.Ioc a b) (signal r t) m c‖ ≤ E := by
  have eq : cell (Finset.Ioc a b) (signal r t) m c =
      if c%6 = r then cell (Finset.Ioc a b) (raw t) m c else 0 := by
    unfold cell
    conv_rhs => rw [← Finset.sum_const_zero (s := Finset.Ioc a b), ← Finset.sum_ite_irrel]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : d%m = c
    · have f : d%6 = c%6 := by rw [← Nat.mod_mod_of_dvd d dv,h]
      by_cases u : c%6 = r <;> simp [signal,raw,TypeTwo.mark,h,f,u]
    · simp [h]
  rw [eq]
  split
  · exact s m pos c hc
  · simpa using e

theorem fine (U N p : ℕ) (E : ℝ) (e : 0 ≤ E)
    (s : ∀ t : ℝ, |t| ≤ (U:ℝ)^(2*p) → ∀ a b : ℕ, U ≤ a → b ≤ N → a < b →
      b ≤ 2*a → Star a b t E) : SlotPower.Fine U N p E := by
  intro t ht a b ua bn ab cap r _ c hc
  exact marked a b r 7560 c t E e (s t ht a b ua bn ab cap) (by decide) (by decide) hc

theorem mass (S : Finset ℕ) (z : ℕ → ℂ) (m : ℕ) (pos : 0 < m) :
    ∑ c ∈ Finset.range m, ‖cell S z m c‖ ≤ ∑ d ∈ S, ‖z d‖ := by
  unfold cell
  apply (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d _
  rw [Finset.sum_eq_single_of_mem (d%m) (Finset.mem_range.mpr (Nat.mod_lt _ pos))]
  · simp
  · intro c _ ne
    simp [Ne.symm ne]

theorem unit (a b r : ℕ) (t : ℝ) (cap : b ≤ 2*a) :
    ∑ d ∈ Finset.Ioc a b, ‖signal r t d‖ ≤ 1 := by
  apply (Finset.sum_le_sum (fun d hd => LaneTail.unitCost a r d t (Finset.mem_Ioc.mp hd).1)).trans
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  have u : ((b-a:ℕ):ℝ) ≤ a := by exact_mod_cast (show b-a ≤ a by omega)
  linarith

theorem depth (a b r j : ℕ) (t E : ℝ) (e : 0 ≤ E) (s : Star a b t E) (cap : b ≤ 2*a) :
    LaneFold.level (Finset.Ioc a b) (signal r t) j ∈ Set.Icc 0 E := by
  have pos : 0 < q j := by unfold q; positivity
  change PrimeLanes.level (Finset.Ioc a b) (PrimeLanes.cross (signal r t)) (q j) ∈ _
  rw [squares _ _ _ pos]
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  have l := (mass (Finset.Ioc a b) (signal r t) (q j) pos).trans (unit a b r t cap)
  apply le_trans _ ((mul_le_mul_of_nonneg_left l e).trans_eq (mul_one E))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c hc
  rw [sq]
  exact mul_le_mul_of_nonneg_right (marked a b r _ c t E e s pos (dvd_mul_right 6 _) hc) (norm_nonneg _)

theorem block (a b r i j : ℕ) (t E : ℝ) (e : 0 ≤ E) (s : Star a b t E)
    (cap : b ≤ 2*a) (ij : i ≤ j) :
    |∑ k ∈ Finset.Ico i j, LaneFold.splitCost (Finset.Ioc a b) (signal r t) k| ≤ E := by
  have x := LaneFold.telescope (Finset.Ioc a b) (signal r t) i
  have y := LaneFold.telescope (Finset.Ioc a b) (signal r t) j
  rw [← Finset.sum_range_add_sum_Ico _ ij] at y
  obtain ⟨l,h⟩ := depth a b r i t E e s cap
  obtain ⟨u,v⟩ := depth a b r j t E e s cap
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end StarLane
#print axioms StarLane.marked
#print axioms StarLane.fine
#print axioms StarLane.mass
#print axioms StarLane.unit
#print axioms StarLane.depth
#print axioms StarLane.block
