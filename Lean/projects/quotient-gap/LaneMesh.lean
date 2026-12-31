import LaneGrid
open ArithmeticFunction LanePeel
noncomputable section
namespace LaneMesh

def mass (a b : ℕ) := ∑ d ∈ Finset.Ioc a b, |(moebius d : ℝ)|

theorem join (a n b : ℕ) (l : a ≤ n) (h : n ≤ b) :
    Finset.Ioc a n ∪ Finset.Ioc n b = Finset.Ioc a b := by
  ext d
  simp only [Finset.mem_union, Finset.mem_Ioc]
  omega

theorem disjoint (a n b : ℕ) : Disjoint (Finset.Ioc a n) (Finset.Ioc n b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [Finset.mem_Ioc] at *
  omega

theorem splitMass (a n b : ℕ) (l : a ≤ n) (h : n ≤ b) :
    mass a n + mass n b = mass a b := by
  unfold mass
  rw [← Finset.sum_union (disjoint a n b),join a n b l h]

theorem distance (z : ℕ → ℂ) (u : ∀ d, ‖z d‖ ≤ |(moebius d : ℝ)|)
    (a b : ℕ) (h : a ≤ b) : ‖total z b - total z a‖ ≤ mass a b := by
  unfold total
  rw [← join 0 a b (Nat.zero_le _) h,Finset.sum_union (disjoint 0 a b),add_sub_cancel_left]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => u d))

theorem both (z : ℕ → ℂ) (u : ∀ d, ‖z d‖ ≤ |(moebius d : ℝ)|)
    (a n b : ℕ) (l : a ≤ n) (h : n ≤ b) :
    2*‖total z n‖ ≤ ‖total z a‖ + ‖total z b‖ + mass a b := by
  have x := (norm_sub_norm_le (total z n) (total z a)).trans (distance z u a n l)
  have y := norm_sub_norm_le (total z n) (total z b)
  rw [norm_sub_rev] at y
  linarith [y.trans (distance z u n b h), splitMass a n b l h]

theorem sizeF (t : ℝ) (d : ℕ) : ‖f t d‖ = |(moebius d : ℝ)| := by
  rw [f,norm_mul,phase,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_intCast]

theorem sizeG (t : ℝ) (d : ℕ) : ‖g t d‖ ≤ |(moebius d : ℝ)| := by
  have c : ‖ch d‖ ≤ 1 := by unfold ch; split_ifs <;> norm_num
  rw [g,norm_mul,sizeF]
  exact mul_le_of_le_one_right (abs_nonneg _) c

def good (z : ℕ → ℂ) (M : ℝ) (a b : ℕ) :=
  ‖total z a‖ ≤ M*a ∧ ‖total z b‖ ≤ M*b ∧
    (b ≤ a+1 ∨ ‖total z a‖ + ‖total z b‖ + mass a b ≤ 2*M*((a:ℝ)+1))

theorem fill (z : ℕ → ℂ) (u : ∀ d, ‖z d‖ ≤ |(moebius d : ℝ)|)
    (M : ℝ) (m : 0 ≤ M) (a n b : ℕ) (l : a ≤ n) (h : n ≤ b)
    (cert : good z M a b) : ‖total z n‖ ≤ M*n := by
  obtain ⟨x,y,e⟩ := cert
  by_cases i : n = a
  · exact i.symm ▸ x
  by_cases j : n = b
  · exact j.symm ▸ y
  have t : (a:ℝ)+1 ≤ n := by exact_mod_cast (by omega : a+1 ≤ n)
  rcases e with short|wide
  · omega
  · linarith [both z u a n b l h,mul_le_mul_of_nonneg_left t m]

def covers (S : Finset (ℕ × ℕ)) (T N : ℕ) :=
  ∀ n : ℕ, T < n → n ≤ N → ∃ p ∈ S, p.1 ≤ n ∧ n ≤ p.2

def tested (S : Finset (ℕ × ℕ)) (M t : ℝ) :=
  ∀ p ∈ S, good (f t) M p.1 p.2 ∧ good (g t) M p.1 p.2

theorem inputs (S : Finset (ℕ × ℕ)) (T N : ℕ) (M t : ℝ) (m : 0 ≤ M)
    (cover : covers S T N) (checks : tested S M t) : Inputs T N t M := by
  intro n l h
  obtain ⟨p,hp,a,b⟩ := cover n l h
  exact ⟨fill _ (fun d => (sizeF t d).le) M m _ n _ a b (checks p hp).1,
    fill _ (sizeG t) M m _ n _ a b (checks p hp).2⟩

theorem band (K T N J U : ℕ) (M : ℝ) (m : 0 ≤ M) (depth : N ≤ 3^J*T)
    (S : ℕ → Finset (ℕ × ℕ))
    (samples : ∀ k : ℕ, k ≤ K → covers (S k) T N ∧ tested (S k) M k)
    (t : ℝ) (ht : |t| ≤ K) :
    PartnerBand.Source U N t ((1+Real.log 2/2)*(15*M/2+((J:ℝ)+2)*T/((U:ℝ)+1))) := by
  apply LaneGrid.positiveGrid K T N J U M m depth _ t ht
  intro k hk
  exact inputs (S k) T N M k m (samples k hk).1 (samples k hk).2

theorem cutoff900 (M R F : ℝ) (m : 0 ≤ M) (r : 1 ≤ R) (f : 1 ≤ F) :
    1 < R^10 * (2*F^2*((1+Real.log 2/2)*(15*M/2+3*900/901))) := by
  have l := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  calc
    1 < (1:ℝ)^10 * (2*1^2*(1*(3*900/901))) := by norm_num
    _ ≤ _ := by gcongr <;> linarith

end LaneMesh
#print axioms LaneMesh.cutoff900
#print axioms LaneMesh.join
#print axioms LaneMesh.disjoint
#print axioms LaneMesh.splitMass
#print axioms LaneMesh.distance
#print axioms LaneMesh.both
#print axioms LaneMesh.sizeF
#print axioms LaneMesh.sizeG
#print axioms LaneMesh.fill
#print axioms LaneMesh.inputs
#print axioms LaneMesh.band
