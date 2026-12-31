import LanePeel
open PartnerBand LanePeel
noncomputable section
namespace LaneGrid

theorem chord (x : ℝ) : ‖Complex.exp ((x:ℂ)*Complex.I) - 1‖ ≤ |x| := by
  have e := Complex.sq_norm (Complex.exp ((x:ℂ)*Complex.I) - 1)
  rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im] at e
  nlinarith [Real.sin_sq_add_cos_sq x,Real.one_sub_sq_div_two_le_cos (x:=x),
    abs_nonneg x,sq_abs x]

theorem variation (u : ℝ) (b : ℕ) (h : 0 < b) :
    ‖phase u b - phase u (b+1)‖ ≤ |u| *(Real.log (b+1)-Real.log b) := by
  have l := Real.log_le_log (by positivity : (0:ℝ) < b) (by linarith : (b:ℝ) ≤ b+1)
  let x := -u*(Real.log (b+1)-Real.log b)
  have e : phase u (b+1) - phase u b = phase u b * (Complex.exp ((x:ℂ)*Complex.I)-1) := by
    unfold phase x
    rw [mul_sub,mul_one,← Complex.exp_add,Nat.cast_add,Nat.cast_one,← add_mul,← Complex.ofReal_add]
    ring_nf
  rw [norm_sub_rev,e,norm_mul,phase,Complex.norm_exp_ofReal_mul_I,one_mul]
  apply (chord x).trans
  unfold x
  rw [abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr l)]

theorem advance (r a b : ℕ) (s u : ℝ) (h : a ≤ b) :
    lane r (s+u) a (b+1) - lane r s a (b+1)*phase u (b+1) =
    lane r (s+u) a b - lane r s a b*phase u b +
      lane r s a b*(phase u b-phase u (b+1)) := by
  have e : Finset.Ioc a (b+1) = insert (b+1) (Finset.Ioc a b) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_Ioc]
    omega
  have k : phase (s+u) (b+1) = phase s (b+1)*phase u (b+1) := by
    unfold phase
    rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    ring_nf
  unfold lane
  simp only [e,Finset.sum_insert (show b+1 ∉ Finset.Ioc a b by simp)]
  unfold phase at *
  rw [k]
  ring

theorem error (r a b : ℕ) (s u V : ℝ) (h : a < b)
    (p : ∀ n, a < n → n ≤ b → ‖lane r s a n‖ ≤ V) :
    ‖lane r (s+u) a b - lane r s a b*phase u b‖ ≤
      V*|u| *(Real.log b - Real.log (a+1)) := by
  induction b, h using Nat.le_induction with
  | base =>
    rw [advance _ _ _ _ _ le_rfl]
    simp [lane]
  | succ n h ih =>
    rw [advance _ _ _ _ _ (by omega)]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Nat.cast_add,Nat.cast_one]
    have l := ih (fun i ai ni => p i ai (by omega))
    have v := mul_le_mul (p n h (by omega)) (variation u n (by omega))
      (norm_nonneg _) ((norm_nonneg _).trans (p n h (by omega)))
    linarith

theorem shift (r a b : ℕ) (s u V : ℝ) (h : a < b) (cap : b ≤ 2*a)
    (p : ∀ n, a < n → n ≤ b → ‖lane r s a n‖ ≤ V) :
    ‖lane r (s+u) a b‖ ≤ (1+|u| *Real.log 2)*V := by
  have m := p b h le_rfl
  have v := (norm_nonneg _).trans m
  have l := Real.log_le_log (show (0:ℝ) < b by exact_mod_cast (by omega : 0 < b))
    (show (b:ℝ) ≤ 2*(a+1:ℝ) by exact_mod_cast (by omega : b ≤ 2*(a+1)))
  rw [Real.log_mul (by norm_num) (by positivity)] at l
  have k := norm_sub_norm_le (lane r (s+u) a b) (lane r s a b*phase u b)
  rw [norm_mul,phase,Complex.norm_exp_ofReal_mul_I,mul_one] at k
  have w := error r a b s u V h p
  unfold phase at w
  linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ V*|u| by positivity)]

theorem nearest (K : ℕ) (t : ℝ) (h : |t| ≤ K) :
    ∃ k : ℤ, |k| ≤ (K:ℤ) ∧ |t-(k:ℝ)| ≤ 1/2 := by
  let k := ⌊t+1/2⌋
  have l : (k:ℝ) ≤ t+1/2 := Int.floor_le _
  have u : t+1/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨a,b⟩ := abs_le.mp h
  have x : k < (K:ℤ)+1 := by exact_mod_cast (by linarith : (k:ℝ) < (K:ℝ)+1)
  have y : -(K:ℤ)-1 < k := by exact_mod_cast (by linarith : -(K:ℝ)-1 < (k:ℝ))
  exact ⟨k,abs_le.mpr ⟨by omega,by omega⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem grid (K U N : ℕ) (V : ℝ) (v : 0 ≤ V)
    (samples : ∀ k : ℤ, |k| ≤ (K:ℤ) → Source U N k V)
    (t : ℝ) (ht : |t| ≤ K) :
    Source U N t ((1+Real.log 2/2)*V) := by
  obtain ⟨k,hk,near⟩ := nearest K t ht
  intro a b ua bn ab cap r hr
  have e := shift r a b k (t-k) V ab cap (fun n l h =>
    samples k hk a n ua (h.trans bn) l (h.trans cap) r hr)
  rw [add_sub_cancel] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_right _ v
  linarith [mul_le_mul_of_nonneg_right near (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem twoTwists (K T N J U : ℕ) (M : ℝ) (m : 0 ≤ M) (depth : N ≤ 3^J*T)
    (samples : ∀ k : ℤ, |k| ≤ (K:ℤ) → Inputs T N k M)
    (t : ℝ) (ht : |t| ≤ K) :
    Source U N t ((1+Real.log 2/2)*(15*M/2+((J:ℝ)+2)*T/((U:ℝ)+1))) := by
  exact grid K U N _ (by positivity) (fun k hk =>
    LanePeel.source T N J U k M m depth (samples k hk)) t ht

open scoped ComplexConjugate
theorem reflect (r a b : ℕ) (t : ℝ) :
    lane r (-t) a b = conj (lane r t a b) := by
  unfold lane
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_div₀,map_mul,map_mul,← Complex.exp_conj,map_mul]
  rw [Complex.conj_ofReal,Complex.conj_I,Complex.conj_ofReal]
  simp

theorem positiveGrid (K T N J U : ℕ) (M : ℝ) (m : 0 ≤ M) (depth : N ≤ 3^J*T)
    (samples : ∀ k : ℕ, k ≤ K → Inputs T N k M)
    (t : ℝ) (ht : |t| ≤ K) :
    Source U N t ((1+Real.log 2/2)*(15*M/2+((J:ℝ)+2)*T/((U:ℝ)+1))) := by
  apply grid K U N _ (by positivity) _ t ht
  intro k hk a b ua bn ab cap r hr
  have l : k.natAbs ≤ K := by
    have e := abs_le.mp hk
    omega
  have w := LanePeel.source T N J U k.natAbs M m depth (samples k.natAbs l)
    a b ua bn ab cap r hr
  have eq : (k.natAbs:ℝ) = |(k:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    simp
  rw [eq] at w
  rcases le_total 0 (k:ℝ) with h|h
  · rwa [abs_of_nonneg h] at w
  · rwa [abs_of_nonpos h,reflect,Complex.norm_conj] at w

end LaneGrid
#print axioms LaneGrid.reflect
#print axioms LaneGrid.positiveGrid
#print axioms LaneGrid.nearest
#print axioms LaneGrid.grid
#print axioms LaneGrid.twoTwists
#print axioms LaneGrid.chord
#print axioms LaneGrid.variation
#print axioms LaneGrid.advance
#print axioms LaneGrid.error
#print axioms LaneGrid.shift
