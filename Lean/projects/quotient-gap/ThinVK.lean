import AnalyticPass
open ArithmeticFunction StarLane PrimeLanes AnalyticPass
noncomputable section
namespace ThinVK

def slice (a b m i : ℕ) := (Finset.Ioc a b).filter (fun d => d%m = i)

theorem count (a b m i : ℕ) : (slice a b m i).card ≤ (b-a)/m+1 := by
  rw [← Finset.card_range ((b-a)/m+1)]
  apply Finset.card_le_card_of_injOn (fun d => (d-a)/m)
  · intro d hd
    have l := Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : d-a ≤ b-a)))
  · intro x hx y hy eq
    obtain ⟨u,s⟩ := Finset.mem_filter.mp hx
    obtain ⟨v,t⟩ := Finset.mem_filter.mp hy
    have l := (Finset.mem_Ioc.mp u).1
    have r := (Finset.mem_Ioc.mp v).1
    have same : (x-a) % m = (y-a) % m := by
      apply Nat.ModEq.add_right_cancel' a
      rw [Nat.sub_add_cancel l.le,Nat.sub_add_cancel r.le]
      exact Eq.trans s t.symm
    have ex := Nat.mod_add_div (x-a) m
    change (x-a)/m = (y-a)/m at eq
    rw [same,eq,Nat.mod_add_div] at ex
    omega

theorem mass (a b m i : ℕ) (t : ℝ) :
    ‖cell (Finset.Ioc a b) (raw t) m i‖ ≤ ((((b-a)/m:ℕ):ℝ)+1) / ((a:ℝ)+1) := by
  rw [cell,← Finset.sum_filter]
  apply (norm_sum_le _ _).trans
  have unit (d : ℕ) (hd : d ∈ slice a b m i) : ‖raw t d‖ ≤ 1/((a:ℝ)+1) := by
    have h := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1
    have mu : ‖(moebius d:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (abs_moebius_le_one (n := d))
    have l : (a:ℝ)+1 ≤ d := by exact_mod_cast h
    rw [raw,norm_div,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_natCast]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) l).trans
      (div_le_div_of_nonneg_right mu (by positivity))
  apply (Finset.sum_le_sum unit).trans
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast count a b m i

theorem thin (a b m i k : ℕ) (t : ℝ) (ha : 3 ≤ a)
    (small : (((b-a)/m:ℕ):ℝ)*(Real.log a)^k ≤ a) :
    ‖cell (Finset.Ioc a b) (raw t) m i‖ * (Real.log a)^k ≤ 1+(k.factorial:ℝ) := by
  have h : (3:ℝ) ≤ a := by exact_mod_cast ha
  have l := Real.log_nonneg (show (1:ℝ) ≤ a by linarith)
  have f := Real.pow_div_factorial_le_exp _ l k
  rw [Real.exp_log (by linarith : (0:ℝ) < a),div_le_iff₀ (by positivity)] at f
  apply (mul_le_mul_of_nonneg_right (mass a b m i t) (pow_nonneg l k)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [show 0 ≤ (k.factorial:ℝ) by positivity]

theorem large (a b m k : ℕ) (_ha : 3 ≤ a) (dy : b ≤ 2*a)
    (big : (Real.log a)^k ≤ m) : (((b-a)/m:ℕ):ℝ)*(Real.log a)^k ≤ a := by
  apply (mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ (((b-a)/m:ℕ):ℝ))).trans
  exact_mod_cast (Nat.div_mul_le_self (b-a) m).trans (by omega : b-a ≤ a)

def Dense : Prop :=
  ∃ c : ℕ, ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ a b : ℕ, 3 ≤ a → a < b → b ≤ 2*a → ∀ t : ℝ, |t| ≤ (a:ℝ)^(2*k) →
      ∀ m : ℕ, 0 < m → (m:ℝ) < (Real.log a)^k →
      (a:ℝ) < (((b-a)/m:ℕ):ℝ)*(Real.log a)^k → ∀ i ∈ Finset.range m,
        ‖cell (Finset.Ioc a b) (raw t) m i‖ * (Real.log a)^k ≤ C * (Real.log a)^c

theorem recover (src : Dense) : VK := by
  obtain ⟨c,h⟩ := src
  refine ⟨c,fun k hk => ?_⟩
  obtain ⟨C,hc,est⟩ := h k hk
  refine ⟨max C (1+k.factorial),hc.trans (le_max_left _ _),?_⟩
  intro a b ha ab dy t ht m hm i hi
  have h3 : (3:ℝ) ≤ a := by exact_mod_cast ha
  have l : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le (by linarith : (0:ℝ) < a)]
    exact Real.exp_one_lt_d9.le.trans (by linarith)
  rcases le_or_gt ((((b-a)/m:ℕ):ℝ)*(Real.log a)^k) (a:ℝ) with sm|gt
  · apply (thin a b m i k t ha sm).trans
    exact (le_max_right C _).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l))
  · have lt := lt_of_not_ge fun big => gt.not_ge (large a b m k ha dy big)
    exact (est a b ha ab dy t ht m hm lt gt i hi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _))

theorem equivalence : Dense ↔ VK := by
  refine ⟨recover,fun src => ?_⟩
  obtain ⟨c,h⟩ := src
  refine ⟨c,fun k hk => ?_⟩
  obtain ⟨C,hc,est⟩ := h k hk
  exact ⟨C,hc,fun a b ha ab dy t ht m hm _ _ => est a b ha ab dy t ht m hm⟩

open LaneFold

theorem perPair (J : Finset ℕ) (j d e : ℕ) (z : ℕ → ℂ) (start : ∀ k ∈ J, j ≤ k) :
    (∑ k ∈ J, |if leaves k d e then LaneFold.cross z d e else 0|) ≤
      if together j d e then |LaneFold.cross z d e| else 0 := by
  by_cases h : ∃ k ∈ J, leaves k d e
  · obtain ⟨k,hk,h⟩ := h
    rw [Finset.sum_eq_single_of_mem k hk,ite_eq_left h,ite_eq_left (nested (start k hk) h.1)]
    intro i _ ne
    simp [show ¬leaves i d e from fun u => ne (LaneFold.unique u h)]
  · push Not at h
    rw [Finset.sum_eq_zero (fun k hk => by rw [ite_eq_right (h k hk),abs_zero])]
    split <;> simp

theorem variation (a b r j : ℕ) (t : ℝ) (J : Finset ℕ) (start : ∀ k ∈ J, j ≤ k) :
    (∑ k ∈ J, |LaneFold.splitCost (Finset.Ioc a b) (signal r t) k|) ≤ LaneTail.budget a b j := by
  let S := Finset.Ioc a b
  let z := signal r t
  let w := fun k d e => |if leaves k d e then LaneFold.cross z d e else 0|
  calc
    _ ≤ ∑ k ∈ J, ∑ d ∈ S, ∑ e ∈ S, w k d e := by
      apply Finset.sum_le_sum
      intro k _
      unfold LaneFold.splitCost
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ S, (LaneTail.cap a b j : ℝ) * (1/((a:ℝ)+1))^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro d hd
      rw [Finset.sum_comm]
      apply (Finset.sum_le_sum (fun e _ => perPair J j d e z start)).trans
      rw [← Finset.sum_filter]
      apply (Finset.sum_le_sum (fun e he => LaneTail.pairCost a r d e t
        (Finset.mem_Ioc.mp hd).1 (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1)).trans
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (LaneTail.count a b j d)) (by positivity)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,show S = Finset.Ioc a b from rfl,Nat.card_Ioc,LaneTail.budget,mul_assoc]

theorem tail (a b r j : ℕ) (t : ℝ) (J : Finset ℕ) (start : ∀ k ∈ J, j ≤ k) (dy : b ≤ 2*a) :
    (∑ k ∈ J, |LaneFold.splitCost (Finset.Ioc a b) (signal r t) k|) ≤
      1/(q j:ℝ) + 1/((a:ℝ)+1) := by
  exact (variation a b r j t J start).trans (LaneTail.coarse a b j dy)

theorem lattice900 (r : ℕ) (t : ℝ) (J : Finset ℕ) (start : ∀ k ∈ J, 7 ≤ k) :
    (∑ k ∈ J, |LaneFold.splitCost (Finset.Ioc 900 1800) (signal r t) k|) ≤ 1800/811801 := by
  apply (variation 900 1800 r 7 t J start).trans
  norm_num [LaneTail.budget,LaneTail.cap,q]

end ThinVK
#print axioms ThinVK.lattice900
#print axioms ThinVK.perPair
#print axioms ThinVK.variation
#print axioms ThinVK.tail
#print axioms ThinVK.count
#print axioms ThinVK.mass
#print axioms ThinVK.thin
#print axioms ThinVK.large
#print axioms ThinVK.recover
#print axioms ThinVK.equivalence
