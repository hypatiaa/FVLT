import LaneFold
open ArithmeticFunction TypeTwo PartnerBand LaneFold
open scoped ComplexConjugate
noncomputable section
namespace LaneTail

def row (a b j d : ℕ) := (Finset.Ioc a b).filter (together j d)
def cap (a b j : ℕ) := (b-a-1)/q j + 1

theorem count (a b j d : ℕ) : (row a b j d).card ≤ cap a b j := by
  rw [← Finset.card_range (cap a b j)]
  apply Finset.card_le_card_of_injOn (fun e => (e-(a+1))/q j)
  · intro e he
    have m := Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : e-(a+1) ≤ b-a-1)))
  · intro x hx y hy eq
    obtain ⟨u,s⟩ := Finset.mem_filter.mp hx
    obtain ⟨v,t⟩ := Finset.mem_filter.mp hy
    have l := (Finset.mem_Ioc.mp u).1
    have r := (Finset.mem_Ioc.mp v).1
    have same : (x-(a+1)) % q j = (y-(a+1)) % q j := by
      apply Nat.ModEq.add_right_cancel' (a+1)
      rw [Nat.sub_add_cancel l,Nat.sub_add_cancel r]
      exact Eq.trans (Eq.symm s) t
    have ex := Nat.mod_add_div (x-(a+1)) (q j)
    change (x-(a+1))/q j = (y-(a+1))/q j at eq
    rw [same,eq,Nat.mod_add_div] at ex
    omega

theorem unitCost (a r d : ℕ) (t : ℝ) (l : a < d) :
    ‖signal r t d‖ ≤ 1/((a:ℝ)+1) := by
  have mu : ‖(moebius d:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (abs_moebius_le_one (n := d))
  have mk : ‖(mark r d:ℂ)‖ ≤ 1 := by unfold mark; split <;> norm_num
  have m : (a:ℝ)+1 ≤ d := by exact_mod_cast l
  rw [signal,norm_div,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_natCast]
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) m)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_right mu (norm_nonneg _)).trans (by simpa using mk)

theorem pairCost (a r d e : ℕ) (t : ℝ) (l : a < d) (h : a < e) :
    |cross (signal r t) d e| ≤ (1/((a:ℝ)+1))^2 := by
  unfold cross
  apply le_trans (Complex.abs_re_le_norm _)
  rw [norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul (unitCost a r d t l) (unitCost a r e t h) (norm_nonneg _) (by positivity)

def budget (a b j : ℕ) : ℝ := ((b-a : ℕ):ℝ) * cap a b j * (1/((a:ℝ)+1))^2

theorem bound (a b r j : ℕ) (t : ℝ) :
    |level (Finset.Ioc a b) (signal r t) j| ≤ budget a b j := by
  unfold level
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have h (d : ℕ) (hd : d ∈ Finset.Ioc a b) :
      |∑ e ∈ Finset.Ioc a b, if together j d e then cross (signal r t) d e else 0| ≤
      cap a b j * (1/((a:ℝ)+1))^2 := by
    rw [← Finset.sum_filter]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply le_trans (Finset.sum_le_sum (fun e he =>
      pairCost a r d e t (Finset.mem_Ioc.mp hd).1 (Finset.mem_Ioc.mp (Finset.mem_filter.mp he).1).1))
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count a b j d)) (by positivity)
  apply le_trans (Finset.sum_le_sum h)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc,budget,mul_assoc]

theorem coarse (a b j : ℕ) (h : b ≤ 2*a) :
    budget a b j ≤ 1/(q j:ℝ) + 1/((a:ℝ)+1) := by
  have qp : (0:ℝ) < q j := by unfold q; positivity
  have m : ((b-a : ℕ):ℝ) ≤ (a:ℝ)+1 := by exact_mod_cast (by omega : b-a ≤ a+1)
  have d : ((b-a-1 : ℕ)/q j : ℕ) * q j ≤ a+1 :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  have e : (cap a b j:ℝ) ≤ ((a:ℝ)+1)/(q j:ℝ)+1 := by
    rw [cap,Nat.cast_add,Nat.cast_one]
    apply add_le_add_left
    rw [le_div_iff₀ qp]
    exact_mod_cast d
  unfold budget
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul m e (by positivity) (by positivity))
    (by positivity))
  apply le_of_eq
  field_simp

def early (a b r J : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range J, splitCost (Finset.Ioc a b) (signal r t) j

theorem truncation (a b r J : ℕ) (t : ℝ) (h : b ≤ 2*a) :
    |‖lane r t a b‖^2 - early a b r J t| ≤ 1/(q J:ℝ) + 1/((a:ℝ)+1) := by
  rw [← start,telescope _ _ J,early,add_sub_cancel_right]
  exact (bound a b r J t).trans (coarse a b J h)

theorem source (U N J : ℕ) (t V : ℝ) (v : 0 ≤ V)
    (width : 4 ≤ V^2*(q J:ℝ)) (cut : 4 ≤ V^2*((U:ℝ)+1))
    (signs : ∀ a b : ℕ, U ≤ a → b ≤ N → a < b → b ≤ 2*a →
      ∀ r : ℕ, r = 1 ∨ r = 5 → early a b r J t ≤ V^2/2) :
    Source U N t V := by
  intro a b ha hb ab h r hr
  have u : (U:ℝ) ≤ a := by exact_mod_cast ha
  have qp : (0:ℝ) < q J := by unfold q; positivity
  have w : 1/(q J:ℝ) ≤ V^2/4 := by rw [div_le_div_iff₀ qp (by norm_num)]; linarith
  have c : 1/((a:ℝ)+1) ≤ V^2/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left u (sq_nonneg V)]
  have up := (abs_le.mp (truncation a b r J t h)).2
  have sg := signs a b ha hb ab h r hr
  nlinarith

theorem example900 (r : ℕ) (t : ℝ) :
    |‖lane r t 900 1800‖^2 - early 900 1800 r 7 t| ≤ 1800/811801 := by
  rw [← start,telescope _ _ 7,early,add_sub_cancel_right]
  apply (bound 900 1800 r 7 t).trans
  norm_num [budget,cap,q]

end LaneTail
#print axioms LaneTail.example900
#print axioms LaneTail.coarse
#print axioms LaneTail.truncation
#print axioms LaneTail.source
#print axioms LaneTail.count
#print axioms LaneTail.unitCost
#print axioms LaneTail.pairCost
#print axioms LaneTail.bound
