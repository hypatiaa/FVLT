import LaneAbel
open ArithmeticFunction TypeTwo LaneAbel
noncomputable section
namespace LanePeel

def phase (t : ℝ) (d : ℕ) := Complex.exp (↑(-t * Real.log d) * Complex.I)
def f (t : ℝ) (d : ℕ) := (moebius d : ℂ) * phase t d
def ch (d : ℕ) : ℂ := if d%3 = 1 then 1 else if d%3 = 2 then -1 else 0
def g (t : ℝ) (d : ℕ) := f t d * ch d
def cut (p : ℕ) (z : ℕ → ℂ) (n : ℕ) := if p ∣ n then 0 else z n
def total (z : ℕ → ℂ) (b : ℕ) := ∑ n ∈ Finset.Ioc 0 b, z n

theorem twist (p n : ℕ) (t : ℝ) (hp : Nat.Prime p) (hn : 0 < n) :
    f t (p*n) = -phase t p * cut p (f t) n := by
  by_cases h : p ∣ n
  · have ns : ¬Squarefree (p*n) := fun s => hp.ne_one (Nat.isUnit_iff.mp (s p (mul_dvd_mul_left p h)))
    simp [f,moebius_eq_zero_of_not_squarefree ns,cut,h]
  have pp := hp.pos
  rw [cut,ite_eq_right h]
  unfold f phase
  rw [isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr h),
    moebius_apply_prime hp,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  push_cast
  ring

theorem peel (p b : ℕ) (hp : 0 < p) (z : ℕ → ℂ) (c : ℂ)
    (recurs : ∀ n, 0 < n → z (p*n) = c * cut p z n) :
    total (cut p z) b = total z b - c * total (cut p z) (b/p) := by
  have e : c * total (cut p z) (b/p) = ∑ d ∈ (Finset.Ioc 0 b).filter (p ∣ ·), z d := by
    rw [total,Finset.mul_sum]
    apply Finset.sum_bij (fun n _ => p*n)
    · intro n hn
      obtain ⟨l,r⟩ := Finset.mem_Ioc.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by positivity,by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp r⟩,dvd_mul_right _ _⟩
    · intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_left hp eq
    · intro d hd
      obtain ⟨m,n,rfl⟩ := Finset.mem_filter.mp hd
      have l := Finset.mem_Ioc.mp m
      exact ⟨n,Finset.mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left l.1,
        (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm];exact l.2)⟩,rfl⟩
    · intro n hn
      exact (recurs n (Finset.mem_Ioc.mp hn).1).symm
  rw [e,Finset.sum_filter,total,total,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold cut
  split <;> simp

theorem small (p b : ℕ) (z : ℕ → ℂ) (h : ∀ n, ‖z n‖ ≤ 1) :
    ‖total (cut p z) b‖ ≤ (b:ℝ) := by
  unfold total
  apply (norm_sum_le _ _).trans
  have e (n : ℕ) : ‖cut p z n‖ ≤ 1 := by unfold cut; split; simp; exact h n
  apply (Finset.sum_le_sum (fun n _ => e n)).trans
  simp

theorem halve (b T : ℕ) (M : ℝ) (m : 0 ≤ M) (z : ℕ → ℂ) (c : ℂ)
    (normc : ‖c‖ = 1) (unitz : ∀ n, ‖z n‖ ≤ 1)
    (recurs : ∀ n, 0 < n → z (2*n) = c * cut 2 z n)
    (src : ∀ n : ℕ, T < n → n ≤ b → ‖total z n‖ ≤ M*n) :
    ‖total (cut 2 z) b‖ ≤ 2*M*b+T := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases h : b ≤ T
    · exact (small _ _ _ unitz).trans ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_left (by positivity)))
    have lt : b/2 < b := by omega
    rw [peel 2 b (by decide) z c recurs]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,normc,one_mul]
    have k := ih (b/2) lt (fun n l r => src n l (r.trans lt.le))
    have v : (2:ℝ)*((b/2:ℕ):ℝ) ≤ b := by exact_mod_cast (by omega : 2*(b/2) ≤ b)
    nlinarith [src b (by omega) le_rfl,mul_le_mul_of_nonneg_left v m]

theorem unitF (t : ℝ) (n : ℕ) : ‖f t n‖ ≤ 1 := by
  rw [f,norm_mul,phase,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := n))

theorem oddTwist (t : ℝ) (n : ℕ) (h : 0 < n) :
    g t (2*n) = phase t 2 * cut 2 (g t) n := by
  have e : ch (2*n) = -ch n := by
    unfold ch
    split_ifs <;> first | omega | ring
  rw [g,twist _ _ _ (by decide) h,e]
  unfold cut g
  split <;> ring

theorem thirdTwist (t : ℝ) (n : ℕ) (h : 0 < n) :
    cut 2 (f t) (3*n) = -phase t 3 * cut 3 (cut 2 (f t)) n := by
  have e : 2 ∣ 3*n ↔ 2 ∣ n := by omega
  unfold cut
  simp only [e]
  rw [twist _ _ _ (by decide) h,cut]
  split_ifs <;> ring

theorem third (b T J : ℕ) (M t : ℝ) (m : 0 ≤ M) (depth : b ≤ 3^J*T)
    (src : ∀ n : ℕ, T < n → n ≤ b → ‖total (f t) n‖ ≤ M*n) :
    ‖total (cut 3 (cut 2 (f t))) b‖ ≤ 3*M*b+((J:ℝ)+1)*T := by
  have unit (n : ℕ) : ‖cut 2 (f t) n‖ ≤ 1 := by unfold cut; split; simp; exact unitF t n
  induction J generalizing b with
  | zero =>
    simp only [pow_zero,one_mul] at depth
    simp only [Nat.cast_zero,zero_add,one_mul]
    exact (small _ _ _ unit).trans ((Nat.cast_le.mpr depth).trans (le_add_of_nonneg_left (by positivity)))
  | succ j ih =>
    rw [peel 3 b (by decide) _ _ (thirdTwist t)]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_neg,phase,Complex.norm_exp_ofReal_mul_I,one_mul]
    have l := halve b T M m (f t) (-phase t 2)
      (by rw [norm_neg,phase,Complex.norm_exp_ofReal_mul_I]) (unitF t)
      (fun n h => twist 2 n t (by decide) h) src
    rw [pow_succ,mul_right_comm] at depth
    have r := ih (b/3) (by omega) (fun n u v => src n u (by omega))
    have v : (3:ℝ)*((b/3:ℕ):ℝ) ≤ b := by exact_mod_cast (by omega : 3*(b/3) ≤ b)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left v m]

def sign (r : ℕ) : ℂ := if r = 1 then 1 else -1

theorem combine (r b : ℕ) (t : ℝ) (hr : r = 1 ∨ r = 5) :
    2 * pref r t 0 b = total (cut 3 (cut 2 (f t))) b + sign r * total (cut 2 (g t)) b := by
  rw [pref,total,total,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold cut g f ch raw mark phase sign
  rcases hr with rfl|rfl <;> norm_num <;> split_ifs <;> first | omega | (push_cast; ring)

def Inputs (T N : ℕ) (t M : ℝ) : Prop :=
  ∀ n : ℕ, T < n → n ≤ N → ‖total (f t) n‖ ≤ M*n ∧ ‖total (g t) n‖ ≤ M*n

theorem prefixCost (T N J r b : ℕ) (t M : ℝ) (m : 0 ≤ M) (depth : N ≤ 3^J*T)
    (src : Inputs T N t M) (hr : r = 1 ∨ r = 5) (hb : b ≤ N) :
    2*‖pref r t 0 b‖ ≤ 5*M*b+((J:ℝ)+2)*T := by
  have unit (n : ℕ) : ‖g t n‖ ≤ 1 := by
    rw [g,norm_mul]
    have c : ‖ch n‖ ≤ 1 := by unfold ch; split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_left c (norm_nonneg _)).trans (by simpa using unitF t n)
  have a := third b T J M t m (hb.trans depth) (fun n l h => (src n l (h.trans hb)).1)
  have v := halve b T M m (g t) (phase t 2) (by rw [phase,Complex.norm_exp_ofReal_mul_I])
    unit (oddTwist t) (fun n l h => (src n l (h.trans hb)).2)
  have z := norm_add_le (total (cut 3 (cut 2 (f t))) b) (sign r * total (cut 2 (g t)) b)
  rw [← combine r b t hr,norm_mul,norm_mul,show ‖sign r‖ = 1 by unfold sign; split <;> norm_num,
    one_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at z
  linarith

theorem laneCost (T N J r a b : ℕ) (t M : ℝ) (m : 0 ≤ M) (depth : N ≤ 3^J*T)
    (src : Inputs T N t M) (hr : r = 1 ∨ r = 5) (hb : b ≤ N) (ab : a < b) :
    ‖PartnerBand.lane r t a b‖ ≤
      (5*M*((a:ℝ)+b)/2+((J:ℝ)+2)*T)/((a:ℝ)+1) := by
  apply sharp _ _ _ _ _ ab
  intro n l h
  have eq : pref r t a n = pref r t 0 n - pref r t 0 a := by
    unfold pref
    rw [eq_sub_iff_add_eq,add_comm,← Finset.sum_union (by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      simp only [Finset.mem_Ioc] at *
      omega : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a n))]
    congr 1
    ext x
    simp only [Finset.mem_union,Finset.mem_Ioc]
    omega
  rw [eq]
  apply (norm_sub_le _ _).trans
  have z : (n:ℝ) ≤ b := by exact_mod_cast h
  linarith [prefixCost T N J r n t M m depth src hr (h.trans hb),
    prefixCost T N J r a t M m depth src hr (ab.le.trans hb),mul_le_mul_of_nonneg_left z m]

theorem source (T N J U : ℕ) (t M : ℝ) (m : 0 ≤ M) (depth : N ≤ 3^J*T)
    (src : Inputs T N t M) :
    PartnerBand.Source U N t (15*M/2+((J:ℝ)+2)*T/((U:ℝ)+1)) := by
  intro a b ua bn ab cap r hr
  apply (laneCost T N J r a b t M m depth src hr bn ab).trans
  rw [add_div]
  have h : (b:ℝ) ≤ 2*a := by exact_mod_cast cap
  have u : (U:ℝ) ≤ a := by exact_mod_cast ua
  apply add_le_add
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h m]
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

end LanePeel
#print axioms LanePeel.source
#print axioms LanePeel.prefixCost
#print axioms LanePeel.laneCost
#print axioms LanePeel.unitF
#print axioms LanePeel.oddTwist
#print axioms LanePeel.thirdTwist
#print axioms LanePeel.third
#print axioms LanePeel.combine
#print axioms LanePeel.twist
#print axioms LanePeel.peel
#print axioms LanePeel.small
#print axioms LanePeel.halve
