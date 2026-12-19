import TailBox
noncomputable section
namespace SignedCut
open RHConnections.ArithmeticFourierInversion RHConnections.CoherentEnergyBounds
open RHConnections.ArithmeticFourierShortBlocks

def above (R r : ℕ) := if R < r then j r else 0

def highTail (R X : ℕ) :=
  ∑ k ∈ Finset.Ioc 1 X, w 1 k * cross 1 X (X/k) (above R)

theorem high_exact {R X : ℕ} (hx : 1 ≤ X) (_hr : R ≤ X) :
    highTail R X = ∑ r ∈ Finset.Ioc R X, j r * S 1 (X/r) * (1 - S 1 (X/r)) := by
  unfold highTail
  rw [tail 1 X X _ hx le_rfl]
  unfold cross
  rw [← Finset.sum_sub_distrib,show Finset.Ioc R X = (Finset.Ioc 0 X).filter (fun r => R < r)
        by ext; simp; omega,Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold above
  split <;> ring

theorem high_lower {R X : ℕ} (hx : 1 ≤ X) (hr : R ≤ X) :
    -(4*(X:ℝ)^2 / ((R:ℝ)+1)) ≤ highTail R X := by
  rw [high_exact hx hr]
  have per (r : ℕ) (h : r ∈ Finset.Ioc R X) :
      -(4*(X:ℝ)^2) * (1/(r:ℝ)-1/((r:ℝ)+1)) ≤ j r * S 1 (X/r) * (1 - S 1 (X/r)) := by
    obtain ⟨u,v⟩ := Finset.mem_Ioc.mp h
    have p : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have rp : (0:ℝ) < r := by linarith
    have lip := scalar_S_lipschitz 1 0 (X/r) (Nat.zero_le _)
    have sz : S 1 0 = 0 := by simp [S]
    rw [sz,sub_zero,Nat.cast_zero,sub_zero] at lip
    have e : (↑(X/r):ℝ) ≤ (X:ℝ)/r := (le_div_iff₀ rp).mpr (by exact_mod_cast Nat.div_mul_le_self X r)
    have e1 : 1 ≤ (X:ℝ)/r := (le_div_iff₀ rp).mpr (by rw [one_mul]; exact_mod_cast v)
    have f : 2*((X:ℝ)/r)^2 ≤ 4*(X:ℝ)^2*(1/(r:ℝ) - 1/((r:ℝ)+1)) := by
      field_simp
      nlinarith [mul_nonneg (sq_nonneg (X:ℝ)) (sub_nonneg.mpr p)]
    have z := (abs_le.mp (lip.trans e)).1
    have g := pow_le_pow_left₀ (abs_nonneg _) (lip.trans e) 2
    rw [sq_abs] at g
    have aux : -(2*((X:ℝ)/r)^2) ≤ S 1 (X/r)*(1-S 1 (X/r)) := by nlinarith
    have a := mul_le_mul_of_nonneg_left aux (j_nonneg r)
    have b := mul_le_mul_of_nonpos_right (j_le_one r) (show -(2*((X:ℝ)/r)^2) ≤ 0 by
      exact neg_nonpos.mpr (by positivity))
    rw [mul_assoc (j r),neg_mul]
    exact le_trans (neg_le_neg f) (le_trans (by simpa using b) a)
  apply le_trans _ (Finset.sum_le_sum per)
  rw [← Finset.mul_sum,tele R X hr,neg_mul,mul_sub,← mul_div_assoc,mul_one]
  have t : 0 ≤ 4*(X:ℝ)^2 * (1/((X:ℝ)+1)) := by positivity
  linarith

theorem small_values (m : ℕ) (hm : m ≤ 2) : 0 ≤ S 1 m ∧ S 1 m ≤ 1 := by
  have z : S 1 0 = 0 := by simp [S]
  have one : S 1 1 = 1 := by
    have t := cancel 1 1 le_rfl
    rw [show Finset.Ioc 0 1 = {1} by decide,Finset.sum_singleton,w_one,one_mul,Nat.div_one] at t
    exact t
  have w2 : w 1 2 = 1/2 := by
    rw [w_prod _ _ (by decide),Nat.prime_two.primeFactors,Finset.prod_singleton,g_apply]
    norm_num
  have two : S 1 2 = 1/2 := by
    have t := cancel 1 2 (by decide)
    rw [show Finset.Ioc 0 2 = insert 1 {2} by decide,Finset.sum_insert (by decide),
        Finset.sum_singleton,w_one,w2,Nat.div_one,show (2:ℕ)/2=1 by decide,one] at t
    linarith
  interval_cases m <;> norm_num [z,one,two]

theorem outer_nonneg {X : ℕ} (hx : 1 ≤ X) : 0 ≤ highTail (X/3) X := by
  rw [high_exact hx (Nat.div_le_self _ _)]
  refine Finset.sum_nonneg fun r hr => ?_
  have h := (Finset.mem_Ioc.mp hr).1
  have h' : X/r < 3 := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr (by omega)
  obtain ⟨a,b⟩ := small_values (X/r) (by omega)
  exact mul_nonneg (mul_nonneg (j_nonneg r) a) (sub_nonneg.mpr b)

def debit (X r : ℕ) := max 0 (j r * S 1 (X/r) * (S 1 (X/r) - 1))

theorem one_sided {X : ℕ} (hx : 1 ≤ X) :
    let d := ∑ r ∈ Finset.Ioc 0 X, debit X r
    (-d) ≤ smaller X ∧ smaller X ≤ (X:ℝ)/4 - d := by
  have e : smaller X = highTail 0 X := by
    unfold smaller highTail
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold cross
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [above,ite_eq_left (Finset.mem_Ioc.mp hr).1]
  rw [e,high_exact hx (Nat.zero_le _)]
  dsimp only
  have f (r : ℕ) : 0 ≤ j r * S 1 (X/r) * (1-S 1 (X/r)) + debit X r ∧
      j r * S 1 (X/r) * (1-S 1 (X/r)) + debit X r ≤ 1/4 := by
    unfold debit
    have u := mul_nonneg (j_nonneg r) (sq_nonneg (S 1 (X/r) - 1/2))
    cases le_total 0 (j r * S 1 (X/r) * (S 1 (X/r)-1)) with
    | inl h => rw [max_eq_right h]; constructor <;> nlinarith
    | inr h => rw [max_eq_left h]; constructor <;> nlinarith [j_le_one r]
  rw [neg_le_iff_add_nonneg,le_sub_iff_add_le,
    ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_nonneg fun i _ => (f i).1,?_⟩
  exact (Finset.sum_le_sum (s:=Finset.Ioc 0 X) (fun i _ => (f i).2)).trans
    (by simp [Nat.card_Ioc]; linarith)

end SignedCut
