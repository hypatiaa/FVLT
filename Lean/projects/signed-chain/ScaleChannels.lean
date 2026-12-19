import ScaleLevel
noncomputable section
namespace SignedCut.Scales
open RHConnections.ArithmeticFourierInversion RHConnections.ArithmeticFourierShortBlocks
open RHConnections.CoherentEnergyBounds

def lane (r x : ℕ) := S 1 (x/r)

theorem compressed {r : ℕ} (hr : 1 ≤ r) {x n : ℕ} {cost : ℝ}
    (tr : Cost (lane r) x n cost) :
    power (S 1) (x/r) ((x+n)/r - x/r) + (r:ℝ)/2 * cost ≤
    (↑((x+n)/r):ℝ) - ↑(x/r) := by
  induction tr with
  | leaf x h hh =>
    have le : x/r ≤ (x+h)/r := Nat.div_le_div_right (by omega)
    by_cases a : x/r = (x+h)/r
    · simp [a,power]
    have f := first_channel (Cost.leaf (x/r) ((x+h)/r - x/r) (by omega))
    rw [Nat.cast_sub le] at f
    simpa using f
  | @join x h k l t hh hk _ _ ih ik =>
    let u := (x+h)/r - x/r
    let v := (x+h+k)/r - (x+h)/r
    have a : x/r ≤ (x+h)/r := Nat.div_le_div_right (by omega)
    have b : (x+h)/r ≤ (x+h+k)/r := Nat.div_le_div_right (by omega)
    have e : x/r + u = (x+h)/r := Nat.add_sub_of_le a
    have g : (x+h)/r + v = (x+h+k)/r := Nat.add_sub_of_le b
    have eL : inc (lane r) x h = inc (S 1) (x/r) u := by simp only [inc,lane,e]
    have eR : inc (lane r) (x+h) k = inc (S 1) ((x+h)/r) v := by simp only [inc,lane,g]
    rw [← Nat.add_assoc,show (x+h+k)/r - x/r = u+v by omega]
    change power _ _ u + _ ≤ _ at ih
    change power _ _ v + _ ≤ _ at ik
    have step : power (S 1) (x/r) (u+v) + (r:ℝ)/2 * loss (lane r) x h k ≤
        power (S 1) (x/r) u + power (S 1) ((x+h)/r) v := by
      rw [loss,eL,eR]
      by_cases hu : u=0
      · rw [← e,hu]
        simp [power,inc]
      by_cases hv : v=0
      · rw [hv]
        simp [power,inc]
      have span : (u+v)*r ≤ 2*(h+k) := by
        have z := Nat.div_mul_le_self (x+h+k) r
        have y := (Nat.div_lt_iff_lt_mul hr).mp (show x/r < x/r+1 by omega)
        rw [← g,← e, Nat.add_mul,Nat.add_mul] at z
        rw [Nat.add_mul,one_mul] at y
        have lu := Nat.mul_le_mul_right r (show 1 ≤ u by omega)
        have lv := Nat.mul_le_mul_right r (show 1 ≤ v by omega)
        rw [Nat.add_mul]
        omega
      have c := charge (S 1) (x/r) u v (by omega) (by omega)
      unfold loss at c
      rw [e] at c
      apply le_trans _ c
      apply add_le_add le_rfl
      have mul : (↑u+(v:ℝ))*(r:ℝ) ≤ 2*((h:ℝ)+k) := by exact_mod_cast span
      generalize -4 * inc (S 1) (x/r) u * inc (S 1) ((x+h)/r) v = z
      rcases le_total 0 z with pos|neg
      · rw [max_eq_right (div_nonneg pos (by positivity)),max_eq_right (div_nonneg pos (by positivity))]
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left mul pos]
      · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg neg (by positivity))]
        simp
    linarith
theorem high_cost {R X : ℕ} (hr : 1 ≤ R) (hx : R ≤ X) (c : ℕ → ℝ)
    (tr : ∀ r ∈ Finset.Ioc R X, Cost (lane r) 0 X (c r)) :
    (∑ r ∈ Finset.Ioc R X, j r * c r) ≤ 3*(X:ℝ) / (R+1:ℝ) := by
  have per (r : ℕ) (h : r ∈ Finset.Ioc R X) :
      j r * c r ≤ 3*(X:ℝ)*(1/(r:ℝ)-1/((r:ℝ)+1)) := by
    have rp : 2 ≤ r := by have := (Finset.mem_Ioc.mp h).1; omega
    have p : (2:ℝ) ≤ r := by exact_mod_cast rp
    have pos : (0:ℝ) < r := by linarith
    have f := compressed (by omega : 1 ≤ r) (tr r h)
    simp only [Nat.zero_add,Nat.zero_div,Nat.sub_zero,Nat.cast_zero,sub_zero] at f
    have a : 0 ≤ power (S 1) 0 (X/r) := by unfold power; positivity
    have b : (↑(X/r):ℝ)*r ≤ (X:ℝ) := by exact_mod_cast Nat.div_mul_le_self X r
    have d : c r ≤ 2*(X:ℝ)/(r:ℝ)^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (show (r:ℝ)/2*c r ≤ ↑(X/r) by linarith) pos.le]
    apply (mul_le_mul_of_nonneg_left d (j_nonneg r)).trans
    apply (mul_le_mul_of_nonneg_right (j_le_one r) (by positivity : 0 ≤ 2*(X:ℝ)/(r:ℝ)^2)).trans
    rw [one_mul]
    field_simp
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) X) (sub_nonneg.mpr p)]
  apply le_trans (Finset.sum_le_sum per)
  rw [← Finset.mul_sum,tele R X hx,mul_sub,← mul_div_assoc,mul_one]
  exact sub_le_self _ (by positivity)

theorem total_cost {X : ℕ} (hx : 1 ≤ X) (c : ℕ → ℝ)
    (tr : ∀ r ∈ Finset.Ioc 0 X, Cost (lane r) 0 X (c r)) :
    (∑ r ∈ Finset.Ioc 0 X, j r * c r) ≤ 5*(X:ℝ)/2 := by
  have tail := high_cost le_rfl hx c (fun r h => tr r (by simp only [Finset.mem_Ioc] at *; omega))
  have head := tr 1 (by simp [hx])
  have eq : lane 1 = S 1 := by funext i; simp [lane]
  rw [eq] at head
  have a := first_channel head
  have pos : 0 ≤ power (S 1) 0 X := by unfold power; positivity
  rw [show Finset.Ioc 0 X = insert 1 (Finset.Ioc 1 X) by ext; simp; omega,
      Finset.sum_insert (by simp),show j 1 = 1 by simp [j],one_mul]
  norm_num at tail
  linarith
end SignedCut.Scales
