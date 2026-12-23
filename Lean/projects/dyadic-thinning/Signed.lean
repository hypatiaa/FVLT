import Charge
open Finset
namespace WindCap
noncomputable section
set_option maxHeartbeats 1500000
def energy (x : ℕ) := ∑ d ∈ Icc 1 (ht x), ∑ n ∈ ticks x d, (n:ℝ)*‖packet x d n‖^2
def diagonal (x : ℕ) := ∑ d ∈ Icc 1 (ht x), ∑ e ∈ S x d, (clock x d e:ℝ)
def excess (x : ℕ) := energy x - diagonal x

theorem distinctTicks (s : Finset ℕ) (h : ∀ n ∈ s, 0 < n) :
    (s.card:ℝ)^2 ≤ 2 * ∑ n ∈ s, (n:ℝ) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hz := h a (mem_insert_self _ _)
    have u : a ∉ s := fun he => lt_irrefl _ (ha _ he)
    have hp : ∀ n ∈ s, 0 < n := fun n hn => h n (mem_insert_of_mem hn)
    have sub : s ⊆ Ico 1 a := fun n hn => mem_Ico.mpr ⟨hp n hn,ha n hn⟩
    have c := card_le_card sub
    rw [Nat.card_Ico] at c
    have b : (s.card:ℝ)+1 ≤ a := by exact_mod_cast (show s.card + 1 ≤ a by omega)
    rw [card_insert_of_notMem u, sum_insert u,Nat.cast_add,Nat.cast_one]
    nlinarith only [ih hp,b]

theorem layerBill (x d j : ℕ) :
    (4:ℝ)^j * ((layer x d j).card:ℝ)^2 ≤
      2 * ∑ n ∈ layer x d j, (n:ℝ)*‖packet x d n‖^2 := by
  have c := distinctTicks (layer x d j)
    (fun n hn => (dual x d n ((layers x d n j).mp hn).1).1)
  apply le_trans (mul_le_mul_of_nonneg_left c (by positivity : (0:ℝ) ≤ 4^j))
  rw [mul_left_comm, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro n hn
  rw [mul_comm ((4:ℝ)^j)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a := ((layers x d n j).mp hn).2.2.1
  have b := pow_le_pow_left₀ (by positivity) a.le 2
  rw [← pow_mul, mul_comm j, pow_mul] at b
  norm_num at b
  exact b

theorem paid (x : ℕ) : price x ≤ 2 * energy x := by
  unfold price Q energy
  simp_rw [Finset.mul_sum]
  rw [sum_comm (s:=range (depth x))]
  apply sum_le_sum
  intro d _
  calc
    _ ≤ ∑ j ∈ range (depth x), 2 * ∑ n ∈ layer x d j, (n:ℝ)*‖packet x d n‖^2 :=
      sum_le_sum (fun j _ => layerBill x d j)
    _ = 2 * ∑ n ∈ heavy 16 x d, (n:ℝ)*‖packet x d n‖^2 := by
      rw [← mul_sum]
      unfold layer
      rw [sum_fiberwise_of_maps_to (fun n (_ : n ∈ heavy 16 x d) => valid x d n)]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
#print axioms paid

theorem diagonalCap (x : ℕ) :
    diagonal x ≤ 6*(x:ℝ)*(1+Real.log (ht x))^2 := by
  have a := harmonic_le_one_add_log (ht x)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at a
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2)
    (by positivity : (0:ℝ) ≤ 6*x))
  rw [sq,← mul_assoc, mul_sum, mul_sum]
  apply sum_le_sum
  intro d hd
  rw [sum_mul]
  have sub : S x d ⊆ Icc 1 (ht x) := fun e he => (mem_filter.mp (mem_filter.mp he).1).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro e he
  have dp : 0 < d := (mem_Icc.mp hd).1
  have ep : 0 < e := (mem_Icc.mp (sub he)).1
  rw [mul_assoc, mul_comm (e:ℝ)⁻¹, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.div_mul_le_self (6*x) (d*e))

theorem diagonalU : U diagonal := by
  intro k hk
  refine ⟨6^k * ((2*k).factorial:ℝ) * Real.exp 1 * 3,by positivity,?_⟩
  intro x hx
  have hh := (heightRules x hx).1
  have hl := Real.log_nonneg (show (1:ℝ) ≤ ht x by exact_mod_cast hh)
  have he := Real.pow_div_factorial_le_exp _ (show 0 ≤ 1+Real.log (ht x) by positivity) (2*k)
  rw [Real.exp_add, Real.exp_log (by exact_mod_cast (show 0 < ht x by omega))] at he
  have a := (div_le_iff₀ (by positivity : 0 < ((2*k).factorial:ℝ))).mp he
  have b : (ht x:ℝ) ≤ 3*x := by exact_mod_cast (heightRules x hx).2
  have t : 0 ≤ diagonal x := by unfold diagonal; positivity
  apply le_trans (pow_le_pow_left₀ t (diagonalCap x) k)
  rw [mul_pow,← pow_mul]
  calc
    _ ≤ (6*(x:ℝ))^k * ((Real.exp 1*(3*x))*(2*k).factorial) := by gcongr; exact a.trans (by gcongr)
    _ = _ := by ring

theorem signedTransfer (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ x : ℕ, 0 < x → excess x ≤ C * diagonal x) : U A := by
  apply sufficient
  intro k hk
  obtain ⟨D,hd,u⟩ := diagonalU k hk
  refine ⟨(2*(1+C))^k*D,by positivity,?_⟩
  intro x hx
  have b := h x hx
  unfold excess at b
  have v : price x ≤ 2*(1+C)*diagonal x := by
    apply (paid x).trans
    linarith
  have p : 0 ≤ price x := sum_nonneg (fun _ _ => mul_nonneg (by positivity) (sum_nonneg (fun _ _ => sq_nonneg _)))
  apply (pow_le_pow_left₀ p v k).trans
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (u x hx) (by positivity)
#print axioms diagonalCap
#print axioms diagonalU
#print axioms signedTransfer

def members (x d n : ℕ) := (S x d).filter (fun e => clock x d e = n)
def cross (x d n : ℕ) := ∑ e ∈ members x d n, ∑ f ∈ members x d n,
    if e = f then (0:ℝ) else inner ℝ (vec x d e) (vec x d f)
theorem packetCross (x d n : ℕ) :
    ‖packet x d n‖^2 = ((members x d n).card:ℝ) + cross x d n := by
  change ‖∑ e ∈ members x d n, vec x d e‖^2 = _
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  unfold cross
  rw [show ((members x d n).card:ℝ) = ∑ _e ∈ members x d n, (1:ℝ) by simp, ← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  rw [inner_sum]
  conv_rhs =>
    lhs
    rw [show (1:ℝ) = ∑ f ∈ members x d n, (if e = f then (1:ℝ) else 0) by simp [he]]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases z : e = f
  · subst f
    rw [real_inner_self_eq_norm_sq]
    simp [vec,norm_pow]
  · simp [z]

theorem signedPairs (x : ℕ) :
    excess x = ∑ d ∈ Icc 1 (ht x), ∑ n ∈ ticks x d, (n:ℝ)*cross x d n := by
  unfold excess energy diagonal
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  have e : ∑ t ∈ S x d, (clock x d t:ℝ) =
      ∑ n ∈ ticks x d, (n:ℝ)*((members x d n).card:ℝ) := by
    rw [← sum_fiberwise_of_maps_to (fun i (hi : i ∈ S x d) => (show clock x d i ∈ ticks x d from mem_image_of_mem _ hi)) (fun t => (clock x d t:ℝ))]
    apply sum_congr rfl
    intro n _
    calc
      _ = ∑ _ ∈ members x d n, (n:ℝ) := sum_congr rfl (fun t ht => by rw [(mem_filter.mp ht).2])
      _ = _ := by simp [mul_comm]
  rw [e,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [packetCross]; ring

theorem layerEnergy (x j : ℕ) (hj : j < depth x) :
    (4:ℝ)^j * Q x j ≤ 2 * energy x := by
  apply le_trans _ (paid x)
  exact single_le_sum (f:=fun k => (4:ℝ)^k*Q x k)
    (fun _ _ => mul_nonneg (by positivity) (sum_nonneg (fun _ _ => sq_nonneg _))) (mem_range.mpr hj)
#print axioms layerEnergy
#print axioms signedPairs
def surplus (x : ℕ) := max (excess x) 0

theorem positiveSuffices (h : U surplus) : U A := by
  apply sufficient
  intro k hk
  obtain ⟨C,hc,hc'⟩ := diagonalU k hk
  obtain ⟨D,hd,hd'⟩ := h k hk
  refine ⟨4^k*(C+D),by positivity,?_⟩
  intro x hx
  have a := paid x
  have b : excess x ≤ surplus x := le_max_left _ _
  unfold excess at b
  have z : 0 ≤ price x := sum_nonneg (fun _ _ => mul_nonneg (by positivity) (sum_nonneg (fun _ _ => sq_nonneg _)))
  rw [mul_assoc,add_mul]
  rcases le_total (surplus x) (diagonal x) with h1|h1
  · have l : price x ≤ 4*diagonal x := by linarith only [a,b,h1]
    apply (pow_le_pow_left₀ z l k).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((hc' x hx).trans (le_add_of_nonneg_right (by positivity))) (by positivity)
  · have l : price x ≤ 4*surplus x := by linarith only [a,b,h1]
    apply (pow_le_pow_left₀ z l k).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((hd' x hx).trans (le_add_of_nonneg_left (by positivity))) (by positivity)

theorem uniformLayer (x j : ℕ) (hj : j < depth x) :
    (4:ℝ)^j * Q x j ≤ 12*(x:ℝ)*(1+Real.log (ht x))^2 + 2*surplus x := by
  have h : excess x ≤ surplus x := le_max_left _ _
  unfold excess at h
  linarith only [layerEnergy x j hj,diagonalCap x,h]

#print axioms positiveSuffices
#print axioms uniformLayer
end
end WindCap
