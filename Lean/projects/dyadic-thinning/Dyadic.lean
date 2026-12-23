import ClockCore
open Finset
namespace WindCap
noncomputable section
def depth (x : ℕ) := Nat.log 2 (3*x) + 1
def bucket (t : ℝ) := Nat.find (show ∃ j : ℕ, t ≤ (2:ℝ)^(j+1) from by
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt t (by norm_num : (1:ℝ) < 2)
  exact ⟨j,h.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩)
theorem slot (t : ℝ) : t ≤ (2:ℝ)^(bucket t+1) := by
  unfold bucket; exact Nat.find_spec (p:=fun j : ℕ => t ≤ (2:ℝ)^(j+1)) _
theorem previous (t : ℝ) (j : ℕ) (h : j < bucket t) : (2:ℝ)^(j+1) < t := by
  unfold bucket at h
  exact lt_of_not_ge (Nat.find_min _ h)
def layer (x d j : ℕ) := (heavy 16 x d).filter (fun n => bucket ‖packet x d n‖ = j)
def Q (x j : ℕ) := ∑ d ∈ Icc 1 (ht x), ((layer x d j).card : ℝ)^2
def price (x : ℕ) := ∑ j ∈ range (depth x), (4:ℝ)^j * Q x j
theorem layers (x d n j : ℕ) : n ∈ layer x d j ↔
    n ∈ ticks x d ∧ 4 ≤ j ∧ (2:ℝ)^j < ‖packet x d n‖ ∧ ‖packet x d n‖ ≤ (2:ℝ)^(j+1) := by
  let t := ‖packet x d n‖
  simp only [layer,heavy,mem_filter,not_le]
  change ((_ ∧ (16:ℝ) < t) ∧ bucket t = j) ↔ _
  constructor
  · rintro ⟨⟨h,a⟩,rfl⟩
    have b : 4 ≤ bucket t := by
      by_contra! z
      have s := (slot t).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show bucket t+1 ≤ 4 by omega))
      norm_num at s
      linarith
    refine ⟨h,b,?_,slot t⟩
    have p := previous t (bucket t-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ bucket t)] at p
    exact p
  · rintro ⟨h,b,u,v⟩
    have lo : (16:ℝ) ≤ (2:ℝ)^j := by
      have y := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) b
      norm_num at y; exact y
    refine ⟨⟨h,lo.trans_lt u⟩,?_⟩
    apply le_antisymm
    · exact le_of_not_gt (fun z => (previous t j z).not_ge v)
    · by_contra! z
      exact u.not_ge ((slot t).trans (pow_le_pow_right₀ (by norm_num) z))
theorem valid (x d n : ℕ) : bucket ‖packet x d n‖ ∈ range (depth x) := by
  have bound : ‖packet x d n‖ ≤ ↑(3*x:ℕ) := by
    let l := (S x d).filter (fun e => clock x d e = n)
    have sub : l ⊆ Icc 1 (ht x) := by
      intro e he
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).1
    have c : l.card ≤ 3*x := by
      have a : l.card ≤ ht x := by simpa using card_le_card sub
      exact a.trans (Nat.sqrt_le_self _)
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ _e ∈ l, (1:ℝ) := sum_le_sum (fun e _ => unit x d e)
      _ = (l.card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast c
  have p : (↑(3*x:ℕ):ℝ) < 2 ^ (Nat.log 2 (3*x)+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3*x)
  rw [mem_range,depth,Nat.lt_succ_iff]
  exact le_of_not_gt (fun z => (previous _ _ z).not_ge (bound.trans p.le))
theorem dyRow (x d : ℕ) :
    ‖∑ n ∈ heavy 16 x d, packet x d n‖^2 ≤
    4*(depth x:ℝ)*∑ j ∈ range (depth x), (4:ℝ)^j * ((layer x d j).card:ℝ)^2 := by
  let b := fun j => (2:ℝ)^j * (layer x d j).card
  have ub : ‖∑ n ∈ heavy 16 x d, packet x d n‖ ≤ 2*∑ j ∈ range (depth x), b j := by
    rw [← sum_fiberwise_of_maps_to (fun n (_ : n ∈ heavy 16 x d) => valid x d n) (packet x d), mul_sum]
    apply le_trans (norm_sum_le _ _)
    apply sum_le_sum
    intro j _
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ _ ∈ layer x d j, (2:ℝ)^(j+1) := sum_le_sum (fun n hn => ((layers x d n j).mp hn).2.2.2)
      _ = 2*b j := by simp [b,pow_succ]; ring
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) ub 2)
  have z := sq_sum_le_card_mul_sum_sq (s:=range (depth x)) (f:=b)
  rw [card_range] at z
  have eq (j : ℕ) : b j ^ 2 = (4:ℝ)^j * ((layer x d j).card:ℝ)^2 := by
    unfold b; rw [mul_pow,← pow_mul,mul_comm j, pow_mul]; norm_num
  simp only [eq] at z
  rw [mul_pow]
  nlinarith
theorem transfer (x : ℕ) : H 16 x ≤ 4*(depth x:ℝ)*price x := by
  unfold H E price Q
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s:=range (depth x))]
  apply sum_le_sum
  intro d _
  simpa only [Finset.mul_sum] using dyRow x d
theorem depthBound (x k : ℕ) (hx : 0 < x) :
    ((depth x:ℝ)*Real.log 2)^(2*k) ≤ (2*k).factorial * (6*(x:ℝ)) := by
  have hl : 2 ^ (depth x) ≤ 6*x := by
    unfold depth
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show 3*x ≠ 0 by omega)
    omega
  have hh : (2:ℝ) ^ (depth x) ≤ 6*x := by exact_mod_cast hl
  have a := Real.pow_div_factorial_le_exp _ (show 0 ≤ (depth x:ℝ)*Real.log 2 by positivity) (2*k)
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at a
  rw [mul_comm ((2*k).factorial:ℝ)]
  exact (div_le_iff₀ (by positivity)).mp (a.trans hh)
theorem sufficient (u : U price) : U A := by
  apply (core 16 (by decide)).mpr
  intro k hk
  obtain ⟨C,hc,hu⟩ := u (2*k) (by omega)
  let D := (4 / Real.log 2)^(2*k) * ((2*k).factorial:ℝ) * 6 * C
  have dn : 0 ≤ D := by unfold D; positivity
  refine ⟨Real.sqrt D,by positivity,?_⟩
  intro x hx
  have h0 : 0 ≤ H 16 x := by unfold H E; positivity
  have p := pow_le_pow_left₀ h0 (transfer x) (2*k)
  have pp : 0 ≤ price x := by unfold price Q; positivity
  have hl : 0 < Real.log 2 := by positivity
  have t : (4:ℝ)*depth x = (4/Real.log 2)*((depth x:ℝ)*Real.log 2) := by field_simp
  have a : (H 16 x ^ k)^2 ≤ (Real.sqrt D * (x:ℝ)^(k+1))^2 := by
    rw [← pow_mul, mul_comm k 2, mul_pow,Real.sq_sqrt dn]
    apply p.trans
    rw [t,mul_pow,mul_pow]
    calc
      _ ≤ (4/Real.log 2)^(2*k) * ((2*k).factorial * (6*(x:ℝ))) * (C*(x:ℝ)^(2*k+1)) := by
        gcongr
        · exact depthBound x k hx
        · exact hu x hx
      _ = _ := by unfold D; ring
  exact le_of_sq_le_sq a (by positivity)
#print axioms layers
#print axioms sufficient
#print axioms transfer
end
end WindCap
