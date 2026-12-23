import Thinning
open Finset
namespace WindCap
noncomputable section
def stock (x j D : ℕ) := ∑ d ∈ Icc 1 D, (layer x d j).card ^ 2
theorem stockMono (x j : ℕ) : Monotone (stock x j) := by
  intro a b h
  exact sum_le_sum_of_subset (Icc_subset_Icc (le_refl 1) h)
theorem stockQ (x j : ℕ) : (stock x j (ht x) : ℝ) = Q x j := by
  unfold stock Q
  push_cast
  rfl
def PrefixPay (x j : ℕ) (cut : ℕ → ℕ) :=
  ∀ d ≤ ht x, 4 * stock x (j+1) d ≤ stock x j (cut d)
-- Rank in the lexicographic list of ordered pairs, sorted by row.
def pays (x j : ℕ) (cut : ℕ → ℕ) :=
  ∃ f : Fin (stock x (j+1) (ht x)) × Fin 4 → Fin (stock x j (ht x)),
    Function.Injective f ∧ ∀ p d, d ≤ ht x →
      p.1.val < stock x (j+1) d → (f p).val < stock x j (cut d)
theorem rankTransport (x j : ℕ) (cut : ℕ → ℕ) (hc : cut (ht x) ≤ ht x)
    (h : PrefixPay x j cut) : pays x j cut := by
  have b := (h (ht x) le_rfl).trans (stockMono x j hc)
  refine ⟨fun p => ⟨4*p.1.val+p.2.val, by omega⟩, ?_, ?_⟩
  · intro p q e
    have z := congrArg Fin.val e
    dsimp at z
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro p d hd hp
    have t := h d hd
    dsimp
    omega
theorem transportBound (x j : ℕ) (cut : ℕ → ℕ) (p : pays x j cut) :
    4 * Q x (j+1) ≤ Q x j := by
  obtain ⟨f,hf,_⟩ := p
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,mul_comm] at h
  rw [← stockQ, ← stockQ]
  exact_mod_cast h
theorem transportSuffices (cut : ℕ → ℕ) (hc : ∀ d, cut d ≤ d)
    (h : ∀ x : ℕ, 0 < x → ∀ j, 4 ≤ j → j+1 < depth x → PrefixPay x j cut) : U A := by
  apply thinningSuffices
  intro x hx j hj hdepth
  exact transportBound x j cut (rankTransport x j cut (hc _) (h x hx j hj hdepth))
theorem narrow (x d a b : ℕ) (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ ht x) (same : clock x d a = clock x d b) :
    2 * (b-a) < d := by
  let n := clock x d b
  have z : 6*x < (n+1)*(d*a) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hd ha)).mp
    change clock x d a < n+1
    rw [same]; exact Nat.lt_succ_self _
  have t : n*(d*b) ≤ 6*x := Nat.div_mul_le_self _ _
  have u : n*b < (n+1)*a := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    nlinarith only [t,z]
  have v : 2*b < d*(n+1) := by
    have h : b^2 ≤ 3*x := (Nat.pow_le_pow_left hb 2).trans (by
      rw [sq]; exact Nat.sqrt_le _)
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    nlinarith only [h,z,Nat.mul_le_mul_left ((n+1)*d) hab]
  apply Nat.lt_of_mul_lt_mul_right (a:=n+1)
  nlinarith only [v,u,congrArg (fun k : ℕ => k*(n+1)) (Nat.sub_add_cancel hab)]
theorem layerStart (x d n j : ℕ) (hd : 0 < d) (h : n ∈ layer x d j) :
    2*2^j < d := by
  let s := (S x d).filter (fun e => clock x d e = n)
  have t : ‖packet x d n‖ ≤ (s.card:ℝ) := by
    apply le_trans (norm_sum_le s _)
    simpa using sum_le_sum (s:=s) (fun e _ => unit x d e)
  have c : 2^j < s.card := by
    exact_mod_cast ((layers x d n j).mp h).2.2.1.trans_le t
  have ne := card_pos.mp (lt_trans (by positivity) c)
  have mem (e) (he : e ∈ s) : e ∈ Icc 1 (ht x) ∧ clock x d e = n := by
    obtain ⟨he,hclock⟩ := mem_filter.mp he
    exact ⟨(mem_filter.mp (mem_filter.mp he).1).1,hclock⟩
  have a := mem _ (s.min'_mem ne)
  have b := mem _ (s.max'_mem ne)
  have w := narrow x d _ _ hd (mem_Icc.mp a.1).1 (s.min'_le _ (s.max'_mem ne))
    (mem_Icc.mp b.1).2 (a.2.trans b.2.symm)
  have sub : s ⊆ Icc (s.min' ne) (s.max' ne) :=
    fun e he => mem_Icc.mpr ⟨s.min'_le e he,s.le_max' e he⟩
  have k := card_le_card sub
  rw [Nat.card_Icc] at k
  omega
-- Each layer has its own injection. A base slot is used at most depth x times.
def BaseCharge (x j : ℕ) :=
  Nonempty ((Fin (stock x j (ht x)) × Fin (4^(j-4))) ↪ Fin (stock x 4 (ht x)))
theorem baseCriterion (x j : ℕ) : BaseCharge x j ↔
    4^(j-4)*stock x j (ht x) ≤ stock x 4 (ht x) := by
  unfold BaseCharge
  rw [Function.Embedding.nonempty_iff_card_le]
  simp [mul_comm]
theorem baseBound (x j : ℕ) (hj : 4 ≤ j) (b : BaseCharge x j) :
    (4:ℝ)^j * Q x j ≤ 256*Q x 4 := by
  have h : (4:ℝ)^(j-4)*Q x j ≤ Q x 4 := by
    rw [← stockQ, ← stockQ]
    exact_mod_cast (baseCriterion x j).mp b
  have e : (4:ℝ)^j = 256 * 4^(j-4) := by
    calc
      _ = (4:ℝ)^(4+(j-4)) := by rw [Nat.add_sub_of_le hj]
      _ = _ := by rw [pow_add]; norm_num
  rw [e,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)
theorem baseSuffices (h : ∀ x : ℕ, 0 < x → ∀ j, 4 ≤ j → j < depth x → BaseCharge x j) : U A := by
  have q (x j : ℕ) : 0 ≤ Q x j := sum_nonneg (fun _ _ => sq_nonneg _)
  have p (x : ℕ) : 0 ≤ price x := sum_nonneg (fun j _ => mul_nonneg (by positivity) (q x j))
  apply sufficient
  apply logarithmic price (fun x => Q x 4) p (fun x => q x 4) _ (countControl 4)
  intro x hx
  have step (j : ℕ) (hj : j < depth x) : (4:ℝ)^j * Q x j ≤ 256*Q x 4 := by
    by_cases sm : j < 4
    · have z (d : ℕ) : layer x d j = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        exact (not_le.mpr sm) ((layers x d n j).mp hn).2.1
      have v := q x 4
      have r : Q x j = 0 := by simp [Q,z]
      rw [r,mul_zero]; positivity
    · exact baseBound x j (by omega) (h x hx j (by omega) hj)
  have s := sum_le_sum (s:=range (depth x)) (fun j hj => step j (mem_range.mp hj))
  simpa only [price,sum_const,card_range,nsmul_eq_mul,mul_assoc] using s
theorem obstruction (x : ℕ) (a : stock x 6 (ht x) = 249423)
    (b : stock x 7 (ht x) = 62672) (cut : ℕ → ℕ) : ¬ pays x 6 cut := by
  intro t
  have h := transportBound x 6 cut t
  rw [← stockQ, ← stockQ, a, b] at h
  norm_num at h
#print axioms baseSuffices
#print axioms obstruction
#print axioms layerStart
#print axioms rankTransport
#print axioms transportBound
#print axioms transportSuffices
end
end WindCap
