import Cores
namespace AtlasPairs.SupercharUnconditional.FixedHeight.Cores
open Finset
noncomputable section

variable {d q : ℕ}

theorem stopping_tail (b : ℕ) (hq : q.Prime) (hc : q.Coprime 6) (hd : q.Coprime d)
    (k r : ℕ) (hr : 0 < r) :
    C (d*q) b r - recover q (C d b) k r =
      Mass.attenuation q ^ k * C (d*q) b (q^k*r) := by
  induction k generalizing r with
  | zero => simp [recover]
  | succ k ih =>
    rw [show q^(k+1)*r = q^k*(q*r) by rw [pow_succ, Nat.mul_assoc],
        pow_succ (Mass.attenuation q), step b hr hq hc hd, recover]
    linear_combination Mass.attenuation q * ih (q*r) (Nat.mul_pos hq.pos hr)

theorem stopping_iff (b : ℕ) (hq : q.Prime) (hc : q.Coprime 6) (hd : q.Coprime d)
    (k r : ℕ) (hr : 0 < r) :
    recover q (C d b) k r = C (d*q) b r ↔ C (d*q) b (q^k*r) = 0 := by
  have ha : 0 < Mass.attenuation q := by unfold Mass.attenuation; positivity
  rw [eq_comm, ← sub_eq_zero, stopping_tail b hq hc hd k r hr, mul_eq_zero,
      or_iff_right (pow_ne_zero k ha.ne')]

theorem reconstruct_geometric (b : ℕ) (hq : q.Prime) (hc : q.Coprime 6)
    (hd : q.Coprime d) (k r : ℕ) (hr : 0 < r) (hk : b ≤ q^k*r) :
    recover q (C d b) k r = C (d*q) b r :=
  (stopping_iff b hq hc hd k r hr).mpr (empty _ hk)

theorem core_unit (d b s : ℕ) (hs : 0 < s) : |C d b s| ≤ 1 := by
  by_cases h : b ≤ s
  · simp [empty d h]
  have hb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hsub : slots b s ⊆ Icc 1 (b/s) := by
    intro a ha
    obtain ⟨hi,hl⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨(mem_Ico.mp hi).1,(Nat.le_div_iff_mul_le hs).mpr hl.le⟩
  have hcard : (slots b s).card * s ≤ b := by
    apply (Nat.le_div_iff_mul_le hs).mp
    simpa using card_le_card hsub
  unfold C
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a ∈ slots b s, (s:ℝ)/b := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨hi,hl⟩ := mem_filter.mp ha
      have ha' : (0:ℝ) < a := by exact_mod_cast (mem_Ico.mp hi).1
      have hratio : (s:ℝ)/b ≤ 1/a := by
        rw [div_le_div_iff₀ hb ha', one_mul, mul_comm]
        exact_mod_cast hl.le
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (Sweep.gate_cap d a)).trans
      unfold shape
      rw [abs_of_nonneg (le_max_right _ _)]
      rw [mul_div_assoc]
      exact max_le (by linarith) (by positivity)
    _ ≤ 1 := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hb, one_mul]
      exact_mod_cast hcard


theorem stopping_bound (b : ℕ) (hq : q.Prime) (hc : q.Coprime 6) (hd : q.Coprime d)
    (k r : ℕ) (hr : 0 < r) :
    |C (d*q) b r - recover q (C d b) k r| ≤ Mass.attenuation q ^ k := by
  rw [stopping_tail b hq hc hd k r hr, abs_mul, abs_of_nonneg
      (show 0 ≤ Mass.attenuation q ^ k by unfold Mass.attenuation; positivity)]
  exact mul_le_of_le_one_right (by unfold Mass.attenuation; positivity)
    (core_unit _ _ _ (Nat.mul_pos (pow_pos hq.pos _) hr))

theorem boundary_pos (d s : ℕ) (hs : 1 < s) : 0 < C d (s+1) s := by
  have he : slots (s+1) s = {1} := by
    ext a
    simp only [slots, mem_filter, mem_Ico, mem_singleton]
    constructor
    · intro h
      by_contra hn
      have := Nat.mul_le_mul_right s (show 2 ≤ a by omega)
      omega
    · rintro rfl
      rw [one_mul]
      omega
  have hone : Sweep.gate d 1 = 1 := by simp [Sweep.gate, coprimeWeight]
  rw [C, he, sum_singleton, hone, one_mul, shape]
  apply lt_of_lt_of_le _ (le_max_left _ _)
  push_cast
  rw [div_one, sub_pos, lt_div_iff₀ (by positivity)]
  have : (1:ℝ) < s := by exact_mod_cast hs
  linarith

theorem boundary_miss (hq : q.Prime) (hc : q.Coprime 6) (hd : q.Coprime d)
    (k r : ℕ) (hr : 0 < r) (hs : 1 < q^k*r) :
    recover q (C d (q^k*r+1)) k r < C (d*q) (q^k*r+1) r := by
  rw [← sub_pos, stopping_tail _ hq hc hd k r hr]
  exact mul_pos (by unfold Mass.attenuation; positivity) (boundary_pos _ _ hs)

def shortRead (K : ℕ → ℕ) (f : ℕ → ℝ) : List ℕ → ℕ → ℝ
  | [] => f
  | q::qs => recover q (shortRead K f qs) (K q)

def cost (K : ℕ → ℕ) (qs : List ℕ) : ℝ :=
  (qs.map (fun q => Mass.attenuation q ^ K q)).sum

theorem short_error (b : ℕ) (K : ℕ → ℕ) {qs : List ℕ} (hv : ready qs)
    (r : ℕ) (hr : 0 < r) :
    |C qs.prod b r - shortRead K (C 1 b) qs r| ≤ price qs * cost K qs := by
  induction qs generalizing r with
  | nil => simp [shortRead, cost]
  | cons q qs ih =>
    obtain ⟨hq,hc,hd,ht⟩ := hv
    let g := shortRead K (C 1 b) qs
    let f := fun t => if 0 < t then g t else C qs.prod b t
    have hn := (abs_nonneg _).trans (ih ht 1 (by decide))
    have hf : ∀ t, |C qs.prod b t - f t| ≤ price qs * cost K qs := by
      intro t
      unfold f
      split
      · exact ih ht t (by assumption)
      · simpa using hn
    have h := stability hq.pos _ _ _ hn hf (K q) r
    rw [agree hq.pos f g (fun t ht' => ite_eq_left ht') _ r hr] at h
    rw [shortRead, List.prod_cons, mul_comm q]
    apply (abs_sub_le _ (recover q (C qs.prod b) (K q) r) _).trans
    apply (add_le_add (stopping_bound b hq hc hd _ _ hr) h).trans
    have hp : (1:ℝ) ≤ price (q::qs) := by
      unfold price
      apply List.one_le_prod
      intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact le_add_of_nonneg_right (by positivity)
    rw [show cost K (q::qs) = Mass.attenuation q ^ K q + cost K qs by simp [cost], mul_add]
    exact add_le_add (le_mul_of_one_le_left (by unfold Mass.attenuation; positivity) hp)
      (by simp [price,mul_assoc])

theorem aggregate_short (X : ℕ) (S : ℕ → Finset ℕ) (Q : ℕ → List ℕ)
    (B : ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (h : ∀ j ∈ Icc 1 X, ∀ p ∈ S j,
      p ∈ Icc 1 (X/j) ∧ (Q j).prod = j ∧ ready (Q j) ∧ |w j p| ≤ 1 ∧
      cost (K j p) (Q j) ≤ 3/Real.sqrt p) :
    (∑ j ∈ Icc 1 X, ∑ p ∈ S j, |w j p * ((List.map Mass.attenuation (Q j)).prod *
      (Sweep.core j (B j p) - shortRead (K j p) (C 1 (B j p)) (Q j) 1))|) ≤ 24*Real.sqrt X := by
  apply le_trans _ (Mass.total_price X)
  refine sum_le_sum fun j hj => ?_
  have hs : S j ⊆ Icc 1 (X/j) := fun p hp => (h j hj p hp).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
    show (0:ℝ) ≤ 3/((j:ℝ)*Real.sqrt p) by positivity))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,he,hv,hw,ha⟩ := h j hj p hp
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hw).trans
  have ht := short_error (B j p) (K j p) hv 1 (by decide)
  rw [at_anchor, he] at ht
  rw [abs_mul, abs_of_pos (Mass.positive_attenuation (Q j))]
  apply (mul_le_mul_of_nonneg_left ht (Mass.positive_attenuation _).le).trans
  rw [← mul_assoc, price_identity _ hv, he]
  apply (mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ 1/j)).trans
  exact le_of_eq (by ring)

end
end AtlasPairs.SupercharUnconditional.FixedHeight.Cores
