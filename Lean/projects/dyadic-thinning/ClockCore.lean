import WindCap
open Finset
namespace WindCap
noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 36)
def S (x d : ℕ) := slow x (supp x) d
def ticks (x d : ℕ) := (S x d).image (clock x d)
def packet (x d n : ℕ) : Space := ∑ e ∈ (S x d).filter (fun e => clock x d e = n), vec x d e
def light (B : ℕ) (x d : ℕ) := (ticks x d).filter (fun n => ‖packet x d n‖ ≤ B)
def heavy (B : ℕ) (x d : ℕ) := (ticks x d).filter (fun n => ¬ ‖packet x d n‖ ≤ B)
def H (B x : ℕ) := E (ht x) (heavy B x) (packet x)
def L (B x : ℕ) := E (ht x) (light B x) (packet x)
theorem dual (x d n : ℕ) (hn : n ∈ ticks x d) : 0 < n ∧ n ≤ clock x d n := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hn
  obtain ⟨hs,lt⟩ := mem_filter.mp he
  obtain ⟨i,_,_,_,_,de,prod⟩ := mem_filter.mp hs
  have dp : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at prod)
  have ep := (mem_Icc.mp i).1
  have hh : ht x * ht x ≤ 3*x := Nat.sqrt_le _
  have z := Nat.mul_le_mul (de.le.trans (mem_Icc.mp i).2) (mem_Icc.mp i).2
  have pos : 0 < clock x d e := Nat.div_pos (by omega) (Nat.mul_pos dp ep)
  refine ⟨pos,(fast x d _ dp pos).mpr ?_⟩
  rw [pow_two,← mul_assoc]
  calc
    _ ≤ d*e*clock x d e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lt.le)
    _ ≤ 6*x := Nat.mul_div_le _ _
theorem splitPackets (B x d : ℕ) :
    ∑ e ∈ S x d, vec x d e = (∑ n ∈ heavy B x d, packet x d n) +
      ∑ n ∈ light B x d, packet x d n := by
  unfold heavy light
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  exact (Finset.sum_fiberwise_of_maps_to
    (fun e he => Finset.mem_image_of_mem (clock x d) he) (vec x d)).symm
theorem lightCap (B x : ℕ) (hb : 0 < B) :
    L B x ≤ (B:ℝ)^2 * (6*x*(1+Real.log (ht x))) := by
  let v := fun d n => (B:ℝ)⁻¹ • packet x d n
  have bv (d : ℕ) (n : ℕ) (hn : n ∈ light B x d) : ‖v d n‖ ≤ 1 := by
    simp only [v,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (B:ℝ)⁻¹)]
    rw [inv_mul_le_iff₀ (by positivity : 0 < (B:ℝ)),mul_one]
    exact (mem_filter.mp hn).2
  have c := cap x (ht x) (light B x) v bv (fun d n hn => dual x d n (mem_filter.mp hn).1)
  apply le_trans _ (mul_le_mul_of_nonneg_left c (sq_nonneg (B:ℝ)))
  unfold L E
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro d _
  simp only [v, ← Finset.smul_sum,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (B:ℝ)⁻¹)]
  field_simp
  exact le_rfl
theorem sandwich (B x : ℕ) :
    ASlow x ≤ 2 * H B x + 2 * L B x ∧ H B x ≤ 2 * ASlow x + 2 * L B x := by
  have p (a b c : Space) (h : a=b+c) :
      ‖a‖^2 ≤ 2*‖b‖^2+2*‖c‖^2 ∧ ‖b‖^2 ≤ 2*‖a‖^2+2*‖c‖^2 := by
    have s := channels b c
    have t := channels a c
    rw [← h] at s
    rw [show a-c=b by rw [h]; abel] at t
    constructor <;> nlinarith [sq_nonneg ‖a+c‖,sq_nonneg ‖b-c‖]
  unfold ASlow H L E
  constructor
  · rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact sum_le_sum (fun d _ => (p _ _ _ (splitPackets B x d)).1)
  · rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact sum_le_sum (fun d _ => (p _ _ _ (splitPackets B x d)).2)
theorem scaled {f : ℕ → ℝ} (b : ℝ) (hb : 0 ≤ b) (u : U f) :
    U (fun x => f x * b) := by
  intro k hk
  obtain ⟨C,hc,hu⟩ := u k hk
  refine ⟨C*b^k,by positivity,?_⟩
  intro x hx
  rw [mul_pow,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (hu x hx) (by positivity)
theorem carry (B : ℕ) (hb : 0 < B) {f g : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (bound : ∀ x, f x ≤ 2*g x + 2*L B x) (u : U g) : U f := by
  let b : ℝ := (B:ℝ)^2
  have bp : 0 < b := by unfold b; positivity
  have m : U (fun x => f x * b⁻¹) := by
    apply transport ht heightRules (fun x => mul_nonneg (hf x) (by positivity))
      (fun x => mul_nonneg (hg x) (by positivity)) _ (scaled b⁻¹ (by positivity) u)
    intro x
    have y := lightCap B x hb
    change L B x ≤ b * _ at y
    rw [← div_eq_mul_inv,← div_eq_mul_inv,← mul_div_assoc,div_add' _ _ _ bp.ne',div_le_div_iff_of_pos_right bp]
    nlinarith [bound x]
  have z := scaled b bp.le m
  simpa only [mul_assoc,inv_mul_cancel₀ bp.ne',mul_one] using z
theorem core (B : ℕ) (hb : 0 < B) : U A ↔ U (H B) := by
  have h (x : ℕ) : 0 ≤ H B x := by unfold H E; positivity
  have a (x : ℕ) : 0 ≤ ASlow x := by unfold ASlow E; positivity
  exact fvlt.trans ⟨carry B hb h a (fun x => (sandwich B x).2),
    carry B hb a h (fun x => (sandwich B x).1)⟩
#print axioms core
#print axioms dual
#print axioms splitPackets
#print axioms lightCap
end
end WindCap
