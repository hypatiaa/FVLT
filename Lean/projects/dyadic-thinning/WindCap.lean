import Mathlib
open Finset
noncomputable section
namespace WindCap
variable {V : Type*} [NormedAddCommGroup V] 
def clock (x d e : ℕ) := 6*x/(d*e)
theorem exactLift (x d e : ℕ) :
    clock x d e = 72*(clock x d e/72) + clock x d e%72 := (Nat.div_add_mod _ _).symm
theorem fast (x d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    e ≤ clock x d e ↔ d*e^2 ≤ 6*x := by
  unfold clock
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos hd he)]
  ring_nf
theorem row (x d : ℕ) (hd : 0 < d) (s : Finset ℕ) (v : ℕ → V)
    (hv : ∀ e ∈ s, ‖v e‖ ≤ 1)
    (hs : ∀ e ∈ s, 0 < e ∧ e ≤ clock x d e) :
    ‖∑ e ∈ s, v e‖^2 ≤ 6*(x:ℝ)*(d:ℝ)⁻¹ := by
  have h : ‖∑ e ∈ s, v e‖ ≤ s.card := by
    apply le_trans (norm_sum_le _ _)
    simpa using sum_le_sum hv
  have c : d*s.card^2 ≤ 6*x := by
    rcases s.eq_empty_or_nonempty with rfl|hn
    · simp
    let m := s.max' hn
    have hm := hs m (s.max'_mem hn)
    have hsub : s ⊆ Icc 1 m := fun e he => mem_Icc.mpr ⟨(hs e he).1,s.le_max' _ he⟩
    have hc : s.card ≤ m := by simpa using card_le_card hsub
    exact le_trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hc 2)) ((fast x d m hd hm.1).mp hm.2)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0:ℝ)<d),mul_comm]
  have z : (d:ℝ)*(s.card:ℝ)^2 ≤ 6*(x:ℝ) := by exact_mod_cast c
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)) z

def E (h : ℕ) (s : ℕ → Finset ℕ) (v : ℕ → ℕ → V) :=
  ∑ d ∈ Icc 1 h, ‖∑ e ∈ s d, v d e‖^2
theorem cap (x h : ℕ) (s : ℕ → Finset ℕ) (v : ℕ → ℕ → V)
    (hv : ∀ d, ∀ e ∈ s d, ‖v d e‖ ≤ 1)
    (hs : ∀ d, ∀ e ∈ s d, 0 < e ∧ e ≤ clock x d e) :
    E h s v ≤ 6*(x:ℝ)*(1+Real.log h) := by
  have a := harmonic_le_one_add_log h
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at a
  apply le_trans _ (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 6*(x:ℝ)))
  rw [Finset.mul_sum]
  exact sum_le_sum (fun d hd => row x d (mem_Icc.mp hd).1 _ _ (hv d) (hs d))
theorem uniform (x h k : ℕ) (hh : 1 ≤ h) (hx : h ≤ 3*x)
    (s : ℕ → Finset ℕ) (v : ℕ → ℕ → V)
    (hv : ∀ d, ∀ e ∈ s d, ‖v d e‖ ≤ 1)
    (hs : ∀ d, ∀ e ∈ s d, 0 < e ∧ e ≤ clock x d e) :
    E h s v ^ k ≤ (6^k * (k.factorial:ℝ) * Real.exp 1 * 3)*(x:ℝ)^(k+1) := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ h by exact_mod_cast hh)
  have he := Real.pow_div_factorial_le_exp _ (show 0 ≤ 1+Real.log h by positivity) k
  rw [Real.exp_add, Real.exp_log (by exact_mod_cast (show 0 < h by omega))] at he
  have a := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp he
  have b : (h:ℝ) ≤ 3*x := by exact_mod_cast hx
  have t : 0 ≤ E h s v := by unfold E; positivity
  apply le_trans (pow_le_pow_left₀ t (cap x h s v hv hs) k)
  rw [mul_pow]
  calc
    _ ≤ (6*(x:ℝ))^k * ((Real.exp 1*(3*x))*k.factorial) := by gcongr; exact a.trans (by gcongr)
    _ = _ := by ring
def slow (x : ℕ) (s : ℕ → Finset ℕ) (d : ℕ) := (s d).filter (fun e => clock x d e < e)
def quick (x : ℕ) (s : ℕ → Finset ℕ) (d : ℕ) := (s d).filter (fun e => e ≤ clock x d e)
theorem bounds (x h : ℕ) (s : ℕ → Finset ℕ) (v : ℕ → ℕ → V)
    (hv : ∀ d, ∀ e ∈ s d, ‖v d e‖ ≤ 1)
    (hs : ∀ d, ∀ e ∈ s d, 0 < e) :
    E h s v ≤ 2 * E h (slow x s) v + 12*(x:ℝ)*(1+Real.log h) ∧
    E h (slow x s) v ≤ 2 * E h s v + 12*(x:ℝ)*(1+Real.log h) := by
  have q := cap x h (quick x s) v (fun d e he => hv d e (mem_filter.mp he).1)
    (fun d e he => ⟨hs d e (mem_filter.mp he).1,(mem_filter.mp he).2⟩)
  have sum (d : ℕ) : (∑ e ∈ s d, v d e) =
      (∑ e ∈ slow x s d, v d e) + (∑ e ∈ quick x s d, v d e) := by
    simpa [slow,quick] using (Finset.sum_filter_add_sum_filter_not (s d) (fun e => clock x d e < e) (v d)).symm
  have b (a c : V) : ‖a+c‖^2 ≤ 2*‖a‖^2 + 2*‖c‖^2 := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a c) 2)
    nlinarith [sq_nonneg (‖a‖-‖c‖)]
  have direct : E h s v ≤ 2 * E h (slow x s) v + 2 * E h (quick x s) v := by
    unfold E
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    rw [sum d]
    exact b _ _
  have reverse : E h (slow x s) v ≤ 2 * E h s v + 2 * E h (quick x s) v := by
    unfold E
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    have z := b (∑ e ∈ s d, v d e) (-(∑ e ∈ quick x s d, v d e))
    rw [norm_neg, ← sub_eq_add_neg,eq_sub_of_add_eq (sum d).symm |>.symm] at z
    exact z
  constructor <;> linarith
theorem lowerZone (x d e h : ℕ) (high : 2*x < d*d) (de : d < e)
    (eh : e ≤ h) (hh : h*h ≤ 3*x) (he : 2 < e) :
    clock x d e = 2 ∧ clock x d e / 72 = 0 ∧ clock x d e < e := by
  have lo := Nat.mul_le_mul_left d de.le
  have up := (Nat.mul_le_mul (de.le.trans eh) eh).trans hh
  have eq : clock x d e = 2 := by
    unfold clock
    have a := (Nat.le_div_iff_mul_le (show 0 < d*e by omega)).mpr (show 2*(d*e) ≤ 6*x by omega)
    have b := (Nat.div_lt_iff_lt_mul (show 0 < d*e by omega)).mpr (show 6*x < 3*(d*e) by omega)
    omega
  omega
theorem channels {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (u v : W) :
    ‖u + v‖^2 + ‖u - v‖^2 = 2*(‖u‖^2 + ‖v‖^2) := by
  rw [norm_add_sq_real,norm_sub_sq_real]
  ring
#print axioms channels
#print axioms lowerZone
#print axioms bounds
def U (f : ℕ → ℝ) : Prop := ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 ≤ C ∧
  ∀ x : ℕ, 0 < x → f x ^ k ≤ C * (x:ℝ)^(k+1)
theorem transport {f g : ℕ → ℝ} (h : ℕ → ℕ)
    (hh : ∀ x, 0 < x → 1 ≤ h x ∧ h x ≤ 3*x)
    (hf : ∀ x, 0 ≤ f x) (_hg : ∀ x, 0 ≤ g x)
    (b : ∀ x, f x ≤ 2*g x + 12*(x:ℝ)*(1+Real.log (h x))) (u : U g) : U f := by
  intro k hk
  obtain ⟨C,hc,hu⟩ := u k hk
  refine ⟨4^k*C+24^k*k.factorial*Real.exp 1*3,by positivity,?_⟩
  intro x hx
  obtain ⟨lo,up⟩ := hh x hx
  have hl := Real.log_nonneg (show (1:ℝ) ≤ h x by exact_mod_cast lo)
  have he := Real.pow_div_factorial_le_exp _ (show 0 ≤ 1+Real.log (h x) by positivity) k
  rw [Real.exp_add,Real.exp_log (by exact_mod_cast (show 0 < h x by omega))] at he
  have a := (div_le_iff₀ (by positivity : 0 < (k.factorial:ℝ))).mp he
  have h3 : (h x:ℝ) ≤ 3*x := by exact_mod_cast up
  rw [add_mul]
  rcases le_total (g x) (6*(x:ℝ)*(1+Real.log (h x))) with small | big
  · apply le_add_of_nonneg_of_le (by positivity)
    have t : f x ≤ 24*(x:ℝ)*(1+Real.log (h x)) := by linarith [b x]
    apply le_trans (pow_le_pow_left₀ (hf x) t k)
    rw [mul_pow]
    calc
      _ ≤ (24*(x:ℝ))^k * ((Real.exp 1*(3*x))*k.factorial) := by gcongr; exact a.trans (by gcongr)
      _ = _ := by ring
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have t : f x ≤ 4*g x := by linarith [b x]
    apply le_trans (pow_le_pow_left₀ (hf x) t k)
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu x hx) (by positivity)
theorem equivalence (h : ℕ → ℕ) (hh : ∀ x, 0 < x → 1 ≤ h x ∧ h x ≤ 3*x)
    (s : ℕ → ℕ → Finset ℕ) (v : ℕ → ℕ → ℕ → V)
    (hv : ∀ x d, ∀ e ∈ s x d, ‖v x d e‖ ≤ 1)
    (hs : ∀ x d, ∀ e ∈ s x d, 0 < e) :
    U (fun x => E (h x) (s x) (v x)) ↔ U (fun x => E (h x) (slow x (s x)) (v x)) := by
  have nn (x : ℕ) (t : ℕ → Finset ℕ) : 0 ≤ E (h x) t (v x) := by unfold E; positivity
  exact ⟨transport h hh (fun x => nn x _) (fun x => nn x _) (fun x => (bounds x _ _ _ (hv x) (hs x)).2),
    transport h hh (fun x => nn x _) (fun x => nn x _) (fun x => (bounds x _ _ _ (hv x) (hs x)).1)⟩
#print axioms equivalence
def ht (x : ℕ) := Nat.sqrt (3*x)
def supp (x d : ℕ) := (Icc 1 (ht x)).filter fun e =>
  Squarefree d ∧ Nat.Coprime d 6 ∧ Squarefree e ∧ Nat.Coprime e 6 ∧ d < e ∧ ht x < d*e
def idx (n : ℕ) : Fin 36 := ⟨min (n%72) (71-n%72), by omega⟩
def vec (x d e : ℕ) : EuclideanSpace ℝ (Fin 36) :=
  EuclideanSpace.single (idx (clock x d e))
    ((-1:ℝ)^(d.primeFactors.card+e.primeFactors.card+(if clock x d e % 72 < 36 then 0 else 1)))
theorem unit (x d e : ℕ) : ‖vec x d e‖ ≤ 1 := by
  simp [vec,norm_pow]
theorem heightRules (x : ℕ) (hx : 0 < x) : 1 ≤ ht x ∧ ht x ≤ 3*x := by
  unfold ht
  constructor
  · exact Nat.le_sqrt.mpr (by omega)
  · exact Nat.sqrt_le_self _
def A (x : ℕ) := E (ht x) (supp x) (vec x)
def ASlow (x : ℕ) := E (ht x) (slow x (supp x)) (vec x)
theorem fvlt : U A ↔ U ASlow :=
  equivalence ht heightRules supp vec (fun x d e _ => unit x d e)
    (fun _ _ _ he => (mem_Icc.mp (mem_filter.mp he).1).1)
#print axioms fvlt

#print axioms fast
#print axioms cap
#print axioms uniform
end WindCap
