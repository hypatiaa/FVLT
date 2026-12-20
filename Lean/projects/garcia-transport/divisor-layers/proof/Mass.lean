import Multi
namespace AtlasPairs.SupercharUnconditional.FixedHeight.Mass
open Finset Multi
noncomputable section

-- Signed subset expansion. The value on a list is its mixed filter difference.
def expand : (List ℕ → ℝ) → List ℕ → ℝ
  | f, [] => f []
  | f, q :: qs => expand (fun s => f s - f (q::s)) qs

theorem expand_wire (n d : ℕ) (qs : List ℕ) :
    expand (mixed n d) qs = wire n (d*qs.prod) := by
  induction qs generalizing d with
  | nil => simp [expand,mixed]
  | cons q qs ih =>
    have he : (fun s => mixed n d s - mixed n d (q::s)) = mixed n (d*q) := by
      funext s
      rw [mixed]; ring
    rw [expand,he,ih,List.prod_cons,mul_assoc]

theorem forecast_split (n d : ℕ) (qs : List ℕ) :
    forecast n d qs = expand (mixed n d) qs - (-1:ℝ)^qs.length * mixed n d qs := by
  rw [forecast,faces_expansion,expand_wire]
  have h : (-1:ℝ)^qs.length * (-1:ℝ)^qs.length = 1 := by rw [← mul_pow]; norm_num
  rw [neg_mul,mul_sub,← mul_assoc,h]; ring

-- No restriction d before the prime directions are applied.
theorem cell {p : ℕ} {qs : List ℕ} (h : valid p 1 qs) (hc : p.Coprime 6) :
    mixed (p*qs.prod) 1 qs =
    (qs.map gain).prod * (coprimeWeight p * Sweep.core qs.prod p) := by
  rw [all_directions h,one_mul,Sweep.unfold_core _ hc]

theorem freeze {p b : ℕ} {qs : List ℕ} (h : valid p 1 qs) (hc : p.Coprime 6)
    (hb : 0 < b) (hle : b ≤ p) (hw : (p:ℝ)-b ≤ Real.sqrt p) :
    |mixed (p*qs.prod) 1 qs -
      (qs.map gain).prod * (coprimeWeight p * Sweep.core qs.prod b)| ≤
      3 / ((qs.prod:ℝ)*Real.sqrt p) := by
  have hp := base_pos h
  have ht : (0:ℝ) < p := by exact_mod_cast hp
  rw [cell h hc,← mul_sub,← mul_sub,abs_mul,abs_mul]
  have ha := (mul_le_of_le_one_left (abs_nonneg _) (weight_cap p)).trans
    (Sweep.core_move qs.prod hb hle)
  apply (mul_le_mul (product_cap h) ha (by positivity) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 3)) ht.le)
    (by positivity : (0:ℝ) ≤ 1/qs.prod)).trans
  have hr : 3*Real.sqrt p/(p:ℝ) = 3/Real.sqrt p := by
    apply (div_eq_div_iff ht.ne' (by positivity)).mpr
    rw [mul_assoc,← sq,Real.sq_sqrt ht.le]
  rw [hr]; exact le_of_eq (by ring)

theorem root_step {p : ℕ} (hp : 0 < p) :
    1/Real.sqrt p ≤ 2*(Real.sqrt p - Real.sqrt ((p:ℝ)-1)) := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h1 := Real.sqrt_le_sqrt (show (p:ℝ)-1 ≤ p by linarith)
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt p)).mpr
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ p-1 by linarith),
    Real.sq_sqrt (show (0:ℝ) ≤ p by positivity),
    sq_nonneg (Real.sqrt p - Real.sqrt ((p:ℝ)-1))]

theorem root_sum (N : ℕ) :
    (∑ p ∈ Icc 1 N, 1/Real.sqrt p) ≤ 2*Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hh := root_step (Nat.succ_pos n)
    push_cast at hh ⊢
    rw [add_sub_cancel_right] at hh
    linarith

theorem outer_step {j : ℕ} (hj : 0 < j) :
    1/((j:ℝ)*Real.sqrt j) ≤
      4*(1/Real.sqrt j - 1/Real.sqrt ((j:ℝ)+1)) := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h1 := Real.sqrt_le_sqrt (show (j:ℝ) ≤ j+1 by linarith)
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ j by positivity)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ j+1 by positivity)
  have h4 : Real.sqrt ((j:ℝ)+1) * (Real.sqrt ((j:ℝ)+1)+Real.sqrt j) ≤ 4*j := by
    nlinarith [sq_nonneg (Real.sqrt ((j:ℝ)+1)-Real.sqrt j)]
  have h5 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr h1)
  have h6 : (Real.sqrt ((j:ℝ)+1)+Real.sqrt j)*(Real.sqrt ((j:ℝ)+1)-Real.sqrt j) = 1 := by
    nlinarith
  rw [mul_assoc,h6,mul_one] at h5
  field_simp
  nlinarith

theorem outer_sum (N : ℕ) :
    (∑ j ∈ Icc 1 N, 1/((j:ℝ)*Real.sqrt j)) ≤ 4*(1-1/Real.sqrt ((N:ℝ)+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hh := outer_step (Nat.succ_pos n)
    push_cast at hh ⊢
    linarith

theorem row_price (X j : ℕ) (hj : 0 < j) :
    (∑ p ∈ Icc 1 (X/j), 3/((j:ℝ)*Real.sqrt p)) ≤
      6*Real.sqrt X * (1/((j:ℝ)*Real.sqrt j)) := by
  have ht : Real.sqrt ((X/j:ℕ):ℝ) * Real.sqrt j ≤ Real.sqrt X := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.div_mul_le_self X j)
  have he (p : ℕ) : 3/((j:ℝ)*Real.sqrt p) = (3/(j:ℝ))*(1/Real.sqrt p) := by ring
  simp_rw [he]
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (root_sum _) (by positivity : (0:ℝ) ≤ 3/j)).trans
  field_simp
  linarith

theorem total_price (X : ℕ) :
    (∑ j ∈ Icc 1 X, ∑ p ∈ Icc 1 (X/j), 3/((j:ℝ)*Real.sqrt p)) ≤ 24*Real.sqrt X := by
  apply (sum_le_sum fun j hj => row_price X j (mem_Icc.mp hj).1).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (outer_sum X) (by positivity : 0 ≤ 6*Real.sqrt X)).trans
  nlinarith [mul_nonneg (Real.sqrt_nonneg (X:ℝ))
    (show (0:ℝ) ≤ 1/Real.sqrt ((X:ℝ)+1) by positivity)]

-- One row per direction product, one slot per complementary height.
theorem frozen_sum (X : ℕ) (S : ℕ → Finset ℕ) (Q : ℕ → List ℕ) (B : ℕ → ℕ → ℕ)
    (c : ℕ → ℕ → ℝ)
    (h : ∀ j ∈ Icc 1 X, ∀ p ∈ S j,
      (Q j).prod = j ∧ p ∈ Icc 1 (X/j) ∧ valid p 1 (Q j) ∧ p.Coprime 6 ∧
      0 < B j p ∧ B j p ≤ p ∧ (p:ℝ)-B j p ≤ Real.sqrt p ∧ |c j p| ≤ 1) :
    |(∑ j ∈ Icc 1 X, ∑ p ∈ S j, c j p * mixed (p*j) 1 (Q j)) -
      ∑ j ∈ Icc 1 X, ∑ p ∈ S j, c j p *
      ((List.map gain (Q j)).prod * (coprimeWeight p * Sweep.core j (B j p)))| ≤
      24*Real.sqrt X := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (total_price X)
  refine sum_le_sum fun j hj => ?_
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hs : S j ⊆ Icc 1 (X/j) := fun p hp => (h j hj p hp).2.1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
    show (0:ℝ) ≤ 3/((j:ℝ)*Real.sqrt p) by positivity))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨he,_,hv,hc,hb,hl,hw,ht⟩ := h j hj p hp
  rw [← mul_sub,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) ht).trans
  simpa only [he] using freeze hv hc hb hl hw

theorem block_factor (j b : ℕ) (qs : List ℕ) (s : Finset ℕ) (c : ℕ → ℝ) :
    (∑ p ∈ s, c p * ((List.map gain qs).prod * (coprimeWeight p * Sweep.core j b))) =
      (List.map gain qs).prod * Sweep.core j b * ∑ p ∈ s, c p * coprimeWeight p := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem large_directions (X K : ℕ) (hk : 0 < K) (hx : K ≤ X)
    (S : ℕ → Finset ℕ) (Q : ℕ → List ℕ)
    (h : ∀ j ∈ Ioc K X, ∀ p ∈ S j, (Q j).prod = j ∧ p ∈ Icc 1 (X/j) ∧ valid p 1 (Q j)) :
    (∑ j ∈ Ioc K X, ∑ p ∈ S j, |mixed (p*j) 1 (Q j)|) ≤ (X:ℝ)/K := by
  calc
    _ ≤ ∑ j ∈ Ioc K X, ((X:ℝ)/((j:ℝ)-1)-X/j) := by
      refine sum_le_sum fun j hj => ?_
      have ht : (1:ℝ) < j := by exact_mod_cast (lt_of_le_of_lt hk (mem_Ioc.mp hj).1)
      have hs : S j ⊆ Icc 1 (X/j) := fun p hp => (h j hj p hp).2.1
      have hc : (S j).card ≤ X/j := (card_le_card hs).trans (by simp)
      calc
        _ ≤ ∑ _p ∈ S j, 1/(j:ℝ) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨he,_,hv⟩ := h j hj p hp
          simpa only [he] using mixed_bound hv
        _ ≤ (X:ℝ)/j/j := by
          rw [sum_const,nsmul_eq_mul,mul_one_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply (le_div_iff₀ (by positivity : (0:ℝ)<j)).mpr
          exact_mod_cast (Nat.le_div_iff_mul_le (hk.trans (mem_Ioc.mp hj).1)).mp hc
        _ ≤ _ := by
          have hu : 0 < (j:ℝ)-1 := by linarith
          field_simp
          nlinarith
    _ = (X:ℝ)/K-X/X := by
      generalize X = Y at * 
      suffices aux : ∀ b : ℕ, K ≤ b →
          (∑ j ∈ Ioc K b, ((Y:ℝ)/((j:ℝ)-1)-Y/j)) = (Y:ℝ)/K-Y/b from aux Y hx
      intro b hb
      induction b,hb using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [sum_Ioc_succ_top hb,ih]
        push_cast
        rw [add_sub_cancel_right]
        ring
    _ ≤ _ := sub_le_self _ (by positivity)


theorem same_sign (s : Finset ℕ) (f : ℕ → ℝ)
    (h : (∀ p ∈ s, 0 ≤ f p) ∨ (∀ p ∈ s, f p ≤ 0)) :
    |∑ p ∈ s, f p| = ∑ p ∈ s, |f p| := by
  rcases h with h|h
  · rw [abs_of_nonneg (sum_nonneg h)]
    exact sum_congr rfl fun p hp => (abs_of_nonneg (h p hp)).symm
  · rw [abs_of_nonpos (sum_nonpos h), ← sum_neg_distrib]
    exact sum_congr rfl fun p hp => (abs_of_nonpos (h p hp)).symm

open ArithmeticFunction
def attenuation (q : ℕ) : ℝ := 1 / ((q:ℝ)+1)

theorem prime_flip {q : ℕ} (hq : q.Prime) (hc : q.Coprime 6) :
    -gain q = attenuation q * coprimeWeight q := by
  unfold gain attenuation coprimeWeight
  rw [ite_eq_left ⟨hq.pos,hc⟩,moebius_apply_prime hq,hq.primeFactors,prod_singleton]
  push_cast
  field_simp

theorem aligned {p d : ℕ} {qs : List ℕ} (h : valid p d qs) (hc : p.Coprime 6) :
    (-1:ℝ)^qs.length * (qs.map gain).prod * coprimeWeight p =
      (qs.map attenuation).prod * coprimeWeight (p*qs.prod) := by
  induction qs generalizing p with
  | nil => simp
  | cons q qs ih =>
    have hp := base_pos h
    obtain ⟨hq,h6,hf,_,ht,_⟩ := h
    have he := ih ht (Nat.coprime_mul_iff_left.mpr ⟨hc,h6⟩)
    rw [Sweep.multiply hp hq.pos hc h6 hf] at he
    simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ,← mul_assoc p q]
    rw [mul_assoc (attenuation q),← he]
    have hh := prime_flip hq h6
    linear_combination ((-1:ℝ)^qs.length * (qs.map gain).prod * coprimeWeight p) * hh

theorem signed_cell {p : ℕ} {qs : List ℕ} (h : valid p 1 qs) (hc : p.Coprime 6) :
    (-1:ℝ)^qs.length * mixed (p*qs.prod) 1 qs =
      (qs.map attenuation).prod * coprimeWeight (p*qs.prod) * Sweep.core qs.prod p := by
  rw [cell h hc,← aligned h hc]
  ring

theorem positive_attenuation (qs : List ℕ) : 0 < (qs.map attenuation).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_pos (by unfold attenuation; positivity) ih

end
end AtlasPairs.SupercharUnconditional.FixedHeight.Mass
