import Sweeps
namespace AtlasPairs.SupercharUnconditional.FixedHeight.Multi
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

theorem repeated_zero {i q : ℕ} (hq : q.Prime) (hi : q ∣ i) :
    coprimeWeight (i*q) = 0 := by
  have hn : ¬ Squarefree (i*q) := fun h =>
    hq.ne_one (Nat.isUnit_iff.mp (h q (Nat.mul_dvd_mul hi (dvd_refl q))))
  simp [coprimeWeight,moebius_eq_zero_of_not_squarefree hn]

theorem remove_image {p q d : ℕ} (hq : q.Prime) (hc : q.Coprime 6) (hd : q.Coprime d) :
    (allowed (p*q) d).filter (fun a => q ∣ a) =
    (allowed p d).image (fun i => i*q) := by
  have iffmem (a : ℕ) : a*q ∈ (allowed (p*q) d).filter (fun i => q ∣ i) ↔ a ∈ allowed p d := by
    have hu : 1 ≤ a*q ↔ 1 ≤ a := by
      change 0 < a*q ↔ 0 < a
      simp [Nat.mul_pos_iff_of_pos_right hq.pos]
    simp only [allowed,mem_filter,mem_Ico,hu,Nat.mul_lt_mul_right hq.pos,
      ← mul_assoc 2 a q,Nat.coprime_mul_iff_left,dvd_mul_left]
    tauto
  ext b
  constructor
  · intro hb
    obtain ⟨a,rfl⟩ := (mem_filter.mp hb).2
    rw [mul_comm q a] at hb ⊢
    exact mem_image.mpr ⟨a,(iffmem a).mp hb,rfl⟩
  · intro hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact (iffmem a).mpr ha

theorem filter_step (n d : ℕ) {q : ℕ} (hq : q.Prime) :
    wire n d - wire n (d*q) = ∑ a ∈ (allowed n d).filter (fun a => q ∣ a), edge n a := by
  have he : allowed n (d*q) = (allowed n d).filter (fun a => ¬ q ∣ a) := by
    ext a
    simp only [allowed,mem_filter,Nat.coprime_mul_iff_right]
    rw [show a.Coprime q ↔ ¬ q ∣ a from Nat.coprime_comm.trans hq.coprime_iff_not_dvd]
    tauto
  unfold wire
  rw [he,sub_eq_iff_eq_add]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem any_direction {p q d : ℕ} (hp : 0 < p) (hq : q.Prime) (hc : q.Coprime 6)
    (hd : q.Coprime d) (hf : p.Coprime q) :
    wire (p*q) d - wire (p*q) (d*q) = gain q * wire p (d*q) := by
  rw [filter_step _ _ hq,remove_image hq hc hd,
    sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hq.pos h)]
  have he : allowed p (d*q) = (allowed p d).filter (fun a => ¬ q ∣ a) := by
    ext a
    simp only [allowed,mem_filter,Nat.coprime_mul_iff_right]
    rw [show a.Coprime q ↔ ¬ q ∣ a from Nat.coprime_comm.trans hq.coprime_iff_not_dvd]
    tauto
  unfold wire
  rw [he,sum_filter,mul_sum]
  refine sum_congr rfl ?_
  intro a ha
  obtain ⟨hi,_,_,h6⟩ := mem_filter.mp ha
  obtain ⟨ha1,_⟩ := mem_Ico.mp hi
  obtain ⟨ha6,hp6⟩ := Nat.coprime_mul_iff_left.mp h6
  split_ifs with h
  · simp [edge,repeated_zero hq h]
  · unfold edge gain
    rw [Sweep.multiply ha1 hq.pos ha6 hc (hq.coprime_iff_not_dvd.mpr h).symm,
        Sweep.multiply hp hq.pos hp6 hc hf,← lift_factor hq hc]
    push_cast
    have hq' := hq.pos
    field_simp


theorem mask_cost {p q d : ℕ} (hp : 0 < p) (hq : q.Prime) :
    |wire p d - wire p (d*q)| ≤ 1/(q:ℝ) := by
  rw [filter_step _ _ hq]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun a ha => edge_cap (mem_filter.mp ha).1).trans
  have sub : (allowed p d).filter (fun a => q ∣ a) ⊆ (Icc 1 (p/q)).image (fun i => i*q) := by
    intro a ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    obtain ⟨i,rfl⟩ := hd
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp ha).1
    rw [mul_comm q] at hl hu
    have hi : 1 ≤ i := by by_contra! h; simp [show i = 0 by omega] at hl
    exact mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi,(Nat.le_div_iff_mul_le hq.pos).mpr hu.le⟩,mul_comm _ _⟩
  have hc := (card_le_card sub).trans (card_image_le.trans (show (Icc 1 (p/q)).card ≤ p/q by simp))
  have ht := (Nat.le_div_iff_mul_le hq.pos).mp hc
  rw [sum_const,nsmul_eq_mul,mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hq.pos : (0:ℝ) < q)).mpr
  rw [one_mul]
  exact_mod_cast ht

theorem old_defect {p q : ℕ} (hp : 0 < p) (hq : q.Prime) (hc : q.Coprime 6)
    (hf : p.Coprime q) :
    |wire (p*q) p - wire (p*q) (p*q) - gain q * wire p p| ≤ 1/(q:ℝ)^2 := by
  rw [any_direction hp hq hc hf.symm hf,← mul_sub,abs_mul,abs_of_pos (gain_bounds hq hc).1,
      abs_sub_comm]
  have ht := hq.pos
  apply (mul_le_mul (gain_bounds hq hc).2.2 (mask_cost hp hq) (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

def mixed (n d : ℕ) : List ℕ → ℝ
  | [] => wire n d
  | q :: qs => mixed n d qs - mixed n (d*q) qs

def valid (p d : ℕ) : List ℕ → Prop
  | [] => 0 < p
  | q :: qs => q.Prime ∧ q.Coprime 6 ∧ p.Coprime q ∧ q.Coprime (d*qs.prod) ∧
      valid (p*q) d qs ∧ valid (p*q) (d*q) qs

theorem base_pos {p d : ℕ} {qs : List ℕ} (h : valid p d qs) : 0 < p := by
  induction qs generalizing p d with
  | nil => exact h
  | cons q qs ih =>
    obtain ⟨_,_,_,_,hs,_⟩ := h
    exact Nat.pos_of_mul_pos_right (ih hs)

theorem all_directions {p d : ℕ} {qs : List ℕ} (h : valid p d qs) :
    mixed (p*qs.prod) d qs = (qs.map gain).prod * wire p (d*qs.prod) := by
  induction qs generalizing p d with
  | nil => simp [mixed]
  | cons q qs ih =>
    have hp := base_pos h
    obtain ⟨hq,hc,hf,hd,hs,ht⟩ := h
    rw [mixed,List.prod_cons,← mul_assoc,ih hs,ih ht,← mul_sub,
      show d*q*qs.prod = d*qs.prod*q by ring,any_direction hp hq hc hd hf,
      List.map_cons,List.prod_cons,show d*(q*qs.prod) = d*qs.prod*q by ring]
    ring

theorem product_cap {p d : ℕ} {qs : List ℕ} (h : valid p d qs) :
    |(qs.map gain).prod| ≤ 1/(qs.prod:ℝ) := by
  induction qs generalizing p d with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hq,hc,_,_,hs,_⟩ := h
    rw [List.map_cons,List.prod_cons,List.prod_cons,Nat.cast_mul,abs_mul,
        abs_of_pos (gain_bounds hq hc).1]
    have := hq.pos
    exact (mul_le_mul (gain_bounds hq hc).2.2 (ih hs) (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))

theorem mixed_bound {p d : ℕ} {qs : List ℕ} (h : valid p d qs) :
    |mixed (p*qs.prod) d qs| ≤ 1/(qs.prod:ℝ) := by
  rw [all_directions h,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (wire_cap _ _ (base_pos h))).trans (product_cap h)

-- Recursively omit the fully restricted corner.
def faces (n d : ℕ) : List ℕ → ℝ
  | [] => 0
  | q :: qs => mixed n d qs - faces n (d*q) qs


theorem faces_expansion (n d : ℕ) (qs : List ℕ) :
    faces n d qs = mixed n d qs - (-1:ℝ)^qs.length * wire n (d*qs.prod) := by
  induction qs generalizing d with
  | nil => simp [faces,mixed]
  | cons r rs hh =>
    rw [faces,mixed,hh,List.prod_cons,← mul_assoc,List.length_cons,pow_succ]
    ring

def forecast (n d : ℕ) (qs : List ℕ) := -((-1:ℝ)^qs.length) * faces n d qs

theorem forecast_error (n d : ℕ) (qs : List ℕ) :
    |wire n (d*qs.prod) - forecast n d qs| = |mixed n d qs| := by
  have h : (-1:ℝ)^qs.length * (-1:ℝ)^qs.length = 1 := by rw [← mul_pow]; norm_num
  rw [forecast,faces_expansion,neg_mul,sub_neg_eq_add,mul_sub,← mul_assoc,h,one_mul]
  rw [show ∀ a b : ℝ, a+(b-a)=b by intros;ring,abs_mul,abs_pow]
  norm_num

theorem zero_top {d : ℕ} {qs : List ℕ} (h : valid 1 d qs) :
    forecast qs.prod d qs = wire qs.prod (d*qs.prod) := by
  have he := all_directions h
  have hz : wire 1 (d*qs.prod) = 0 := by simp [wire,allowed]
  rw [one_mul,hz,mul_zero] at he
  have ha := forecast_error qs.prod d qs
  rw [he,abs_zero,abs_eq_zero,sub_eq_zero] at ha
  exact ha.symm

theorem step {p i d : ℕ} {qs : List ℕ} (h : valid p d qs)
    (he : i+1 = p*qs.prod) (hl : p ≤ qs.prod) :
    |wire (i+1) (d*qs.prod) - forecast (i+1) d qs| ≤
    2*(Real.sqrt (i+1)-Real.sqrt i) := by
  rw [forecast_error,show mixed (i+1) d qs = mixed (p*qs.prod) d qs by rw [he]]
  apply (mixed_bound h).trans
  have hs := Real.sqrt_le_sqrt (show (i:ℝ) ≤ i+1 by linarith)
  have hq : (0:ℝ) < qs.prod := by exact_mod_cast (base_pos h).trans_le hl
  have ht : i+1 ≤ qs.prod^2 := by rw [sq]; exact he.le.trans (Nat.mul_le_mul_right _ hl)
  have hr : Real.sqrt (i+1) ≤ qs.prod :=
    Real.sqrt_le_iff.mpr ⟨hq.le, by exact_mod_cast ht⟩
  apply (div_le_iff₀ hq).mpr
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ i+1 by positivity),
    Real.sq_sqrt (show (0:ℝ) ≤ i by positivity),
    mul_nonneg (sub_nonneg.mpr hs) (show (0:ℝ) ≤ 2*(qs.prod:ℝ)-(Real.sqrt (i+1)+Real.sqrt i) by linarith)]

theorem band (P D : ℕ → ℕ) (Q : ℕ → List ℕ) (a b : ℕ) (hab : a ≤ b)
    (S : Finset ℕ) (hs : S ⊆ Ico a b)
    (h : ∀ i ∈ S, valid (P i) (D i) (Q i) ∧ i+1 = P i*(Q i).prod ∧ P i ≤ (Q i).prod) :
    (∑ i ∈ S, |wire (i+1) (D i*(Q i).prod) - forecast (i+1) (D i) (Q i)|)
      ≤ 2*(Real.sqrt b - Real.sqrt a) := by
  let f (i : ℕ) := 2*(Real.sqrt (i+1)-Real.sqrt i)
  apply (sum_le_sum (g:=f) fun i hi => step (h i hi).1 (h i hi).2.1 (h i hi).2.2).trans
  have hn (i : ℕ) : 0 ≤ f i := mul_nonneg (by norm_num) (sub_nonneg.mpr
    (Real.sqrt_le_sqrt (show (i:ℝ) ≤ i+1 by linarith)))
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hn i)).trans
  clear hs h
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb]
    unfold f at *
    push_cast
    linarith

theorem blocked_cube : valid 23 23 [31,29] := by
  simp only [valid,List.prod_cons,List.prod_nil]
  decide

theorem admissible_list {p d : ℕ} {qs : List ℕ} (hp : 0 < p)
    (pr : ∀ q ∈ qs, Nat.Prime q ∧ q.Coprime 6)
    (sep : qs.Pairwise Nat.Coprime)
    (cp : p.Coprime qs.prod) (cd : d.Coprime qs.prod) : valid p d qs := by
  induction qs generalizing p d with
  | nil => exact hp
  | cons q qs ih =>
    obtain ⟨hq,hc⟩ := pr q (by simp)
    have pt : ∀ r ∈ qs, Nat.Prime r ∧ r.Coprime 6 := fun r hr => pr r (List.mem_cons_of_mem _ hr)
    obtain ⟨hs,st⟩ := List.pairwise_cons.mp sep
    have prod_cop (l : List ℕ) (hl : ∀ r ∈ l, q.Coprime r) : q.Coprime l.prod := by
      induction l with
      | nil => simp [Nat.Coprime]
      | cons r rs i =>
        rw [List.prod_cons,Nat.coprime_mul_iff_right]
        exact ⟨hl r (by simp),i (fun b hb => hl b (List.mem_cons_of_mem _ hb))⟩
    have ht := prod_cop qs hs
    rw [List.prod_cons,Nat.coprime_mul_iff_right] at cp cd
    have hl := Nat.coprime_mul_iff_left.mpr ⟨cp.2,ht⟩
    exact ⟨hq,hc,cp.1,Nat.coprime_mul_iff_right.mpr ⟨cd.1.symm,ht⟩,
      ih (Nat.mul_pos hp hq.pos) pt st hl cd.2,
      ih (Nat.mul_pos hp hq.pos) pt st hl (Nat.coprime_mul_iff_left.mpr ⟨cd.2,ht⟩)⟩

theorem signed_transfer (P D : ℕ → ℕ) (Q : ℕ → List ℕ) (a b : ℕ) (hab : a ≤ b)
    (S : Finset ℕ) (hs : S ⊆ Ico a b)
    (h : ∀ i ∈ S, valid (P i) (D i) (Q i) ∧ i+1 = P i*(Q i).prod ∧ P i ≤ (Q i).prod)
    (c : ℕ → ℝ) (hc : ∀ i ∈ S, |c i| ≤ 1) :
    |(∑ i ∈ S, c i * wire (i+1) (D i*(Q i).prod)) -
      ∑ i ∈ S, c i * forecast (i+1) (D i) (Q i)| ≤
        2*(Real.sqrt b - Real.sqrt a) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (band P D Q a b hab S hs h)
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc i hi)

theorem five_prime_cube : valid (23*29) (23*29) [41,37,31] ∧
    41*37 < 31*29*23 ∧ 23*29 ≤ 41*37*31 := by
  simp only [valid,List.prod_cons,List.prod_nil]
  decide

end
end AtlasPairs.SupercharUnconditional.FixedHeight.Multi
