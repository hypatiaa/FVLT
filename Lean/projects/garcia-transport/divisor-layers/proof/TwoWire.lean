import DivisorStep

namespace AtlasPairs.SupercharUnconditional.FixedHeight
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

def edge (n a : ℕ) : ℝ := 2 * coprimeWeight a * coprimeWeight n *
    (1/(n:ℝ) - 1/(2*(a:ℝ)))

def allowed (n m : ℕ) := (Ico 1 n).filter fun a =>
  n < 2*a ∧ a.Coprime m ∧ (a*n).Coprime 6

def wire (n m : ℕ) : ℝ := ∑ a ∈ allowed n m, edge n a

-- The density factorization is reproduced from the private García lemma.
private theorem wire_density {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a.Coprime b) (h6 : (a * b).Coprime 6) :
    coprimeWeight a * coprimeWeight b =
      (μ a : ℝ) * (μ b : ℝ) * (density (6 * a * b) / density 6) := by
  have h6a : a.Coprime 6 := (Nat.coprime_mul_iff_left.mp h6).1
  have h6b : b.Coprime 6 := (Nat.coprime_mul_iff_left.mp h6).2
  have hda : (6 : ℕ).Coprime a := h6a.symm
  have hdb : (6 : ℕ).Coprime b := h6b.symm
  have hd6ab : (6 : ℕ).Coprime (a * b) := h6.symm
  have hpf1 : (6 * a * b).primeFactors =
      (6 : ℕ).primeFactors ∪ (a.primeFactors ∪ b.primeFactors) := by
    rw [mul_assoc, hd6ab.primeFactors_mul, hab.primeFactors_mul]
  have hdisj1 : Disjoint (6 : ℕ).primeFactors (a.primeFactors ∪ b.primeFactors) := by
    rw [← hab.primeFactors_mul]
    exact Nat.Coprime.disjoint_primeFactors hd6ab
  have hdisj2 : Disjoint a.primeFactors b.primeFactors := Nat.Coprime.disjoint_primeFactors hab
  have hd_eq : density (6 * a * b) =
      density 6 * ((∏ p ∈ a.primeFactors, (p : ℝ) / (p + 1)) *
        (∏ p ∈ b.primeFactors, (p : ℝ) / (p + 1))) := by
    unfold density
    rw [hpf1, prod_union hdisj1, prod_union hdisj2]
    ring
  rw [hd_eq, mul_div_cancel_left₀ _ density_six_pos.ne']
  unfold coprimeWeight
  rw [ite_eq_left ⟨ha, h6a⟩, ite_eq_left ⟨hb, h6b⟩]
  ring


theorem step_wire (n : ℕ) :
    total (n+1) - total n = wire (n+1) (n+1) := by
  unfold total pairCoefficient
  rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), add_div]
  rw [show ∀ a b c : ℝ, a + (b + c) - (a + b) = c by intros; ring]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨hia,_,hc,h6⟩ := mem_filter.mp ha
  unfold edge
  rw [mul_assoc 2 (coprimeWeight a), wire_density (mem_Ico.mp hia).1 (by omega) hc h6]
  ring

theorem weight_cap (n : ℕ) : |coprimeWeight n| ≤ 1 := by
  unfold coprimeWeight
  split
  · rw [abs_mul]
    have h : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast (show |μ n| ≤ 1 from abs_moebius_le_one)
    apply (mul_le_of_le_one_left (abs_nonneg _) h).trans
    rw [abs_of_nonneg (by positivity)]
    rw [← Finset.prod_const_one (s := n.primeFactors) (M := ℝ)]
    exact Finset.prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => (div_le_one (by positivity)).mpr (by simp))
  · simp

theorem edge_cap {n m a : ℕ} (ha : a ∈ allowed n m) :
    |edge n a| ≤ 1/(n:ℝ) := by
  obtain ⟨hi,hl,_⟩ := mem_filter.mp ha
  obtain ⟨hu,hv⟩ := mem_Ico.mp hi
  have hp : (0:ℝ) < a := by exact_mod_cast hu
  have hq : (a:ℝ) < n := by exact_mod_cast hv
  have hr : (n:ℝ) < 2*a := by exact_mod_cast hl
  have hn : (0:ℝ) < n := by linarith
  have h1 := one_div_le_one_div_of_le hn hr.le
  have h2 := one_div_le_one_div_of_le (show (0:ℝ) < 2*a by positivity)
    (show (2:ℝ)*a ≤ 2*n by linarith)
  have h3 : 1/(2*(n:ℝ)) = 1/(n:ℝ)/2 := by ring
  unfold edge
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (sub_nonneg.mpr h1)]
  have h4 := (mul_le_of_le_one_left (abs_nonneg (coprimeWeight n)) (weight_cap a)).trans (weight_cap n)
  nlinarith [mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr h1)]

def removed (p q : ℕ) := (allowed (p*q) p).filter (fun a => q ∣ a)

theorem prime_split_wire {p q : ℕ} (hq : q.Prime) :
    wire (p*q) p - wire (p*q) (p*q) = ∑ a ∈ removed p q, edge (p*q) a := by
  have he : allowed (p*q) (p*q) = (allowed (p*q) p).filter (fun a => ¬ q ∣ a) := by
    ext a
    simp only [allowed, mem_filter, Nat.coprime_mul_iff_right]
    rw [show a.Coprime q ↔ ¬ q ∣ a from Nat.coprime_comm.trans hq.coprime_iff_not_dvd]
    tauto
  unfold wire removed
  rw [he,sub_eq_iff_eq_add]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem removed_card (p q : ℕ) (hq : 0 < q) : (removed p q).card ≤ p := by
  have hs : removed p q ⊆ (range p).image (fun i => i*q) := by
    intro a ha
    obtain ⟨ha,hd⟩ := mem_filter.mp ha
    obtain ⟨i,rfl⟩ := hd
    have hi := (mem_Ico.mp (mem_filter.mp ha).1).2
    rw [mul_comm q] at hi
    exact mem_image.mpr ⟨i,mem_range.mpr ((Nat.mul_lt_mul_right hq).mp hi),mul_comm _ _⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

theorem prime_error {p q : ℕ} (hp : 0 < p) (hq : q.Prime) :
    |wire (p*q) p - wire (p*q) (p*q)| ≤ 1/(q:ℝ) := by
  rw [prime_split_wire hq]
  have hq' := hq.pos
  calc
    _ ≤ ∑ a ∈ removed p q, |edge (p*q) a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ removed p q, 1/((p*q:ℕ):ℝ) :=
      sum_le_sum fun _ ha => edge_cap (mem_filter.mp ha).1
    _ ≤ (p:ℝ) * (1/((p*q:ℕ):ℝ)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast removed_card p q hq') (by positivity)
    _ = _ := by push_cast; field_simp

def admissible (m : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → m n = n ∨ ∃ q : ℕ, q.Prime ∧ n = m n * q ∧ m n ≤ q

theorem step_budget {m : ℕ → ℕ} (hm : admissible m) (n : ℕ) :
    |wire (n+1) (m (n+1)) - (total (n+1) - total n)| ≤
    2 * (Real.sqrt (n+1) - Real.sqrt n) := by
  rw [step_wire]
  have hs := Real.sqrt_le_sqrt (show (n:ℝ) ≤ n+1 by linarith)
  rcases hm (n+1) (by omega) with he|⟨q,hq,he,hle⟩
  · rw [he,sub_self,abs_zero]; linarith
  have hp : 0 < m (n+1) := Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at he; omega)
  have hb := prime_error hp hq
  rw [← he] at hb
  apply hb.trans
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hl : n+1 ≤ q^2 := by rw [sq]; exact he.le.trans (Nat.mul_le_mul_right _ hle)
  have hr : Real.sqrt (n+1) ≤ q :=
    (Real.sqrt_le_iff.mpr ⟨hq'.le, by exact_mod_cast hl⟩)
  apply (div_le_iff₀ hq').mpr
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity),
    Real.sq_sqrt (show (0:ℝ) ≤ n by positivity),
    mul_nonneg (sub_nonneg.mpr hs) (show (0:ℝ) ≤ 2*q-(Real.sqrt (n+1)+Real.sqrt n) by linarith)]

theorem accumulated {m : ℕ → ℕ} (hm : admissible m) (a b : ℕ) (hab : a ≤ b) :
    |(∑ i ∈ Ico a b, wire (i+1) (m (i+1))) - (total b - total a)| ≤
      2 * (Real.sqrt b - Real.sqrt a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h, (show ∀ w v x y z : ℝ,
      w + v - (z-x) = (w-(y-x)) + (v-(z-y)) by intros; ring) _ _ _ (total b) _]
    apply (abs_add_le _ _).trans
    push_cast
    linarith [step_budget hm b]

end
end AtlasPairs.SupercharUnconditional.FixedHeight

