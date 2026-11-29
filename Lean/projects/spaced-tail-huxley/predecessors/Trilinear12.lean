import ComparisonWindows

/-! Exact character transfer for two trilinear product windows, modulo 12. -/
namespace AtlasLog.LowerEdgeTrilinear
open Finset
noncomputable section

abbrev Triple := ℕ × ℕ × ℕ

def index (p : Triple) := p.1 * p.2.1 * p.2.2

def weight (a b v : ℕ → ℂ) (p : Triple) := a p.1 * b p.2.1 * v p.2.2

def twist (χ : Char12) (a : ℕ → ℂ) (n : ℕ) := χ n * a n

theorem twist_norm (χ : Char12) (a : ℕ → ℂ) (n : ℕ) : ‖twist χ a n‖ ≤ ‖a n‖ := by
  rw [twist, norm_mul]
  simpa using mul_le_mul_of_nonneg_right (χ.norm_le_one (n : ZMod 12)) (norm_nonneg (a n))

theorem twist_weight (χ : Char12) (a b v : ℕ → ℂ) (p : Triple) :
    weight (twist χ a) (twist χ b) (twist χ v) p = χ (index p) * weight a b v p := by
  simp only [weight, twist, index, Nat.cast_mul, map_mul]
  ring

private theorem unit12 {r : ℕ} (hr : r ∈ residues) : IsUnit (r : ZMod 12) := by
  apply (ZMod.isUnit_iff_coprime ..).2
  simp [residues] at hr
  rcases hr with h|h|h|h <;> subst r <;> decide

private theorem project (r n : ℕ) (hr : r ∈ residues) (w : ℂ) :
    4 * (if n%12=r then w else 0) =
      ∑ χ : Char12, χ (r : ZMod 12)⁻¹ * (χ n * w) := by
  simp_rw [← mul_assoc]
  rw [← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ (unit12 hr)]
  have small : r < 12 := by simp [residues] at hr; omega
  have eqv : (r:ZMod 12)=(n:ZMod 12) ↔ n%12=r := by
    rw [ZMod.natCast_eq_natCast_iff]; change r%12=n%12 ↔ _
    rw [Nat.mod_eq_of_lt small]; exact eq_comm
  simp only [eqv]
  split_ifs <;> norm_num [show Nat.totient 12=4 by decide]

def box (s : Finset Triple) (x h : ℝ) := s.filter fun p => x < (index p : ℝ) ∧ (index p : ℝ) ≤ x+h

def total (s : Finset Triple) (x h : ℝ) (a b v : ℕ → ℂ) : ℂ :=
  ∑ p ∈ box s x h, weight a b v p

def inClass (s : Finset Triple) (x h : ℝ) (r : ℕ) (a b v : ℕ → ℂ) : ℂ :=
  ∑ p ∈ box s x h, if index p % 12 = r then weight a b v p else 0

theorem recover (s : Finset Triple) (x h : ℝ) (r : ℕ) (hr : r ∈ residues) (a b v : ℕ → ℂ) :
    4 * inClass s x h r a b v = ∑ χ : Char12, χ (r : ZMod 12)⁻¹ *
      total s x h (twist χ a) (twist χ b) (twist χ v) := by
  unfold inClass total
  simp_rw [mul_sum, twist_weight]
  rw [sum_comm (s := (univ : Finset Char12))]
  exact sum_congr rfl fun p _ => project r _ hr _

def difference (F : ℝ → ℂ) (h k : ℝ) : ℂ := F h / (h : ℂ) - F k / (k : ℂ)

theorem recover_difference (s : Finset Triple) (x h k : ℝ) (r : ℕ) (hr : r ∈ residues)
    (a b v : ℕ → ℂ) :
    4 * difference (fun d => inClass s x d r a b v) h k =
    ∑ χ : Char12, χ (r : ZMod 12)⁻¹ * difference
      (fun d => total s x d (twist χ a) (twist χ b) (twist χ v)) h k := by
  simp only [difference, mul_sub, ← mul_div_assoc, recover s x _ r hr, sum_sub_distrib, sum_div]

theorem bound_four_classes (s : Finset Triple) (x h k A : ℝ) (a b v : ℕ → ℂ)
    (bound : ∀ χ : Char12, ‖difference
      (fun d => total s x d (twist χ a) (twist χ b) (twist χ v)) h k‖ ≤ A) :
    ∀ r ∈ residues, ‖difference (fun d => inClass s x d r a b v) h k‖ ≤ A := by
  intro r hr
  have triangle := norm_sum_le (univ : Finset Char12) (fun χ => χ (r : ZMod 12)⁻¹ *
    difference (fun d => total s x d (twist χ a) (twist χ b) (twist χ v)) h k)
  rw [← recover_difference s x h k r hr a b v, norm_mul] at triangle
  have each : ∀ χ : Char12, ‖χ (r : ZMod 12)⁻¹ * difference
      (fun d => total s x d (twist χ a) (twist χ b) (twist χ v)) h k‖ ≤ A := by
    intro χ
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans_eq
      (one_mul _)).trans (bound χ)
  have result := triangle.trans (sum_le_sum fun χ _ => each χ)
  simp [card_char12] at result
  linarith

/-- Squared version of the two separate second-moment budget in the long-factor range. -/
theorem long_factor_budget (Q T M₁ M₂ L : ℝ) (hq : 0 < Q) (ht : Q ≤ T)
    (h₁ : Q ≤ M₁) (h₂ : Q ≤ M₂) (hl : 0 ≤ L) :
    (T+M₁)*(T+M₂)*L ≤ (2*(T/Q))^2*(M₁*M₂*L) := by
  have hratio : 1 ≤ T/Q := (one_le_div hq).2 ht
  have single (M : ℝ) (hm : Q ≤ M) : T+M ≤ 2*(T/Q)*M := by
    have one : T ≤ (T/Q)*M := by
      calc T = (T/Q)*Q := by field_simp
           _ ≤ _ := by gcongr
    have two := mul_le_mul_of_nonneg_right hratio (hq.le.trans hm)
    linarith
  calc _ ≤ (2*(T/Q)*M₁)*(2*(T/Q)*M₂)*L := by
         apply mul_le_mul_of_nonneg_right _ hl
         exact mul_le_mul (single _ h₁) (single _ h₂)
           (add_nonneg (hq.le.trans ht) (hq.le.trans h₂))
           (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hratio)) (hq.le.trans h₁))
       _ = _ := by ring

/-- At the legal equal-length point, the T term of the elementary budget already
exceeds the target power by X^(47/600), independent of the W gain. -/
theorem balanced_loss (X : ℝ) (hx : 0 < X) :
    X^(1/6:ℝ)*X^(247/600:ℝ) = X^(1/2:ℝ)*X^(47/600:ℝ) := by
  rw [← Real.rpow_add hx, ← Real.rpow_add hx]
  norm_num

open MeasureTheory

/-- Apply to the nonnegative magnitudes of A and B after dividing each by its
L² budget, and to |V| divided by its uniform bound, on the frequency band. -/
theorem normalized_moment (ν : Measure ℝ) (f g v : ℝ → ℝ)
    (fpos : ∀ᵐ t ∂ν, 0 ≤ f t) (gpos : ∀ᵐ t ∂ν, 0 ≤ g t) (vle : ∀ᵐ t ∂ν, v t ≤ 1)
    (fi : Integrable (fun t => f t ^ 2) ν) (gi : Integrable (fun t => g t ^ 2) ν)
    (pi : Integrable (fun t => f t * g t * v t) ν)
    (fm : ∫ t, f t ^ 2 ∂ν ≤ 1) (gm : ∫ t, g t ^ 2 ∂ν ≤ 1) :
    ∫ t, f t * g t * v t ∂ν ≤ 1 := by
  have point : (fun t => f t * g t * v t) ≤ᵐ[ν] fun t => (f t ^ 2 + g t ^ 2) / 2 := by
    filter_upwards [fpos, gpos, vle] with t hf hg hv
    calc f t * g t * v t ≤ f t * g t * 1 := mul_le_mul_of_nonneg_left hv (mul_nonneg hf hg)
         _ ≤ _ := by nlinarith [sq_nonneg (f t - g t)]
  have z := integral_mono_ae pi ((fi.add gi).div_const 2) point
  rw [integral_div] at z
  change (∫ t, f t * g t * v t ∂ν) ≤ (∫ t, f t ^ 2 + g t ^ 2 ∂ν) / 2 at z
  rw [integral_add fi gi] at z
  linarith

/-- A character-twisted dyadic polynomial on Re s = 1/2. -/
def poly (M : ℝ) (a : ℕ → ℂ) (χ : Char12) (t : ℝ) : ℂ :=
  ∑ n ∈ Ioc ⌊M⌋₊ ⌊2*M⌋₊, twist χ a n / (n : ℂ) ^ ((1/2 : ℂ) + Complex.I * (t : ℂ))

/-- The premise (3.7) for a unit class. K carries its implied constant. -/
def HighFrequency (L W Q K : ℝ) (v : ℕ → ℂ) : Prop :=
  ∀ (χ : Char12) (t : ℝ), W ≤ |t| → |t| ≤ Q*W^4 →
    ‖poly L v χ t‖ ≤ K * Real.sqrt L / W ^ (1/3 : ℝ)

/-- The still-needed conclusion inside the proof of Lemma 3.5(i).
P is the uniform polylogarithmic allowance; it cannot depend on the coefficients. -/
def MixedMoment (X M₁ M₂ L W Q P : ℝ) (a b v : ℕ → ℂ) : Prop :=
  ∀ (χ : Char12) (T : ℝ), Q ≤ T → T ≤ Q*W^4 →
    (∫ t in {t : ℝ | W ≤ |t| ∧ |t| ≤ T},
      ‖poly M₁ a χ t * poly M₂ b χ t * poly L v χ t‖) ≤
        P / W ^ (1/3 : ℝ) * (T/Q) * Real.sqrt X

end
end AtlasLog.LowerEdgeTrilinear
