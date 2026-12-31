import PrimeFold
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
open ArithmeticFunction Finset
open scoped ArithmeticFunction zeta Moebius
noncomputable section
namespace GrowthPen

def mass : ArithmeticFunction ℝ :=
  ⟨fun d => (moebius d : ℝ) * Real.log d, by simp⟩

theorem divisorSum : mass * (ζ : ArithmeticFunction ℝ) = -vonMangoldt := by
  ext n
  rw [coe_mul_zeta_apply]
  exact sum_moebius_mul_log_eq

theorem invert : mass = -(vonMangoldt * (moebius : ArithmeticFunction ℝ)) := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f * (moebius : ArithmeticFunction ℝ)) divisorSum
  change (mass * (ζ : ArithmeticFunction ℝ)) * (moebius : ArithmeticFunction ℝ) = (-vonMangoldt) * (moebius : ArithmeticFunction ℝ) at h
  rw [mul_assoc, coe_zeta_mul_coe_moebius, mul_one] at h
  rw [h]
  ext n
  simp only [ArithmeticFunction.neg_apply, ArithmeticFunction.mul_apply, neg_mul, sum_neg_distrib]

theorem growth (a : ℕ) :
    (moebius a : ℝ) * Real.log a =
    -(∑ t ∈ a.divisorsAntidiagonal, vonMangoldt t.1 * (moebius t.2 : ℝ)) := by
  change mass a = _
  rw [invert,ArithmeticFunction.neg_apply,ArithmeticFunction.mul_apply]
  rfl

theorem site (a : ℕ) (ha : 1 < a) :
    (moebius a : ℝ) =
    ∑ t ∈ a.divisorsAntidiagonal, -(vonMangoldt t.1 * (moebius t.2 : ℝ)) / Real.log a := by
  have h := Real.log_pos (show (1 : ℝ) < a by exact_mod_cast ha)
  rw [← sum_div, sum_neg_distrib, eq_div_iff h.ne']
  exact growth a

def pen (J : ℕ → ℤ) (s : ℝ) (a : ℕ) := PhaseSix.pen (s * J a)
def signal (V : Finset ℕ) (F : ℕ → ℂ) := ∑ a ∈ V, (moebius a : ℂ) * F a
def rows (V : Finset ℕ) (F : ℕ → ℂ) :=
  ∑ a ∈ V, ∑ t ∈ a.divisorsAntidiagonal,
    ((-(vonMangoldt t.1 * (moebius t.2 : ℝ)) / Real.log a : ℝ) : ℂ) * F a

theorem lift (V : Finset ℕ) (h : ∀ a ∈ V, 1 < a) (F : ℕ → ℂ) :
    signal V F = rows V F := by
  unfold signal rows
  apply sum_congr rfl
  intro a ha
  rw [← sum_mul, ← Complex.ofReal_sum, ← site a (h a ha)]
  simp

theorem transform (V : Finset ℕ) (h : ∀ a ∈ V, 1 < a)
    (J : ℕ → ℤ) (s : ℝ) : signal V (pen J s) = rows V (pen J s) := by
  exact lift V h _

theorem weighted (V : Finset ℕ) (h : ∀ a ∈ V, 1 < a)
    (J : ℕ → ℤ) (K : Finset ℕ) (s w : ℕ → ℝ) :
    ∑ k ∈ K, w k * ((signal V (pen J (s k)))^2).re =
    ∑ k ∈ K, w k * ((rows V (pen J (s k)))^2).re := by
  simp_rw [transform V h J]

theorem phaseGap (F : ℕ → ℂ) (d p : ℕ) (hp : p.Prime) (hd : ¬ p ∣ d) :
    (moebius d : ℂ)*F d + (moebius (d*p) : ℂ)*F (d*p) =
    (moebius d : ℂ)*(F d-F (d*p)) := by
  rw [PrimeFold.flip d p hp hd]
  push_cast
  ring

theorem rowFloor (U : Finset ℕ) (r : ℕ → ℝ) (h : 1 ∈ U) :
    (r 1)^2 ≤ ∑ d ∈ U, (r d)^2 := by
  exact single_le_sum (f := fun d => (r d)^2) (fun i _ => sq_nonneg _) h

theorem pressure (P R K : ℝ) : |P + R| ≤ K ↔ -P-K ≤ R ∧ R ≤ -P+K := by
  rw [abs_le]
  constructor <;> intro h <;> constructor <;> linarith
variable {ι : Type}
def form (S : Finset ι) (K : ι → ι → ℝ) (u v : ι → ℝ) :=
  ∑ a ∈ S, u a * ∑ b ∈ S, K a b * v b

theorem swap (S : Finset ι) (K : ι → ι → ℝ) (sym : ∀ a b, K a b = K b a)
    (u v : ι → ℝ) : form S K u v = form S K v u := by
  unfold form
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [sym a b]
  ring

theorem telescope (S : Finset ι) (K : ι → ι → ℝ) (sym : ∀ a b, K a b = K b a)
    (u v : ι → ℝ) :
    form S K u u - form S K v v = form S K (u+v) (u-v) := by
  have e := swap S K sym v u
  unfold form at *
  simp only [Pi.add_apply,Pi.sub_apply,mul_sub,sum_sub_distrib,add_mul,sum_add_distrib]
  linarith

theorem transfer (S : Finset ι) (K : ι → ι → ℝ) (sym : ∀ a b, K a b = K b a)
    (u v : ι → ℝ) (E : ℝ)
    (h : ∀ a ∈ S, |∑ b ∈ S, K a b * (u-v) b| ≤ E) :
    |form S K u u - form S K v v| ≤ (∑ a ∈ S, |(u+v) a|)*E := by
  rw [telescope S K sym,form,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro a ha
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h a ha) (abs_nonneg _)

theorem block (S : Finset ι) (K : ι → ι → ℝ) (u : ι → ℝ) (D : Finset ℕ)
    (A : ℕ → ι → ℝ) (h : ∀ i ∈ S, u i = ∑ d ∈ D, A d i) :
    form S K u u = ∑ d ∈ D, ∑ e ∈ D, form S K (A d) (A e) := by
  unfold form
  rw [sum_congr rfl (fun i hi => congrArg (fun z => z * ∑ b ∈ S, K i b * u b) (h i hi))]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm (s := D)]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,sum_comm (s := D)]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [h j hj,mul_sum]

theorem geometricSign (D L U : ℝ)
    (d : 0.53589 ≤ D) (l : 0.23862 ≤ L) (u : 0.12721 ≤ U)
    (d' : D ≤ 0.53591) (u' : U ≤ 0.12724) :
    0.055 < (L-U)/2 ∧ 0.004 < (L+U)/2-D/3 ∧ 0.77 < D+L := by
  constructor
  · linarith
  constructor <;> linarith
end GrowthPen
#print axioms GrowthPen.divisorSum
#print axioms GrowthPen.invert
#print axioms GrowthPen.growth
#print axioms GrowthPen.site
#print axioms GrowthPen.lift
#print axioms GrowthPen.transform
#print axioms GrowthPen.weighted
#print axioms GrowthPen.phaseGap
#print axioms GrowthPen.rowFloor
#print axioms GrowthPen.pressure
#print axioms GrowthPen.swap
#print axioms GrowthPen.telescope
#print axioms GrowthPen.transfer
#print axioms GrowthPen.block
#print axioms GrowthPen.geometricSign
