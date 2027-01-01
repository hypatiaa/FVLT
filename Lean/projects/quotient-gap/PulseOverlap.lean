import PulseStrip
namespace Pulse
open Finset GramLift
noncomputable section

theorem overlapGeometry {n x : ℕ} (hn : 100 ≤ n)
    (hx : 125*n ≤ 100*x ∧ 100*x ≤ 130*n ∨ 144*n ≤ 100*x ∧ 100*x ≤ 150*n) :
    let m := 11*n/10
    m < x ∧ x^2 ≤ 2*m^2 ∧ n < x ∧ x^2 ≤ 3*n^2 ∧
      (100*x ≤ 130*n → x^2 ≤ 2*n^2) ∧ (144*n ≤ 100*x → 2*n^2 < x^2) := by
  dsimp
  have u : 109*n ≤ 100*(11*n/10) := by omega
  have v : 100*x ≤ 150*n := by omega
  refine ⟨by omega, ?_,by omega,?_,?_,?_⟩
  · nlinarith [Nat.pow_le_pow_left u 2,Nat.pow_le_pow_left v 2]
  · nlinarith [Nat.pow_le_pow_left v 2]
  · intro h; nlinarith [Nat.pow_le_pow_left h 2]
  · intro h; nlinarith [Nat.pow_le_pow_left h 2]

theorem sharedProbe {a b c l r t : ℝ}
    (al : |a-l| ≤ t) (cl : |c-l| ≤ t) (br : |b-r| ≤ t) (cr : |c-r| ≤ t) :
    |a-b| ≤ 4*t := by
  rw [abs_le] at *
  constructor <;> linarith

def coarse (A B C a b : ℝ) := A*a^2+B*a*b+C*b^2

theorem lock {A B C a b t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (total : A+B+C=1) (d : |a-b| ≤ 4*t) (q : coarse A B C a b ≤ t^2) :
    |a| ≤ 6*t ∧ |b| ≤ 6*t := by
  have e : (a-b)^2 ≤ 16*t^2 := by
    have l := pow_le_pow_left₀ (abs_nonneg (a-b)) d 2
    rw [sq_abs] at l
    linarith
  have h : a^2+b^2 ≤ 36*t^2 := by
    have a1 : a^2+b^2 ≤ 4*a^2+2*(a-b)^2 := by nlinarith [sq_nonneg (2*a-b)]
    have b1 : a^2+b^2 ≤ 4*(a*b)+2*(a-b)^2 := by nlinarith [sq_nonneg a,sq_nonneg b]
    have c1 : a^2+b^2 ≤ 4*b^2+2*(a-b)^2 := by nlinarith [sq_nonneg (2*b-a)]
    unfold coarse at q
    linarith [mul_le_mul_of_nonneg_left a1 ha,mul_le_mul_of_nonneg_left b1 hb,
      mul_le_mul_of_nonneg_left c1 hc,congrArg (fun z => z*(a^2+b^2)) total,
      congrArg (fun z => z*(a-b)^2) total]
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [abs_nonneg (a-b),sq_nonneg a,sq_nonneg b]

theorem bandControl {A B C a b c l r t x y w : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (total : A+B+C=1)
    (al : |a-l| ≤ t) (cl : |c-l| ≤ t) (br : |b-r| ≤ t) (cr : |c-r| ≤ t)
    (q : coarse A B C a b ≤ t^2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : |w - (x*a + y*b)| ≤ t) :
    |w| ≤ (1+6*(x+y))*t := by
  obtain ⟨u,v⟩ := lock ha hb hc total (sharedProbe al cl br cr) q
  have ch := abs_add_le (x*a) (y*b)
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy] at ch
  have h := abs_add_le (w-(x*a+y*b)) (x*a+y*b)
  rw [sub_add_cancel] at h
  linarith [mul_le_mul_of_nonneg_left u hx,mul_le_mul_of_nonneg_left v hy]
end
#print axioms overlapGeometry
#print axioms sharedProbe
#print axioms lock
#print axioms bandControl
end Pulse
