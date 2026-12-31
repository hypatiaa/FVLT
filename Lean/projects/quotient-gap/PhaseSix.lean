import TickTriple
open Finset ComplexConjugate
noncomputable section
namespace PhaseSix

def pen (s : ℝ) : ℂ := ⟨Real.cos (Real.pi*s), Real.sin (Real.pi*s)⟩

theorem reverse (s : ℝ) : pen (-s) = conj (pen s) := by
  apply Complex.ext <;> simp [pen]

theorem half (s : ℝ) : pen (s+1) = -pen s := by
  apply Complex.ext <;> simp [pen,mul_add,Real.cos_add_pi,Real.sin_add_pi]

theorem difference (z : ℂ) : (z^2).re = z.re^2-z.im^2 ∧
    (z^2).im = 2*z.re*z.im := by
  simp only [pow_two,Complex.mul_re,Complex.mul_im]
  constructor <;> first | trivial | ring

theorem mirror (z : ℂ) : ((conj z)^2).re = (z^2).re ∧
    ((conj z)^2).im = -(z^2).im ∧ (-z)^2 = z^2 := by
  simp [← map_pow]

theorem lag (s t : ℝ) :
    (pen s).re*(pen t).im - (pen s).im*(pen t).re =
    Real.sin (Real.pi*(t-s)) := by
  simp only [pen,mul_sub,Real.sin_sub]
  ring

theorem cycle (Q : ℕ) (z : ℂ) (hz : z^Q = 1) (hn : z ≠ 1) :
    ∑ m ∈ range Q, z^m = 0 := by
  have h := geom_sum_mul z Q
  rw [hz,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)

variable {ι : Type} (S : Finset ι) (Q : ℕ) (c z : ι → ℂ)
def line (S : Finset ι) (c z : ι → ℂ) (m : ℕ) := ∑ i ∈ S, c i * z i ^ m

theorem expandPair (b v : ι → ℂ) :
    ∑ m ∈ range Q, line S c z m * line S b v m =
    ∑ i ∈ S, ∑ j ∈ S, (c i * b j) * ∑ m ∈ range Q, (z i * v j)^m := by
  unfold line
  simp only [sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  rw [mul_pow]
  ring

theorem vanish (hz : ∀ i ∈ S, z i ^ Q = 1)
    (ha : ∀ i ∈ S, ∀ j ∈ S, z i * z j ≠ 1) :
    ∑ m ∈ range Q, (line S c z m)^2 = 0 := by
  simp only [pow_two]
  rw [expandPair]
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  rw [cycle Q _ (by rw [mul_pow,hz i hi,hz j hj,one_mul]) (ha i hi j hj),mul_zero]

theorem cross (b : ι → ℂ) (hz : ∀ i ∈ S, z i ^ Q = 1)
    (hd : ∀ i ∈ S, ∀ j ∈ S, z i * conj (z j) = 1 ↔ i = j) :
    ∑ m ∈ range Q, line S c z m * conj (line S b z m) =
      (Q : ℂ) * ∑ i ∈ S, c i * conj (b i) := by
  have h (m : ℕ) : conj (line S b z m) =
      line S (fun i => conj (b i)) (fun i => conj (z i)) m := by
    simp [line,map_sum]
  simp_rw [h]
  rw [expandPair,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi]
  · rw [(hd i hi i hi).mpr rfl]
    simp [mul_comm]
  · intro j hj hji
    rw [cycle Q _ (by rw [mul_pow,hz i hi,← map_pow,hz j hj,map_one,one_mul])
      (fun e => hji ((hd i hi j hj).mp e).symm),mul_zero]

theorem sweep (l : ℕ) (hz : ∀ i ∈ S, z i ^ Q = 1)
    (hd : ∀ i ∈ S, ∀ j ∈ S, z i * conj (z j) = 1 ↔ i = j)
    (hc : ∀ i ∈ S, c i * conj (c i) = 1) :
    ∑ m ∈ range Q, line S c z m * conj (line S c z (m+l)) =
      (Q : ℂ) * ∑ i ∈ S, conj (z i)^l := by
  have h (m : ℕ) : line S c z (m+l) = line S (fun i => c i * z i^l) z m := by
    unfold line
    apply sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  simp_rw [h]
  rw [cross S Q c z _ hz hd]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [map_mul,map_pow,← mul_assoc,hc i hi,one_mul]

theorem energy (hz : ∀ i ∈ S, z i ^ Q = 1)
    (hd : ∀ i ∈ S, ∀ j ∈ S, z i * conj (z j) = 1 ↔ i = j) :
    ∑ m ∈ range Q, line S c z m * conj (line S c z m) =
      (Q : ℂ) * ∑ i ∈ S, c i * conj (c i) := by
  exact cross S Q c z c hz hd

theorem balance (f : ℕ → ℂ) (D : ℝ)
    (h : ∑ m ∈ range Q, (f m)^2 = 0)
    (e : ∑ m ∈ range Q, f m * conj (f m) = (D : ℂ)) :
    (∑ m ∈ range Q, (f m).re^2) = D/2 ∧
    (∑ m ∈ range Q, (f m).im^2) = D/2 ∧
    (∑ m ∈ range Q, (f m).re*(f m).im) = 0 := by
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  have d := congrArg Complex.re e
  simp only [Complex.re_sum,Complex.im_sum,Complex.zero_re,Complex.zero_im,
    Complex.ofReal_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add,
    pow_two,Complex.mul_im,sum_add_distrib,sum_sub_distrib] at a b d ⊢
  have eq : (∑ m ∈ range Q, (f m).im*(f m).re) = ∑ m ∈ range Q, (f m).re*(f m).im :=
    sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · linarith
  constructor <;> linarith

theorem center (T : Finset ι) (w x y : ι → ℝ) (u : ℝ)
    (h : ∑ i ∈ T, (x i)^2 = ∑ i ∈ T, (y i)^2) :
    ∑ i ∈ T, w i*((x i)^2-(y i)^2) =
    ∑ i ∈ T, (w i-u)*((x i)^2-(y i)^2) := by
  simp only [sub_mul,sum_sub_distrib,← mul_sum,h,sub_self,mul_zero,sub_zero]

open ArithmeticFunction

def monomial (d : ℕ) (w : ℂ) : ℂ :=
  ∏ p ∈ d.factorization.support, w ^ d.factorization p

theorem specialize (d : ℕ) (w : ℂ) : monomial d w = w ^ cardFactors d := by
  rw [cardFactors_eq_sum_factorization]
  unfold monomial
  simp only [Finsupp.sum, Finset.prod_pow_eq_pow_sum]

theorem height (d : ℕ) : deriv (monomial d) (1 : ℂ) = (cardFactors d : ℂ) := by
  rw [show monomial d = fun w => w ^ cardFactors d from funext (specialize d)]
  simp

theorem parity {d : ℕ} (hd : d ≠ 0) :
    monomial d (-1) = (liouville d : ℂ) := by
  rw [specialize, liouville_apply hd]
  push_cast
  rfl

theorem squarefree {d : ℕ} (hd : Squarefree d) :
    monomial d (-1) = (moebius d : ℂ) := by
  rw [parity hd.ne_zero, moebius_apply_of_squarefree hd, liouville_apply hd.ne_zero]

theorem step {d p : ℕ} (hd : d ≠ 0) (hp : p.Prime) :
    cardFactors (d*p) = cardFactors d + 1 := by
  rw [cardFactors_mul hd hp.ne_zero, cardFactors_apply_prime hp]

def thirdRoot (k : ℕ) : ℤ × ℤ :=
  if k%3 = 0 then (1,0) else if k%3 = 1 then (0,1) else (-1,-1)

def collapsed (i j k : ℕ) : Bool :=
  decide (thirdRoot i + thirdRoot (j+1) + thirdRoot (k+2) = (0,0))

def cube : List (ℕ × ℕ × ℕ) :=
  (List.range 3).flatMap fun i => (List.range 3).flatMap fun j =>
    (List.range 3).map fun k => (i,j,k)

theorem origin :
    ((cube.filter fun (i,j,k) => collapsed i j k).map
      fun (i,j,k) => (2^i*3^j*5^k, i+j+k)) =
      [(1,0),(75,3),(30,3),(18,3),(20,3),(900,6)] := by
  decide

end PhaseSix
#print axioms PhaseSix.reverse
#print axioms PhaseSix.half
#print axioms PhaseSix.difference
#print axioms PhaseSix.mirror
#print axioms PhaseSix.lag
#print axioms PhaseSix.cycle
#print axioms PhaseSix.expandPair
#print axioms PhaseSix.vanish
#print axioms PhaseSix.cross
#print axioms PhaseSix.sweep
#print axioms PhaseSix.energy
#print axioms PhaseSix.balance
#print axioms PhaseSix.center
#print axioms PhaseSix.specialize
#print axioms PhaseSix.height
#print axioms PhaseSix.parity
#print axioms PhaseSix.squarefree
#print axioms PhaseSix.step
#print axioms PhaseSix.origin
