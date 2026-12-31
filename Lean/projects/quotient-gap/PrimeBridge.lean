import AxisDepth
import Mathlib
open ArithmeticFunction AxisDepth
noncomputable section
namespace PrimeBridge

theorem composite (a b : ℕ) (ha : 1 < a) (hb : 1 < b) : ¬ Nat.Prime (a*b) := by
  intro hp
  have e := (Nat.dvd_prime hp).mp (dvd_mul_right a b)
  have h := Nat.mul_lt_mul_of_pos_left hb (show 0 < a by omega)
  simp only [mul_one] at h
  omega

theorem blind (n a b p : ℕ) (ha : n < a) (hb : n < b)
    (ua : a < 2*n) (ub : b < 2*n) (hp : Nat.Prime p) :
    a ≠ p*b ∧ b ≠ p*a ∧ a*b ≠ p ∧ 1 ≠ p*(a*b) := by
  have h := hp.two_le
  have e : a*b ≠ p := by
    rintro rfl
    exact composite a b (by omega) (by omega) hp
  refine ⟨?_,?_,e,?_⟩
  · nlinarith
  · nlinarith
  · have : 1 < a*b := by nlinarith
    nlinarith

theorem common (m k p q : ℕ) (hm : 1 < m) (hc : ¬ Nat.Prime m)
    (hp : Nat.Prime p) (e : m*q = k*p) : ¬ Nat.Coprime m k := by
  intro cop
  have h : m ∣ k*p := ⟨q,e.symm⟩
  have d : m ∣ p := cop.dvd_of_dvd_mul_left h
  rcases (Nat.dvd_prime hp).mp d with t|t
  · omega
  · exact hc (t.symm ▸ hp)

theorem cover {ι : Type} (S : Finset ι) (m p : ι → ℕ) (tag : ι → ℕ)
    (size : ∀ i ∈ S, 1 < m i) (comp : ∀ i ∈ S, ¬ Nat.Prime (m i))
    (prime : ∀ i ∈ S, Nat.Prime (p i))
    (cop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (m i) (m j))
    (same : ∀ i ∈ S, ∀ j ∈ S, tag i = tag j → m i*p j = m j*p i) :
    (S.image tag).card = S.card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  by_contra ne
  exact common _ _ _ _ (size i hi) (comp i hi) (prime i hi)
    (same i hi j hj eq) (cop i hi j hj ne)

def productMask (n t : ℕ) : ℂ :=
  1 + if 3*n^2 < 2*t ∧ 2*t ≤ 4*n^2 then 1 else 0

def corr (V : Finset ℕ) (t : ℕ) : ℂ :=
  ∑ a ∈ V, ∑ b ∈ V, if a*b = t then (moebius a : ℂ)*(moebius b : ℂ) else 0

theorem vanish (V : Finset ℕ) (h : ∀ a ∈ V, 1 < a) (p : ℕ) (hp : Nat.Prime p) :
    corr V p = 0 := by
  unfold corr
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have ne : a*b ≠ p := by
    rintro rfl
    exact composite a b (h a ha) (h b hb) hp
  simp [ne]

theorem recoverMass (V T : Finset ℕ) (n : ℕ)
    (ht : ∀ a ∈ V, ∀ b ∈ V, a*b ∈ T) :
    (∑ t ∈ T, corr V t * productMask n t) = AxisDepth.mass V n := by
  simp only [corr, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold AxisDepth.mass
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp [ite_mul, ht a ha b hb, productMask, strip, mul_assoc]

def row (V T : Finset ℕ) (n : ℕ) (owner : ℕ → ℕ) (r : ℕ) : ℂ :=
  ∑ t ∈ T, if owner t = r then corr V t * productMask n t else 0

theorem assemble (V T : Finset ℕ) (n : ℕ) (owner : ℕ → ℕ)
    (ht : ∀ a ∈ V, ∀ b ∈ V, a*b ∈ T) :
    (∑ r ∈ T.image owner, row V T n owner r) = AxisDepth.mass V n := by
  rw [← recoverMass V T n ht]
  unfold row
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t h => ?_
  simp [Finset.mem_image_of_mem owner h]

theorem parity (L : ℕ → ℤ) (mult : ∀ x y, L (x*y) = L x*L y)
    (pr : ∀ p, Nat.Prime p → L p = -1)
    (a b r p : ℕ) (hp : Nat.Prime p) (he : a*b = r*p)
    (ha : (moebius a : ℤ) = L a) (hb : (moebius b : ℤ) = L b) :
    (moebius a : ℤ)*(moebius b : ℤ) = -L r := by
  rw [ha,hb,← mult,he,mult,pr p hp,mul_neg_one]

theorem actual (a b r p : ℕ) (hp : Nat.Prime p) (he : a*b = r*p)
    (ha : Squarefree a) (hb : Squarefree b) :
    moebius a * moebius b = -liouville r := by
  apply parity liouville liouville_apply_mul _ a b r p hp he
  · rw [moebius_apply_of_squarefree ha, liouville_apply ha.ne_zero]
  · rw [moebius_apply_of_squarefree hb, liouville_apply hb.ne_zero]
  · intro q hq
    rw [liouville_apply hq.ne_zero, cardFactors_apply_prime hq, pow_one]

theorem padded (V T R : Finset ℕ) (n : ℕ) (owner : ℕ → ℕ)
    (ht : ∀ a ∈ V, ∀ b ∈ V, a*b ∈ T) (hr : T.image owner ⊆ R) :
    (∑ r ∈ R, row V T n owner r) = AxisDepth.mass V n := by
  rw [← assemble V T n owner ht]
  symm
  apply Finset.sum_subset hr
  intro r _ h
  unfold row
  apply Finset.sum_eq_zero
  intro t hT
  have ne : owner t ≠ r := by
    intro e
    exact h (Finset.mem_image.mpr ⟨t,hT,e⟩)
  simp [ne]

theorem sufficient (V T R : Finset ℕ) (n : ℕ) (owner : ℕ → ℕ)
    (ht : ∀ a ∈ V, ∀ b ∈ V, a*b ∈ T)
    (hr : T.image owner ⊆ R)
    (model : ℕ → ℂ) (C D : ℝ)
    (main : ‖∑ r ∈ R, model r‖ ≤ C*n)
    (err : (∑ r ∈ R, ‖row V T n owner r - model r‖) ≤ D*n) :
    ‖AxisDepth.mass V n‖ ≤ (C+D)*n := by
  rw [← padded V T R n owner ht hr, add_mul]
  have e := (norm_sum_le R (fun r => row V T n owner r - model r)).trans err
  rw [Finset.sum_sub_distrib] at e
  have ins := (norm_add_le _ _).trans (add_le_add main e)
  rwa [add_sub_cancel] at ins

end PrimeBridge
#print axioms PrimeBridge.actual
#print axioms PrimeBridge.padded
#print axioms PrimeBridge.assemble
#print axioms PrimeBridge.parity
#print axioms PrimeBridge.sufficient
#print axioms PrimeBridge.composite
#print axioms PrimeBridge.blind
#print axioms PrimeBridge.common
#print axioms PrimeBridge.cover
#print axioms PrimeBridge.vanish
#print axioms PrimeBridge.recoverMass
