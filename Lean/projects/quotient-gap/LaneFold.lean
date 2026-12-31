import LaneScale
open ArithmeticFunction TypeTwo PartnerBand
open scoped ComplexConjugate
noncomputable section
namespace LaneFold

def q (j : ℕ) := 6*2^j
def together (j d e : ℕ) : Prop := d % q j = e % q j
instance (j d e : ℕ) : Decidable (together j d e) := by unfold together; infer_instance
def leaves (j d e : ℕ) := together j d e ∧ ¬ together (j+1) d e
instance (j d e : ℕ) : Decidable (leaves j d e) := by unfold leaves; infer_instance

theorem nested {i j d e : ℕ} (h : i ≤ j) (s : together j d e) : together i d e := by
  have dv : q i ∣ q j := Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 h)
  unfold together at *
  rw [← Nat.mod_mod_of_dvd d dv, s, Nat.mod_mod_of_dvd e dv]

theorem unique {i j d e : ℕ} (a : leaves i d e) (b : leaves j d e) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim (a.2 (nested l b.1))
  · exact l
  · exact False.elim (b.2 (nested l a.1))

def cross (z : ℕ → ℂ) (d e : ℕ) := (z d * conj (z e)).re

def level (S : Finset ℕ) (z : ℕ → ℂ) (j : ℕ) :=
  ∑ d ∈ S, ∑ e ∈ S, if together j d e then cross z d e else 0

def splitCost (S : Finset ℕ) (z : ℕ → ℂ) (j : ℕ) :=
  ∑ d ∈ S, ∑ e ∈ S, if leaves j d e then cross z d e else 0

theorem step (S : Finset ℕ) (z : ℕ → ℂ) (j : ℕ) :
    level S z j = level S z (j+1) + splitCost S z j := by
  unfold level splitCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases s : together (j+1) d e
  · simp [leaves,s,nested (Nat.le_succ j) s]
  · simp [leaves,s]

theorem telescope (S : Finset ℕ) (z : ℕ → ℂ) (J : ℕ) :
    level S z 0 = level S z J + ∑ j ∈ Finset.range J, splitCost S z j := by
  induction J with
  | zero => simp
  | succ j ih => rw [ih,step S z j,Finset.sum_range_succ]; ring

theorem diagonal (S : Finset ℕ) (z : ℕ → ℂ) (J : ℕ)
    (h : ∀ d ∈ S, d < q J) : level S z J = ∑ d ∈ S, ‖z d‖^2 := by
  unfold level
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_eq_single_of_mem d hd]
  · rw [ite_eq_left (show together J d d from rfl),cross,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  · intro e he ne
    simp [together,Nat.mod_eq_of_lt (h d hd),Nat.mod_eq_of_lt (h e he),Ne.symm ne]

def signal (r : ℕ) (t : ℝ) (d : ℕ) :=
  (moebius d : ℂ) * (mark r d : ℂ) * Complex.exp (↑(-t * Real.log d) * Complex.I) / d

theorem start (a b r : ℕ) (t : ℝ) :
    level (Finset.Ioc a b) (signal r t) 0 = ‖lane r t a b‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _)]
  rw [← Complex.mul_conj]
  unfold lane level
  rw [map_sum,Finset.sum_mul,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : together 0 d e
  · rw [ite_eq_left h]; rfl
  rw [ite_eq_right h]
  change 0 = cross (signal r t) d e
  have ne : d%6 ≠ e%6 := h
  by_cases x : d%6 = r
  · have y : e%6 ≠ r := fun y => ne (x.trans y.symm)
    simp [cross,signal,mark,y]
  · simp [cross,signal,mark,x]

theorem identity (a b r J : ℕ) (t : ℝ) (big : b < q J) :
    ‖lane r t a b‖^2 = (∑ d ∈ Finset.Ioc a b, ‖signal r t d‖^2) +
      ∑ j ∈ Finset.range J, splitCost (Finset.Ioc a b) (signal r t) j := by
  rw [← start,telescope _ _ J,diagonal _ _ J (fun d hd => lt_of_le_of_lt (Finset.mem_Ioc.mp hd).2 big)]

theorem singleton (a j : ℕ) (z : ℕ → ℂ) :
    splitCost (Finset.Ioc a (a+1)) z j = 0 := by
  have e : Finset.Ioc a (a+1) = {a+1} := by ext; simp
  simp [e,splitCost,leaves,together]

theorem adjacentSix (a : ℕ) (h : a%6 = 1) :
    splitCost (Finset.Ioc (a-1) (a+6)) (signal 1 0) 0 =
      2*(moebius a:ℝ)*moebius (a+6)/((a:ℝ)*(a+6)) := by
  have h1 : a%12 ≠ (a+6)%12 := by omega
  have zero (d : ℕ) (hd : d ∈ Finset.Ioc (a-1) (a+6)) (ne : d ∉ ({a,a+6} : Finset ℕ)) :
      signal 1 0 d = 0 := by
    simp only [Finset.mem_Ioc,Finset.mem_insert,Finset.mem_singleton] at *
    have hn : d%6 ≠ 1 := by omega
    simp [signal,mark,hn]
  have sub : ({a,a+6} : Finset ℕ) ⊆ Finset.Ioc (a-1) (a+6) := by
    intro d hd
    simp only [Finset.mem_Ioc,Finset.mem_insert,Finset.mem_singleton] at *
    omega
  suffices eq : splitCost (Finset.Ioc (a-1) (a+6)) (signal 1 0) 0 =
      splitCost {a,a+6} (signal 1 0) 0 by
    have h2 : (a+6)%6 = 1 := by omega
    rw [eq]
    simp [splitCost,leaves,together,q,h,h2,h1,Ne.symm h1,cross,signal,mark]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  unfold splitCost
  symm
  rw [← Finset.sum_subset sub (s₂ := Finset.Ioc (a-1) (a+6))
    (f := fun d => ∑ e ∈ Finset.Ioc (a-1) (a+6), if leaves 0 d e then cross (signal 1 0) d e else 0)
    (by intro d hd ne; simp [cross,zero d hd ne])]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_subset sub
  intro e he ne
  simp [cross,zero e he ne]

theorem reinforce : splitCost (Finset.Ioc 30 37) (signal 1 0) 0 = 2/1147 := by
  have e := adjacentSix 31 (by decide)
  rw [moebius_apply_prime (by decide : Nat.Prime 31),
    moebius_apply_prime (by decide : Nat.Prime (31+6))] at e
  norm_num at e
  exact e

theorem oppose : splitCost (Finset.Ioc 78 85) (signal 1 0) 0 = -(2/6715) := by
  have e := adjacentSix 79 (by decide)
  rw [moebius_apply_prime (by decide : Nat.Prime 79),show 79+6 = 5*17 by decide,
    isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 5 17),
    moebius_apply_prime (by decide : Nat.Prime 5),moebius_apply_prime (by decide : Nat.Prime 17)] at e
  norm_num at e
  exact e

theorem criterion (U N J : ℕ) (t V : ℝ) (v : 0 ≤ V) (big : N < q J) :
    Source U N t V ↔ ∀ a b : ℕ, U ≤ a → b ≤ N → a < b → b ≤ 2*a →
      ∀ r : ℕ, r = 1 ∨ r = 5 →
      (∑ j ∈ Finset.range J, splitCost (Finset.Ioc a b) (signal r t) j) ≤
        V^2 - ∑ d ∈ Finset.Ioc a b, ‖signal r t d‖^2 := by
  constructor
  · intro src a b ha hb hab cap r hr
    have l := pow_le_pow_left₀ (norm_nonneg _) (src a b ha hb hab cap r hr) 2
    rw [identity a b r J t (hb.trans_lt big)] at l
    linarith
  · intro h a b ha hb hab cap r hr
    have l := h a b ha hb hab cap r hr
    have e := identity a b r J t (hb.trans_lt big)
    nlinarith

end LaneFold
#print axioms LaneFold.criterion
#print axioms LaneFold.reinforce
#print axioms LaneFold.oppose
#print axioms LaneFold.adjacentSix
#print axioms LaneFold.nested
#print axioms LaneFold.unique
#print axioms LaneFold.step
#print axioms LaneFold.telescope
#print axioms LaneFold.diagonal
#print axioms LaneFold.start
#print axioms LaneFold.identity
#print axioms LaneFold.singleton
