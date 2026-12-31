import Mathlib
open ArithmeticFunction
open scoped ComplexConjugate
noncomputable section
namespace PrimeLanes

def level (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (q : ℕ) :=
  ∑ i ∈ S, ∑ j ∈ S, if i % q = j % q then w i j else 0

def splitCost (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (q p : ℕ) :=
  ∑ i ∈ S, ∑ j ∈ S, if i % q = j % q ∧ i % (q*p) ≠ j % (q*p) then w i j else 0

theorem split_eq (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (q p : ℕ) :
    splitCost S w q p = level S w q - level S w (q*p) := by
  unfold splitCost level
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i % (q*p) = j % (q*p)
  · have e := congrArg (fun n => n % q) h
    simp only [Nat.mod_mod_of_dvd _ (dvd_mul_right q p)] at e
    simp [h,e]
  · simp [h]

theorem order_independent (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (q p r : ℕ) :
    splitCost S w q p + splitCost S w (q*p) r =
    splitCost S w q r + splitCost S w (q*r) p := by
  simp only [split_eq, show q*p*r = q*r*p by ring]
  ring

def cross (z : ℕ → ℂ) (i j : ℕ) := (z i * conj (z j)).re
def cell (S : Finset ℕ) (z : ℕ → ℂ) (q r : ℕ) :=
  ∑ i ∈ S, if i % q = r then z i else 0

theorem squares (S : Finset ℕ) (z : ℕ → ℂ) (q : ℕ) (hq : 0 < q) :
    level S (cross z) q = ∑ r ∈ Finset.range q, ‖cell S z q r‖^2 := by
  have e (r : ℕ) : ‖cell S z q r‖^2 =
      ∑ d ∈ S, if d % q = r then (z d * conj (cell S z q r)).re else 0 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj]
    unfold cell
    rw [Finset.sum_mul,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro d _
    split <;> simp
  simp_rw [e]
  rw [Finset.sum_comm]
  unfold level
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_eq_single_of_mem (d % q) (Finset.mem_range.mpr (Nat.mod_lt _ hq))]
  · rw [ite_eq_left rfl,cell,map_sum,Finset.mul_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro u _
    unfold cross
    by_cases h : d % q = u % q
    · simp [h]
    · simp [h,Ne.symm h]
  · intro r _ ne
    simp [Ne.symm ne]

def sites : Finset ℕ := {23,29,35}
theorem support : (Finset.Ioc 18 36).filter (fun n : ℕ => n % 6 = 5) = sites := by
  decide
def term (d : ℕ) : ℝ := (moebius d : ℝ) / d
def weight (i j : ℕ) := term i * term j

theorem values : term 23 = -1/23 ∧ term 29 = -1/29 ∧ term 35 = 1/35 := by
  have m : moebius 35 = 1 := by
    rw [show (35:ℕ) = 5*7 by decide, isMultiplicative_moebius.map_mul_of_coprime (by decide),
      moebius_apply_prime (by norm_num : Nat.Prime 5), moebius_apply_prime (by norm_num : Nat.Prime 7)]
    norm_num
  unfold term
  rw [m,moebius_apply_prime (by norm_num : Nat.Prime 23),moebius_apply_prime (by norm_num : Nat.Prime 29)]
  norm_num

theorem witness :
    splitCost sites weight 6 2 = 24/23345 ∧
    splitCost sites weight 6 3 = -34/23345 ∧
    splitCost sites weight 6 5 = -34/23345 ∧
    splitCost sites weight 6 7 = -34/23345 := by
  obtain ⟨a,b,c⟩ := values
  norm_num [splitCost,sites,weight,a,b,c,Finset.sum_insert,Finset.sum_singleton]
#print axioms squares
#print axioms order_independent
#print axioms witness
#print axioms support
end PrimeLanes

namespace PrimeLanes
noncomputable section
def walk (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (q : ℕ) : List ℕ → ℝ
  | [] => 0
  | p :: ps => splitCost S w q p + walk S w (q*p) ps

theorem telescope (S : Finset ℕ) (w : ℕ → ℕ → ℝ) (ps : List ℕ) (q : ℕ) :
    walk S w q ps = level S w q - level S w (q * ps.prod) := by
  induction ps generalizing q with
  | nil => simp [walk]
  | cons p ps ih =>
    rw [walk,split_eq,ih,List.prod_cons,mul_assoc]
    ring

theorem binary_catches_up :
    splitCost sites weight 12 2 = -58/23345 ∧
    walk sites weight 6 [2,2] = splitCost sites weight 6 3 := by
  have h : splitCost sites weight 12 2 = -58/23345 := by
    obtain ⟨a,b,c⟩ := values
    norm_num [splitCost,sites,weight,a,b,c,Finset.sum_insert,Finset.sum_singleton]
  exact ⟨h, by norm_num [walk, witness.1, witness.2.1, h]⟩
#print axioms telescope
#print axioms binary_catches_up
end
end PrimeLanes
