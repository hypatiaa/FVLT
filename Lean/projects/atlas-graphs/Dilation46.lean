import Boundary45
open PrimePairSwap Boundary45 Finset
namespace Dilation46
noncomputable section
def ok (r : ℕ) := Squarefree r ∧ Nat.Coprime r (30*91*209)
instance (r : ℕ) : Decidable (ok r) := by unfold ok; infer_instance
theorem noPartner {r : ℕ} (hr : ok r) (s : ℕ) : 19*r ≠ 13*s := by
  intro h
  have h13 : 13 ∣ r := by omega
  have hcop := hr.2
  have bad := Nat.dvd_gcd h13 (show 13 ∣ 30*91*209 by decide)
  rw [hcop.gcd_eq_one] at bad
  omega
theorem shape (X r s : ℕ) (h : 19*r = 13*s) : low X r ↔ high X s := by
  rw [low_iff, high_iff]; omega

theorem sign {r : ℕ} (hr : ok r) {m : ℕ} (hm : m = 91 ∨ m = 209) :
    term chi (m*r) = term chi r := by
  have cop : Nat.Coprime m r := hr.2.symm.coprime_dvd_left (by rcases hm with rfl|rfl <;> decide)
  have h6 : Nat.Coprime m 6 := by rcases hm with rfl|rfl <;> decide
  have hv : chi.val m = 1 := by rcases hm with rfl|rfl <;> decide
  have hm1 : ArithmeticFunction.moebius m = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree (by rcases hm with rfl|rfl <;> decide +kernel : Squarefree m)]
    rcases hm with rfl|rfl <;> decide +kernel
  have hr6 : Nat.Coprime r 6 := hr.2.coprime_dvd_right (by decide)
  unfold term
  rw [ite_eq_left (h6.mul_left hr6),ite_eq_left hr6,chi.map_mul,hv,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime cop,hm1]
  norm_num

def f (r : ℕ) := if ok r then term chi r else 0
def F (n : ℕ) := ∑ r ∈ Icc 1 n, f r
def L (X : ℕ) := ∑ r ∈ Ioc (X/266) (X/209), if ok r then term chi (91*r) else 0
def H (X : ℕ) := ∑ r ∈ Ioc (X/182) (X/143), if ok r then term chi (209*r) else 0
def T (X : ℕ) := L X + H X
theorem diff {a b m : ℕ} (le : a ≤ b) (hm : m = 91 ∨ m = 209) :
    (∑ r ∈ Ioc a b, if ok r then term chi (m*r) else 0) = F b - F a := by
  have dis : Disjoint (Icc 1 a) (Ioc a b) := by
    rw [disjoint_left]; intro n u v; simp only [mem_Icc,mem_Ioc] at *; omega
  have un : Icc 1 a ∪ Ioc a b = Icc 1 b := by ext; simp; omega
  have eq (r : ℕ) : (if ok r then term chi (m*r) else 0) = f r := by
    unfold f; split <;> rename_i h
    · exact sign h hm
    · rfl
  simp_rw [eq]
  unfold F
  rw [← un,sum_union dis]; ring
theorem left (X : ℕ) : L X = F (X/209) - F (X/266) :=
  diff (by omega) (Or.inl rfl)
theorem right (X : ℕ) : H X = F (X/143) - F (X/182) :=
  diff (by omega) (Or.inr rfl)
theorem transfer (X : ℕ) : L X = H (13*X/19) := by
  rw [left,right,show 13*X/19/143 = X/209 by omega,show 13*X/19/182 = X/266 by omega]
theorem recover (n : ℕ) : F n = H (143*n) + F (11*n/14) := by
  rw [right,show 143*n/143=n by omega,show 143*n/182=11*n/14 by omega]; ring
#print axioms noPartner
#print axioms transfer
#print axioms recover
end
end Dilation46
