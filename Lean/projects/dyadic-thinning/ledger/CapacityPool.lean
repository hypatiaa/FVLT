import StopRule
open Finset
namespace StopRule
def pool (l u : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ (Icc 43 (Nat.sqrt u) ×ˢ Icc 1 u)).filter fun z =>
    z.2.1.Prime ∧ z.2.2.Coprime 6 ∧ z.2.1 ≤ z.2.2 ∧
    l / (z.1*z.2.1) < z.2.2 ∧ z.2.2 ≤ u / (z.1*z.2.1)
theorem enumerated (l u : ℕ) (A : Finset ℕ) (z : ℕ × ℕ × ℕ)
    (hz : candidate l u A z) : z ∈ pool l u A := by
  rcases z with ⟨a,p,q⟩
  change a ∈ A ∧ 43 ≤ p ∧ p.Prime ∧ p ≤ q ∧ q.Coprime 6 ∧
    l < a*(p*q) ∧ a*(p*q) ≤ u at hz
  obtain ⟨ha,hp,pr,pq,co,lo,hi⟩ := hz
  have ap : 0 < a*p := by
    rw [← mul_assoc] at lo
    by_contra! h; rw [show a*p=0 by omega,zero_mul] at lo;omega
  have prod : q*(a*p) = a*(p*q) := by ring
  have qu : q ≤ u := by nlinarith
  have pa : p ≤ a*p := by
    have : a ≠ 0 := by intro e;rw [e,zero_mul] at ap;omega
    simpa using (Nat.mul_le_mul_right p (show 1 ≤ a by omega))
  have pu : p*p ≤ u := (Nat.mul_le_mul pq pa).trans (prod.le.trans hi)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_product.mpr
    ⟨mem_Icc.mpr ⟨hp,Nat.le_sqrt.mpr pu⟩,mem_Icc.mpr ⟨show 1 ≤ q by omega,qu⟩⟩⟩,pr,co,pq,?_,?_⟩
  · exact (Nat.div_lt_iff_lt_mul ap).mpr (show l < q*(a*p) by omega)
  · exact (Nat.le_div_iff_mul_le ap).mpr (show q*(a*p) ≤ u by omega)
#print axioms enumerated
end StopRule
