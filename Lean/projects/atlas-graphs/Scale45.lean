import Boundary45
open PrimePairSwap Boundary45
namespace Scale45
theorem scaledWindow (t X : ℕ) :
    (∀ u, low X (r u * t)) ↔ 67573253*t ≤ X ∧ X < 78206926*t := by
  simp only [low_iff,← mul_assoc]
  constructor
  · intro h
    exact ⟨(h (true,true,true)).1,(h (false,false,false)).2⟩
  · intro h u
    have ext : ∀ v : Bits, 209*r v ≤ 67573253 ∧ 78206926 ≤ 266*r v := by decide +kernel
    exact ⟨(Nat.mul_le_mul_right t (ext u).1).trans h.1,
      h.2.trans_le (Nat.mul_le_mul_right t (ext u).2)⟩

theorem extendedLive (t : ℕ) (ht : isLive chi t) (u : Bits)
    (m : ℕ) (hm : m ∈ [91,133,143,209]) (hc : Nat.Coprime (m*r u) t) :
    isLive chi (m*(r u*t)) := by
  rw [← mul_assoc]
  obtain ⟨hs,h6,hv⟩ := live u m hm
  exact ⟨(Nat.squarefree_mul hc).mpr ⟨hs,ht.1⟩,h6.mul_left ht.2.1, by
    rw [chi.map_mul]; exact mul_ne_zero hv ht.2.2⟩

theorem scaledZero (t : ℕ) (ht : isLive chi t) (hc : ∀ u, Nat.Coprime (site u) t) :
    ∑ u : Bits, term chi (site u * t) = 0 := by
  have mul (u : Bits) : term chi (site u * t) = term chi (site u) * term chi t := by
    have h : Nat.Coprime (site u) 6 := (live u 91 (by simp)).2.1
    unfold term
    rw [ite_eq_left (h.mul_left ht.2.1),ite_eq_left h,ite_eq_left ht.2.1,chi.map_mul,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hc u)]
    push_cast
    ring
  simp_rw [mul]
  rw [← Finset.sum_mul,cancelled,zero_mul]
#print axioms scaledWindow
#print axioms extendedLive
#print axioms scaledZero
end Scale45
