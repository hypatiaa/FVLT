import Rough47
open Rect43 Finset
open scoped Classical
namespace Support47
def rough (L x : ℕ) := ∀ p : ℕ, p.Prime → p ∣ x → L < p
theorem avoid {L x y : ℕ} (a : rough L x) (b : 0 < y) (c : y ≤ L) :
    x.Coprime y :=
  Nat.coprime_of_dvd fun p hp h k => (a p hp h).not_ge ((Nat.le_of_dvd b k).trans c)
theorem valid {L x t : ℕ} (hl : 6 ≤ L) (lo : L^4 ≤ x) (hi : x+t < 2*L^4)
    (ht : 0 < t) (short : t < L) (align : x/L = (x+t)/L)
    (a : rough L x) (b : rough L (x+t)) (f : Squarefree x) (h : Squarefree (x+t)) :
    x ∈ band L 1 t := by
  have cp : x.Coprime (x+t) := by
    rw [add_comm,Nat.coprime_add_self_right]
    exact avoid a ht short.le
  unfold band
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩,one_dvd _,?_,?_,?_⟩,Nat.div_one _⟩
  · simpa
  · simpa
  · simp only [mul_one,Nat.div_one]
    exact ⟨f,h,avoid a (by decide) hl,avoid b (by decide) hl,cp⟩
theorem empty {L x y : ℕ} (h : x*y ≠ 0) :
    ((x*y).primeFactors.filter (· ≤ L)) = ∅ ↔ rough L x ∧ rough L y := by
  simp only [eq_empty_iff_forall_notMem,mem_filter,Nat.mem_primeFactors]
  constructor
  · intro e
    exact ⟨fun p hp d => lt_of_not_ge fun k => e p ⟨⟨hp,dvd_mul_of_dvd_left d _,h⟩,k⟩,
      fun p hp d => lt_of_not_ge fun k => e p ⟨⟨hp,dvd_mul_of_dvd_right d _,h⟩,k⟩⟩
  · rintro ⟨a,b⟩ p ⟨⟨hp,d,_⟩,k⟩
    exact ((hp.dvd_mul.mp d).elim (a p hp) (b p hp)).not_ge k
#print axioms empty
#print axioms valid
end Support47
