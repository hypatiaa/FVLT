import Paths
import Mathlib.NumberTheory.PrimesCongruentOne
open Finset
namespace WindCap
noncomputable section
def edits (d e : ℕ) := (d.primeFactors \ e.primeFactors).card +
  (e.primeFactors \ d.primeFactors).card
def allowed (R d e : ℕ) := d%6=e%6 ∧ e ≤ deadline d 3 ∧
  e.primeFactors.card ≤ d.primeFactors.card ∧ edits d e ≤ R

theorem manyCandidates (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n ∧ ∀ p ∈ s, p.Prime ∧ allowed 2 p 7 := by
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨s,h,hs⟩ := ih
    obtain ⟨p,hp,b,u⟩ := Nat.exists_prime_gt_modEq_one (s.sup id + 12) (by decide : 6 ≠ 0)
    have fresh : p ∉ s := by
      intro a
      have l : p ≤ s.sup id := le_sup (f:=id) a
      omega
    refine ⟨insert p s, by rw [card_insert_of_notMem fresh,h], ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · have seven : Nat.Prime 7 := by decide
      refine ⟨hp,u,by unfold deadline;omega,?_,?_⟩
      · simp [hp.primeFactors,seven.primeFactors]
      · unfold edits
        have a := card_le_card (sdiff_subset (s:=i.primeFactors) (t:=(7:ℕ).primeFactors))
        have c := card_le_card (sdiff_subset (s:=(7:ℕ).primeFactors) (t:=i.primeFactors))
        rw [hp.primeFactors,card_singleton] at a
        rw [seven.primeFactors,card_singleton] at c
        rw [hp.primeFactors] at c
        rw [seven.primeFactors] at a
        rw [hp.primeFactors,seven.primeFactors]
        omega
    · exact hs i hi

theorem boundedDictionary (s : Finset ℕ) (rules : Finset (ℕ × ℕ)) (e : ℕ)
    (hit : ∀ d ∈ s, ∃ ab ∈ rules, 0 < ab.2 ∧ ∃ k, d = ab.1*k ∧ e = ab.2*k) :
    s.card ≤ rules.card := by
  classical
  choose! f hf using hit
  apply card_le_card_of_injOn f (fun d hd => (hf d hd).1)
  intro d hd t ht eq
  obtain ⟨_,pos,k,dk,ek⟩ := hf d hd
  have a := hf t ht
  rw [← eq] at a
  obtain ⟨_,_,l,l1,l2⟩ := a
  have same := Nat.eq_of_mul_eq_mul_left pos (ek.symm.trans l2)
  rw [same] at dk
  exact dk.trans l1.symm

theorem largePrimeEscapes (p a b k : ℕ) (hp : p.Prime) (big : 3 ≤ p)
    (small : a < p) (pos : 0 < b) (eq : p = a*k) :
    deadline p 3 < b*k := by
  have one := ((Nat.dvd_prime hp).mp (show a ∣ p from ⟨k,eq⟩)).resolve_right (by omega)
  rw [one,one_mul] at eq
  have z := Nat.mul_le_mul_right k pos
  unfold deadline
  omega

#print axioms manyCandidates
#print axioms boundedDictionary
#print axioms largePrimeEscapes
end
end WindCap

namespace WindCap
open Finset
noncomputable section
-- A local arithmetic weighting can certify the global integral assignment.
theorem weightedHall {D A : Type} [Fintype D] [Fintype A] (edge : D → A → Prop)
    (w : D → A → ℚ) (pos : ∀ i j, 0 ≤ w i j)
    (support : ∀ i j, w i j ≠ 0 → edge i j)
    (pay : ∀ i, 1 ≤ ∑ j, w i j) (cap : ∀ j, ∑ i, w i j ≤ 1) :
    ∃ f : D → A, Function.Injective f ∧ ∀ i, edge i (f i) := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective edge).mp
  intro s
  let u := (univ : Finset A).filter (fun j => ∃ i ∈ s, edge i j)
  have bound : (s.card : ℚ) ≤ (u.card : ℚ) := by
    calc
      _ = ∑ _i ∈ s, (1 : ℚ) := by simp
      _ ≤ ∑ i ∈ s, ∑ j, w i j := sum_le_sum (fun i _ => pay i)
      _ = ∑ j ∈ u, ∑ i ∈ s, w i j := by
        rw [sum_comm]
        symm
        apply sum_subset (filter_subset _ _)
        intro j hj hn
        apply sum_eq_zero
        intro i hi
        by_contra nz
        exact hn (mem_filter.mpr ⟨hj,i,hi,support i j nz⟩)
      _ ≤ ∑ _j ∈ u, (1 : ℚ) := by
        apply sum_le_sum
        intro j _
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => pos i j)).trans (cap j)
      _ = _ := by simp
  exact_mod_cast bound

abbrev Bill (x r : ℕ) := ↥(tickets x 5 r (ht x) 4)
abbrev Slot (x r : ℕ) := ↥(tickets x 4 r (ht x) 1)

theorem geometricFunding (x R : ℕ)
    (weights : ∀ r < 6, ∃ w : Bill x r → Slot x r → ℚ,
      (∀ i j, 0 ≤ w i j) ∧
      (∀ i j, w i j ≠ 0 → allowed R i.val.1 j.val.1) ∧
      (∀ i, 1 ≤ ∑ j, w i j) ∧ (∀ j, ∑ i, w i j ≤ 1)) :
    funded x 5 6 ∧ BaseCharge x 5 := by
  classical
  apply pathFunding
  intro r hr
  obtain ⟨w,p,s,a,b⟩ := weights r hr
  obtain ⟨f,inj,h⟩ := weightedHall (fun i j => allowed R i.val.1 j.val.1) w p s a b
  exact (staircases _ _ requests donors).mpr ⟨f,inj,fun i => ⟨(h i).2.1,(h i).2.2.1⟩⟩
#print axioms weightedHall
#print axioms geometricFunding
end
end WindCap
namespace WindCap
noncomputable section
open scoped Classical
def scoreAt {D A : Type} (edge : D → A → Prop) (v : A → ℚ) (i : D) (j : A) :=
  if edge i j then v j else 0

def normAt {D A : Type} [Fintype A] (edge : D → A → Prop) (v : A → ℚ) (i : D) :=
  ∑ j, scoreAt edge v i j

theorem scoreFunding (x R : ℕ)
    (cert : ∀ r < 6, let E := fun (i : Bill x r) (j : Slot x r) => allowed R i.val.1 j.val.1
                    ∃ v : Slot x r → ℚ, (∀ j, 0 ≤ v j) ∧
                     (∀ i, 0 < normAt E v i) ∧
                     (∀ j, (∑ i, scoreAt E v i j / normAt E v i) ≤ 1)) :
    funded x 5 6 ∧ BaseCharge x 5 := by
  apply geometricFunding x R
  intro r hr
  let E := fun (i : Bill x r) (j : Slot x r) => allowed R i.val.1 j.val.1
  obtain ⟨v,pos,norm,cap⟩ := cert r hr
  refine ⟨fun i j => scoreAt E v i j / normAt E v i, ?_, ?_, ?_,cap⟩
  · intro i j
    exact div_nonneg (by unfold scoreAt;split;exact pos j;exact le_rfl) (norm i).le
  · intro i j nz
    by_contra h
    exact nz (by simp [scoreAt,E,h])
  · intro i
    rw [← Finset.sum_div]
    exact le_of_eq (div_self (norm i).ne' ).symm
#print axioms scoreFunding
end
end WindCap
