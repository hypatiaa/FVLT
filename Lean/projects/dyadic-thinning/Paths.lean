import Bridge
import Mathlib.Combinatorics.Hall.Basic
open Finset
namespace WindCap
noncomputable section

-- Preserve every step, labelled by its prime. The arbitrary readout
-- can include spatial displacement and exponent at the current divisor.
def tracePath {V : Type} (step : ℕ → ℕ → V) : ℕ → List ℕ → List (ℕ × V)
  | _, [] => []
  | d, p::ps => (p,step d p)::tracePath step (d*p) ps

theorem recover {V : Type} (step : ℕ → ℕ → V) (ps : List ℕ) (d : ℕ) :
    (tracePath step d ps).map Prod.fst = ps := by
  induction ps generalizing d with
  | nil => rfl
  | cons p ps ih => simp [tracePath,ih]

theorem mustReplace (p e : ℕ) (hp : p.Prime) (he : 0 < e)
    (early : e ≤ deadline p 3) (big : 3 ≤ p) : Nat.gcd p e = 1 := by
  unfold deadline at early
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p e) with h|h
  · exact h
  · have le := Nat.le_of_dvd he (Nat.gcd_dvd_right p e)
    omega

-- Corners carry a deadline and a maximum number of variable prime axes.
def belowCut {α : Type} (f : α → ℕ × ℕ) (K : Finset (ℕ × ℕ)) (i : α) :=
  ∃ c ∈ K, f i ≤ c

open scoped Classical in
theorem staircases {α : Type} (D A : Finset α) (need give : α → ℕ × ℕ) :
    (∀ K : Finset (ℕ × ℕ), (D.filter (belowCut need K)).card ≤
        (A.filter (belowCut give K)).card) ↔
    ∃ f : ↥D → ↥A, Function.Injective f ∧ ∀ i, give (f i) ≤ need i := by
  classical
  constructor
  · intro h
    apply (Fintype.all_card_le_filter_rel_iff_exists_injective
      (fun i : ↥D => fun j : ↥A => give j ≤ need i)).mp
    intro s
    let K := s.image (fun i => need i.val)
    refine le_trans ?_ ((h K).trans ?_)
    · apply card_le_card_of_injOn (fun i => i.val)
      · intro i hi
        exact mem_filter.mpr ⟨i.property,need i.val,mem_image_of_mem _ hi,le_rfl⟩
      · exact Subtype.val_injective.injOn
    · let u := univ.filter (fun j : ↥A => ∃ i ∈ s, give j.val ≤ need i.val)
      have sub : A.filter (belowCut give K) ⊆ u.image Subtype.val := by
        intro j hj
        obtain ⟨a,c,hc,le⟩ := mem_filter.mp hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
        exact mem_image.mpr ⟨⟨j,a⟩,mem_filter.mpr ⟨mem_univ _,i,hi,le⟩,rfl⟩
      exact (card_le_card sub).trans card_image_le
  · rintro ⟨f,inj,ok⟩ K
    let u := (univ : Finset ↥D).filter (fun i => belowCut need K i.val)
    have sub : D.filter (belowCut need K) ⊆ u.image Subtype.val := by
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      exact mem_image.mpr ⟨⟨i,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    apply card_le_card_of_injOn (fun i => (f i).val)
    · intro i hi
      obtain ⟨c,hc,le⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨(f i).property,c,hc,(ok i).trans le⟩
    · exact (Subtype.val_injective.comp inj).injOn
#print axioms recover
#print axioms mustReplace
#print axioms staircases
end
end WindCap
namespace WindCap
noncomputable section
abbrev Ticket := Σ _ : ℕ, ℕ
def tickets (x j r t c : ℕ) : Finset Ticket :=
  (Icc 1 t).sigma fun d => range (c * (if d%6 = r then (layer x d j).card^2 else 0))

theorem ticketCard (x j r t c : ℕ) :
    (tickets x j r t c).card = c * classStock x j 6 r t := by
  simp [tickets,card_sigma,classStock,Finset.mul_sum]

def requests (i : Ticket) := (deadline i.1 3,i.1.primeFactors.card)
def donors (i : Ticket) := (i.1,i.1.primeFactors.card)
open scoped Classical in
def PathCuts (x r : ℕ) :=
  ∀ K : Finset (ℕ × ℕ),
  ((tickets x 5 r (ht x) 4).filter (belowCut requests K)).card ≤
    ((tickets x 4 r (ht x) 1).filter (belowCut donors K)).card

theorem pathFunding (x : ℕ) (cuts : ∀ r < 6, PathCuts x r) :
    funded x 5 6 ∧ BaseCharge x 5 := by
  classical
  apply jumpLayer x 5 3 (by decide)
  intro r hr d hd _
  let D := tickets x 5 r (ht x) 4
  let A := tickets x 4 r (ht x) 1
  obtain ⟨f,inj,ok⟩ := (staircases D A requests donors).mp (cuts r hr)
  let u := (univ : Finset ↥D).filter (fun i => i.val.1 ≤ d+1)
  have sub : tickets x 5 r (d+1) 4 ⊆ u.image Subtype.val := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sigma.mp hi
    obtain ⟨l,b⟩ := mem_Icc.mp h1
    have a : i ∈ D := mem_sigma.mpr ⟨mem_Icc.mpr ⟨l,b.trans hd⟩,h2⟩
    exact mem_image.mpr ⟨⟨i,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
  have bound : u.card ≤ (tickets x 4 r (deadline (d+1) 3) 1).card := by
    apply card_le_card_of_injOn (fun i => (f i).val)
    · intro i hi
      obtain ⟨a,b⟩ := mem_sigma.mp (f i).property
      have p : (f i).val.1 ≤ deadline i.val.1 3 := (ok i).1
      have v := deadlineMono 3 (by decide) (mem_filter.mp hi).2
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp a).1,p.trans v⟩,b⟩
    · exact (Subtype.val_injective.comp inj).injOn
  have z := (card_le_card sub).trans (card_image_le.trans bound)
  rw [ticketCard,ticketCard,one_mul] at z
  exact z
#print axioms ticketCard
#print axioms pathFunding
end
end WindCap

namespace WindCap
open Finset
noncomputable section

theorem exchange35 (k : ℕ) : (23*k)%6 = (35*k)%6 ∧
    23*k ≤ deadline (35*k) 3 ∧ 3*(23*k)+k = 2*(35*k) := by
  unfold deadline
  omega

theorem exchange35_injective : Function.Injective (fun k : ℕ => 23*k) := by
  intro i j e
  dsimp at e
  omega

-- Sum actual bills from a selected family. Other rows must reserve
-- disjoint tickets if the family is used inside a larger allocation.
theorem exchange35_cost (x r t : ℕ) (s : Finset ℕ)
    (active : ∀ k ∈ s, 0 < k ∧ 35*k ≤ t ∧ (35*k)%6 = r)
    (mass : ∀ k ∈ s, 2*(layer x (35*k) 5).card ≤ (layer x (23*k) 4).card) :
    4 * (∑ k ∈ s, (layer x (35*k) 5).card^2) ≤
      classStock x 4 6 r (deadline t 3) := by
  let f := fun i => if i%6 = r then (layer x i 4).card^2 else 0
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ s, f (23*k) := by
      apply sum_le_sum
      intro k hk
      have e := (exchange35 k).1.trans (active k hk).2.2
      simp only [f, e, ite_true]
      have a := Nat.pow_le_pow_left (mass k hk) 2
      rw [mul_pow] at a
      exact a
    _ = ∑ i ∈ s.image (fun k => 23*k), f i :=
      (sum_image exchange35_injective.injOn).symm
    _ ≤ _ := by
      apply sum_le_sum_of_subset
      intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      obtain ⟨p,q,_⟩ := active k hk
      exact mem_Icc.mpr ⟨by omega, (exchange35 k).2.1.trans (deadlineMono 3 (by decide) q)⟩
#print axioms exchange35
#print axioms exchange35_injective
#print axioms exchange35_cost
end
end WindCap
