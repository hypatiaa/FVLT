import RowTransport

open Finset
namespace WindCap.RowTransport
noncomputable section
open scoped Classical

abbrev Index (x : ℕ) := Fin (ht x + 1)

def label (x j r c : ℕ) (a : ↥(tickets x j r (ht x) c)) : Index x :=
  ⟨a.val.1, Nat.lt_succ_of_le (mem_Icc.mp (mem_sigma.mp a.property).1).2⟩

def countAt (x j r c : ℕ) (i : Index x) :=
  if i.val ∈ Icc 1 (ht x) then
    c * (if i.val % 6 = r then (layer x i.val j).card ^ 2 else 0)
  else 0

theorem actualFiber (x j r c : ℕ) (i : Index x) :
    (fiber (label x j r c) i).card = countAt x j r c i := by
  calc
    _ = (range (countAt x j r c i)).card := by
      refine Finset.card_bij (fun a _ => a.val.2) ?_ ?_ ?_
      · intro a ha
        have h : label x j r c a = i := (mem_filter.mp ha).2
        obtain ⟨hd,hk⟩ := mem_sigma.mp a.property
        rw [← h]
        rw [countAt, if_pos (show (label x j r c a).val ∈ Icc 1 (ht x) from hd)]
        exact hk
      · intro a ha b hb hk
        have p : label x j r c a = label x j r c b :=
          ((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm
        apply Subtype.ext
        exact Sigma.ext (congrArg Fin.val p) (heq_of_eq hk)
      · intro k hk
        by_cases hi : i.val ∈ Icc 1 (ht x)
        · rw [countAt, if_pos hi] at hk
          let a : ↥(tickets x j r (ht x) c) :=
            ⟨⟨i.val,k⟩,mem_sigma.mpr ⟨hi,hk⟩⟩
          exact ⟨a,mem_filter.mpr ⟨mem_univ _,Fin.ext rfl⟩,rfl⟩
        · simp [countAt,hi] at hk
    _ = _ := card_range _

def Cert (x r R : ℕ) : Prop :=
  ∃ F : Index x → Index x → ℕ,
    (∀ i j, F i j ≠ 0 → allowed R i.val j.val) ∧
    (∀ i, ∑ j, F i j = countAt x 5 r 4 i) ∧
    (∀ j, ∑ i, F i j ≤ countAt x 4 r 1 j)

theorem cert_iff (x r R : ℕ) :
    Cert x r R ↔ ∃ f : Bill x r → Slot x r, Function.Injective f ∧
      ∀ a, allowed R a.val.1 (f a).val.1 := by
  let E : Index x → Index x → Prop := fun i j => allowed R i.val j.val
  have h := compressed_iff (label x 5 r 4) (label x 4 r 1) E
  constructor
  · rintro ⟨F,s,d,b⟩
    apply h.mp
    refine ⟨F,s,?_,?_⟩
    · intro i
      rw [actualFiber]
      exact d i
    · intro j
      rw [actualFiber]
      exact b j
  · intro m
    obtain ⟨F,hF⟩ := h.mpr m
    refine ⟨F,hF.support,?_,?_⟩
    · intro i
      rw [← actualFiber]
      exact hF.bill i
    · intro j
      rw [← actualFiber]
      exact hF.bank j

theorem weightsOfCert (x r R : ℕ) (h : Cert x r R) :
    ∃ w : Bill x r → Slot x r → ℚ, (∀ a b, 0 ≤ w a b) ∧
      (∀ a b, w a b ≠ 0 → allowed R a.val.1 b.val.1) ∧
      (∀ a, 1 ≤ ∑ b, w a b) ∧ (∀ b, ∑ a, w a b ≤ 1) := by
  classical
  obtain ⟨f,hf,e⟩ := (cert_iff x r R).mp h
  refine ⟨fun a b => if f a = b then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro a b
    by_cases he : f a = b <;> simp [he]
  · intro a b hne
    by_cases hb : f a = b
    · rw [← hb]
      exact e a
    · simp [hb] at hne
  · intro a
    simp
  · intro b
    by_cases hb : ∃ a, f a = b
    · obtain ⟨a,rfl⟩ := hb
      simp [hf.eq_iff]
    · have hn : ∀ a, f a ≠ b := fun a ha => hb ⟨a,ha⟩
      simp [hn]

theorem byCongestion (x R : ℕ) (h : ∀ r < 6, Cert x r R) :
    funded x 5 6 ∧ BaseCharge x 5 :=
  geometricFunding x R (fun r hr => weightsOfCert x r R (h r hr))

theorem byPotential (x R : ℕ) (h : ∀ r < 6, Cert x r R) :
    funded x 5 6 ∧ BaseCharge x 5 := by
  apply potentialFunding x R
  intro r hr
  obtain ⟨w,p,s,a,b⟩ := weightsOfCert x r R (h r hr)
  refine ⟨w,p,s,a,?_⟩
  have zero : excess w = 0 := by
    unfold excess
    apply Finset.sum_eq_zero
    intro j _
    exact max_eq_right (sub_nonpos.mpr (b j))
  rw [zero]
  norm_num

-- This hypothesis is the finite data bridge. The JSON is external.
theorem specimen (checked : ∀ r < 6, Cert 33017419 r 3) :
    funded 33017419 5 6 ∧ BaseCharge 33017419 5 :=
  byPotential 33017419 3 checked

end
end WindCap.RowTransport

#print axioms WindCap.RowTransport.actualFiber
#print axioms WindCap.RowTransport.cert_iff
#print axioms WindCap.RowTransport.byCongestion
#print axioms WindCap.RowTransport.byPotential
#print axioms WindCap.RowTransport.specimen
