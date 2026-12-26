import Rank49
open Finset Rank49 Boundary45
namespace Balance49
noncomputable section
open scoped Classical

def side (x : ℕ) (z : ℤ) := (ps x).filter fun r => chi.val r = z
def splitOK (x : ℕ) := ∀ z : ℤ, (z = 1 ∨ z = -1) →
  (ps x).card ≤ 3*(side x z).card ∧ 3*(side x z).card ≤ 2*(ps x).card

theorem rankFromSplit (p : ℕ) (hp : good p)
    (big : 300 ≤ (ps p).card)
    (bal : ∀ q, good q → 100 ≤ (ps q).card → splitOK q) : RankAt p := by
  let z := -chi.val p
  have hz : z = 1 ∨ z = -1 := by unfold z; rcases sign hp with h|h <;> omega
  have size := (bal p hp (by omega) z hz).1
  have hn : (side p z).Nonempty := card_pos.mp (by omega)
  let q := (side p z).max' hn
  have hq : q ∈ side p z := max'_mem _ hn
  have hqp := (mem_filter.mp hq).1
  have sub : side p z ⊆ side q z := by
    intro r hr
    have hrp := (mem_filter.mp hr).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_filter.mp hrp).2.1.pos,
      le_max' _ _ hr⟩,(mem_filter.mp hrp).2⟩, (mem_filter.mp hr).2⟩
  have h1 := card_le_card sub
  have h2 : (side q z).card ≤ (ps q).card := card_le_card (filter_subset _ _)
  have b := (bal q (mem_filter.mp hqp).2 (by omega) z hz).2
  refine Or.inr ⟨q,hqp,?_,by omega⟩
  rw [(mem_filter.mp hq).2]
  simp [z]

def TailInput (p : ℕ) := ∃ L E : ℝ, 0 ≤ E ∧ 10*E + 1000 ≤ L ∧
    ∀ z : ℤ, (z = 1 ∨ z = -1) → |((side p z).card : ℝ) - 2*L| ≤ 2*E + 6

theorem tailSplit (p : ℕ) (h : TailInput p) : 300 ≤ (ps p).card ∧ splitOK p := by
  obtain ⟨L,E,hE,hL,est⟩ := h
  have parts : (side p 1).card + (side p (-1)).card = (ps p).card := by
    have dis : Disjoint (side p 1) (side p (-1)) := by
      apply disjoint_left.mpr
      intro r h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
    rw [← card_union_of_disjoint dis]
    congr 1
    ext r
    simp only [side,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hr =>
      (sign (mem_filter.mp hr).2).imp (fun e => ⟨hr,e⟩) (fun e => ⟨hr,e⟩)⟩
  have ha := abs_le.mp (est 1 (Or.inl rfl))
  have hb := abs_le.mp (est (-1) (Or.inr rfl))
  have h₁ : 300 ≤ (side p 1).card := by
    have hh : (300:ℝ) ≤ (side p 1).card := by linarith
    exact_mod_cast hh
  have h₂ : (side p 1).card ≤ 2*(side p (-1)).card := by
    have hh : ((side p 1).card:ℝ) ≤ 2*(side p (-1)).card := by linarith
    exact_mod_cast hh
  have h₃ : (side p (-1)).card ≤ 2*(side p 1).card := by
    have hh : ((side p (-1)).card:ℝ) ≤ 2*(side p 1).card := by linarith
    exact_mod_cast hh
  refine ⟨by omega,?_⟩
  rintro z (rfl|rfl) <;> constructor <;> omega

def SieveInput := ∀ p, good p → p ≤ 8000000000 →
    RankAt p ∧ (100 ≤ (ps p).card → splitOK p)

theorem uniform (finite : SieveInput)
    (tail : ∀ p, good p → 8000000000 < p → TailInput p)
    (X : ℕ) (hX : 1 ≤ X) : (iso X).card ^ 2 ≤ X := by
  apply Rank49.count X hX
  intro p hp
  by_cases h : p ≤ 8000000000
  · exact (finite p hp h).1
  apply rankFromSplit p hp (tailSplit p (tail p hp (by omega))).1
  intro q hq size
  by_cases small : q ≤ 8000000000
  · exact (finite q hq small).2 size
  exact (tailSplit q (tail q hq (by omega))).2
#print axioms rankFromSplit
#print axioms tailSplit
#print axioms uniform
end
end Balance49
