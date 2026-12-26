import Balance49
open Finset Balance49 Rank49 Boundary45
namespace Progression49
noncomputable section
open scoped Classical

def rawSide (x : ℕ) (z : ℤ) := (Icc 1 x).filter fun p => Nat.Prime p ∧ chi.val p = z

theorem dropSix (x : ℕ) (z : ℤ) (hz : z = 1 ∨ z = -1) :
    (side x z).card ≤ (rawSide x z).card ∧ (rawSide x z).card ≤ (side x z).card + 6 := by
  constructor
  · apply card_le_card
    intro p hp
    rcases mem_filter.mp hp with ⟨h,e⟩
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1,e⟩
  let bad : Finset ℕ := {2,3,7,11,13,19}
  have sub : rawSide x z ⊆ side x z ∪ bad := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hx,pr,hc⟩
    by_cases h : Nat.Coprime p (30*91*209)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,pr,h⟩,hc⟩)
    apply mem_union_right
    have hd := not_not.mp (mt pr.coprime_iff_not_dvd.mpr h)
    rw [show 30*91*209 = 2*3*5*7*11*13*19 by decide] at hd
    simp only [pr.dvd_mul] at hd
    have hn : p ≠ 5 := by
      intro e
      rw [e,show chi.val 5 = 0 by decide] at hc
      omega
    simp only [bad,mem_insert,mem_singleton]
    rcases hd with (((((h2|h3)|h5)|h7)|h11)|h13)|h19 <;>
      first | have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 2)).mp h2; tauto
            | have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp h3; tauto
            | have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 5)).mp h5; tauto
            | have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 7)).mp h7; tauto
            | have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 11)).mp h11; tauto
            | have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 13)).mp h13; tauto
            | have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 19)).mp h19; tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (by decide : bad.card ≤ 6) _))

/-- External grouped prime-count input, obtained from Theorem 1.4 at modulus 5. -/
def GroupedAP := ∀ x : ℕ, 8000000000 < x → ∃ B : ℝ, 10000 ≤ B ∧
  ∀ z : ℤ, (z = 1 ∨ z = -1) → 2*B ≤ (rawSide x z).card ∧ ((rawSide x z).card : ℝ) ≤ 9*B/4

theorem tailOfAP (ap : GroupedAP) (x : ℕ) (hx : 8000000000 < x) : TailInput x := by
  obtain ⟨B,hb,b⟩ := ap x hx
  refine ⟨17*B/16,B/16,by linarith,by linarith,?_⟩
  intro z hz
  have h := b z hz
  have ha : ((side x z).card:ℝ) ≤ (rawSide x z).card := by exact_mod_cast (dropSix x z hz).1
  have hc : ((rawSide x z).card:ℝ) ≤ (side x z).card+6 := by exact_mod_cast (dropSix x z hz).2
  rw [abs_le]
  constructor <;> linarith

theorem allRanks (finite : SieveInput) (ap : GroupedAP) (p : ℕ) (hp : good p) : RankAt p := by
  by_cases h : p ≤ 8000000000
  · exact (finite p hp h).1
  apply rankFromSplit p hp (tailSplit p (tailOfAP ap p (by omega))).1
  intro q hq size
  by_cases small : q ≤ 8000000000
  · exact (finite q hq small).2 size
  exact (tailSplit q (tailOfAP ap q (by omega))).2

theorem strict (finite : SieveInput) (ap : GroupedAP) (X : ℕ) (hx : 1 < X) :
    (iso X).card ^ 2 < X := by
  exact countStrict X hx (allRanks finite ap)
#print axioms dropSix
#print axioms tailOfAP
#print axioms strict
end
end Progression49
