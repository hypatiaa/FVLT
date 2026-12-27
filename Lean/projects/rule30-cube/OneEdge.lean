import CubeLane
namespace PhaseCone
open Ruliology.CellularAutomata Rule30Prize Rule30Jen
open Rule30ConeWesternInfluence Rule30ConeNoiseStability Rule30ConeCertificates

theorem no_edge {T P t r : Nat} (per : ∀ a, T ≤ a → center (a+P) = center a)
    (j : Fin (2*t+1)) (hj : j.val ≤ t) (u : Fin (2^(2*t+1)))
    (h : Seen t T P r u) (g : Seen t T P r (flipCoord j u)) : False := by
  obtain ⟨a,ha,ra,f⟩ := h
  obtain ⟨b,hb,rb,z⟩ := g
  have same : ∀ q : Int, 0 - ((t-j.val:Nat):Int) < q →
      q ≤ 0 + ((t-j.val:Nat):Int) → cell a q = cell b q := by
    intro q l hq
    let i : Fin (2*t+1) := ⟨(q+t).toNat,by omega⟩
    have ie : i ≠ j := by intro e; have := congrArg Fin.val e; dsimp [i] at this; omega
    have eq : 0 - (t:Int) + i.val = q := by dsimp [i]; omega
    have p := z i
    rw [wordBitFin_flipCoord, ite_eq_right ie, f i, eq] at p
    exact p
  have diff : cell a (0 - ((t-j.val:Nat):Int)) ≠ cell b (0 - ((t-j.val:Nat):Int)) := by
    have eq : 0 - (t:Int) + j.val = 0 - ((t-j.val:Nat):Int) := by omega
    have p := z j
    rw [wordBitFin_flipCoord, ite_eq_left rfl, f j, eq] at p
    rw [← p]
    cases cell a (0 - ((t-j.val:Nat):Int)) <;> decide
  exact earlier same diff (lane per ha hb (ra.trans rb.symm) _)

theorem ladder_hole {T P t r : Nat} (per : ∀ a, T ≤ a → center (a+P) = center a)
    (u : Fin (2^(2*t+1))) (m : Nat) (hm : m < t) :
    ¬ Covers (Seen t T P r) (westernOddCoords t m hm) u := by
  induction m with
  | zero =>
    rw [westernOddCoords, Covers, Covers, Covers]
    intro h
    exact no_edge per ⟨1,by omega⟩ (by simp;omega) u h.2 h.1
  | succ m ih =>
    rw [westernOddCoords,Covers]
    exact fun h => ih (by omega) h.2

theorem every_stencil_hole {T P t k r : Nat}
    (per : ∀ a, T ≤ a → center (a+P) = center a)
    (hk : 1 ≤ k) (ht : k ≤ t) (u : Fin (2^(2*t+1))) :
    ¬ Covers (Seen t T P r) (westernStencil t k hk ht) u := by
  rw [westernStencil,Covers]
  exact fun h => ladder_hole per u _ _ h.2
end PhaseCone
