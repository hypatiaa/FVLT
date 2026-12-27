import PhaseCone
import Ruliology.CellularAutomata.Rule30ConeWesternInfluence

namespace PhaseCone
open Ruliology.CellularAutomata Rule30Prize Rule30Jen Rule30Realization
open Rule30ConeWesternInfluence Rule30ConeNoiseStability Rule30ApexTransducer
open Rule30MahlerLucasEastAlgebra

def Fits (t a : Nat) (u : Fin (2^(2*t+1))) : Prop :=
  ∀ i : Fin (2*t+1), wordBitFin u i = cell a (0 - (t:Int) + i.val)

def Covers {L : Nat} (seen : Fin (2^L) → Prop) :
    List (Fin L) → Fin (2^L) → Prop
  | [], u => seen u
  | i::is, u => Covers seen is (flipCoord i u) ∧ Covers seen is u

theorem flat {L : Nat} {seen : Fin (2^L) → Prop} {f : Fin (2^L) → Bool}
    {c : Bool} (hc : ∀ w, seen w → f w = c)
    (s : List (Fin L)) (u : Fin (2^L)) (h : Covers seen s u) :
    iterDeriv s f u = if s.isEmpty then c else false := by
  induction s generalizing u with
  | nil => exact hc u h
  | cons i is ih =>
    rw [Covers] at h
    rw [iterDeriv,derivAt, ih _ h.1, ih _ h.2]
    cases is.isEmpty <;> cases c <;> rfl

def Seen (t T P r : Nat) (u : Fin (2^(2*t+1))) : Prop :=
  ∃ a, T ≤ a ∧ a%P = r ∧ Fits t a u

theorem wan_hole {T P t k r : Nat}
    (per : ∀ a, T ≤ a → center (a+P) = center a)
    (hk : 1 ≤ k) (ht : k ≤ t) (odd : binom2 t k = true)
    (u : Fin (2^(2*t+1))) :
    ¬ Covers (Seen t T P r) (westernStencil t k hk ht) u := by
  intro h
  have base (s : List (Fin (2*t+1))) (z : Fin (2^(2*t+1)))
      (e : Covers (Seen t T P r) s z) : Seen t T P r z := by
    induction s with
    | nil => exact e
    | cons i is ih => exact ih (by rw [Covers] at e; exact e.2)
  obtain ⟨b,hb,rb,_⟩ := base _ _ h
  have eq : ∀ z, Seen t T P r z → coneApex t z = center (b+t) := by
    rintro z ⟨a,ha,ra,fit⟩
    rw [coneApex_eq_evol t z (cell a) 0 fit, restart]
    exact lane per ha hb (ra.trans rb.symm) t
  have bad := flat eq _ _ h
  rw [western_mixed_derivative_binom,odd] at bad
  contradiction

theorem wan_criterion (h : ∀ T P : Nat, 0 < P → ∃ (t k r : Nat) (hk : 1 ≤ k) (ht : k ≤ t)
    (u : Fin (2^(2*t+1))), binom2 t k = true ∧
      Covers (Seen t T P r) (westernStencil t k hk ht) u) : Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨t,k,r,hk,ht,u,o,g⟩ := h T P hp
  exact wan_hole per hk ht o u g

def Family (t : Nat) (ages : List Nat) : Prop :=
  ages.Pairwise fun a b =>
    (∀ q : Int, 0 < q → q ≤ (t:Int) → cell a q = cell b q) ∧
    ∃ n ≤ t, cell a (0 - (n:Int)) ≠ cell b (0 - (n:Int))

theorem family_bound {T P t : Nat} (pos : 0 < P)
    (per : ∀ a, T ≤ a → center (a+P) = center a)
    {ages : List Nat} (f : Family t ages) : ages.length ≤ T+P := by
  let tag := fun a : Nat => if a < T then a else T + a%P
  have nd : (ages.map tag).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ f
    rintro a b _ _ ⟨right,n,hn,ne⟩ eq
    change tag a = tag b at eq
    unfold tag at eq
    split at eq <;> split at eq
    · exact ne (by rw [eq])
    · omega
    · omega
    · exact ne (sparse_lane per (by omega : T ≤ a) (by omega : T ≤ b)
        (by omega) right n hn)
  have sub : ages.map tag ⊆ List.range (T+P) := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
    apply List.mem_range.mpr
    have := Nat.mod_lt a pos
    unfold tag
    split <;> omega
  simpa using nd.length_le_of_subset sub

theorem family_criterion (h : ∀ M : Nat, ∃ t ages, Family t ages ∧ M < ages.length) :
    Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨t,ages,g,big⟩ := h (T+P)
  exact Nat.not_lt_of_ge (family_bound hp per g) big
end PhaseCone
