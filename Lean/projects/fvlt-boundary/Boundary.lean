import Std

namespace FVLT.Boundary
def strip : List Int → List Int
  | [] => []
  | x :: xs => if x = 0 then strip xs else x :: xs

theorem strip_prefix (n : Nat) (x : List Int) :
    strip (List.replicate n 0 ++ x) = strip x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, strip, ih]

theorem strip_cases (x : List Int) :
    (strip x = [] ∧ ∀ y : List Int, strip (x ++ y) = strip y) ∨
    (strip x ≠ [] ∧ ∀ y : List Int, strip (x ++ y) = strip x ++ y) := by
  induction x with
  | nil => simp [strip]
  | cons a xs ih =>
    by_cases h : a = 0
    · simpa [strip, h] using ih
    · right
      simp [strip,h]

def canonical (x : List Int) := (strip (strip x).reverse).reverse

theorem canonical_pad (a b : Nat) (x : List Int) :
    canonical (List.replicate a 0 ++ (x ++ List.replicate b 0)) = canonical x := by
  unfold canonical
  rw [strip_prefix]
  rcases strip_cases x with ⟨hx,hs⟩ | ⟨_,hs⟩
  · rw [hs,hx]
    have hz : strip (List.replicate b 0) = [] := by
      simpa [strip] using strip_prefix b []
    rw [hz]
  · rw [hs,List.reverse_append,List.reverse_replicate,strip_prefix]

theorem pipeline_pad {Y : Type} (T : List Int → Y) (a b : Nat) (x : List Int) :
    T (canonical (List.replicate a 0 ++ (x ++ List.replicate b 0))) =
      T (canonical x) := by rw [canonical_pad]

theorem vote_stability (lead rival lead' rival' k : Nat)
    (gap : rival + 2*k < lead) (hl : lead ≤ lead' + k) (hr : rival' ≤ rival + k) :
    rival' < lead' := by omega

#print axioms pipeline_pad
#print axioms vote_stability
end FVLT.Boundary
