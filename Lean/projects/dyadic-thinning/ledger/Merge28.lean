import ActualBand23
open Finset Disp23
namespace Paths28

-- List starts next to peak and runs outwards. Process the far end first.
def alt : List ℕ → ℤ
  | [] => 0
  | a :: t => (a : ℤ) - alt t
def carry : List ℕ → ℕ
  | [] => 0
  | a :: t => a - carry t
def pairs : List ℕ → ℕ
  | [] => 0
  | a :: t => pairs t + min a (carry t)
def slope : ℕ → List ℕ → Prop
  | _, [] => True
  | b, a :: t => a ≤ b ∧ slope a t

theorem sweep (t : List ℕ) (b : ℕ) (h : slope b t) :
    carry t ≤ b ∧ alt t = (carry t : ℤ) ∧ t.sum = 2 * pairs t + carry t := by
  induction t generalizing b with
  | nil => simp [alt, carry, pairs]
  | cons a t ih =>
    obtain ⟨hab,ha⟩ := (show a ≤ b ∧ slope a t from h)
    obtain ⟨hc,he,hs⟩ := ih a ha
    simp only [alt, carry, pairs, List.sum_cons, min_eq_right hc]
    omega

def joined (p : ℕ) (l r : List ℕ) :=
  pairs l + pairs r + min p (carry l + carry r)
theorem mountain (p : ℕ) (l r : List ℕ) (hl : slope p l) (hr : slope p r) :
    (↑(p + l.sum + r.sum) : ℤ) =
      2 * (joined p l r : ℤ) + |(p:ℤ) - alt l - alt r| := by
  obtain ⟨_,el,sl⟩ := sweep l p hl
  obtain ⟨_,er,sr⟩ := sweep r p hr
  unfold joined
  rw [el,er,abs_eq_max_neg]
  omega

-- A ledger of capacities, one count per adjacent edge.
def fits : List ℕ → List ℕ → ℕ → Prop
  | [], [], z => z = 0
  | a :: t, m :: u, z => z + m ≤ a ∧ fits t u m
  | _, _, _ => False
def greedy : List ℕ → ℕ → ℕ
  | [], _ => 0
  | [_], _ => 0
  | a :: b :: t, z => let m := min (a-z) b; m + greedy (b::t) m
theorem optimal (t : List ℕ) (u : List ℕ) (z w : ℕ) (h : fits t u z) :
    u.sum + min z w ≤ greedy t w + w := by
  induction t generalizing u z w with
  | nil => cases u <;> simp [fits,greedy] at * <;> omega
  | cons a t ih =>
    cases u with
    | nil => simp [fits] at h
    | cons m u =>
      change z + m ≤ a ∧ fits t u m at h
      cases t with
      | nil =>
        cases u <;> simp [fits,greedy] at * <;> omega
      | cons b t =>
        have mb : m ≤ b := by
          cases u with
          | nil => simp [fits] at h
          | cons n v => exact (Nat.le_add_right m n).trans h.2.1
        have step := ih u m (min (a-w) b) h.2
        simp only [greedy,List.sum_cons]
        omega
#print axioms sweep
#print axioms mountain
#print axioms optimal
end Paths28
