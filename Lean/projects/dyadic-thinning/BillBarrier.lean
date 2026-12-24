import SingleRosette
namespace SingleBill
def observedBills : List ℕ := [100165,101065,101269,104167,104599,104719,
  104755,104995,105079,105469,105781,105931,106555,106603,106609,106645,
  106723,106729,106795,106855,106981,107041,107107,107185,107341,107371,
  107395,93415,98371]
theorem excluded : ∀ d ∈ observedBills, Nat.gcd 283 d = 1 := by decide
def shares (w : ℕ → ℕ) (p d : ℕ) : Prop :=
  w p + w d ≤ 3 + 2*w (Nat.gcd p d)
theorem necessary {w : ℕ → ℕ} {p d : ℕ}
    (one : w 1 = 0) (wp : w p = 1) (wd : 3 ≤ w d) (ok : shares w p d) :
    Nat.gcd p d ≠ 1 := by
  intro e
  unfold shares at ok
  rw [e,one,wp] at ok
  omega
theorem obstruction283 {w : ℕ → ℕ} {rows : ℕ → Finset ℕ}
    (one : w 1 = 0) (wp : w 283 = 1)
    (certificate : ∀ j d, rows j = {d} → d ∈ observedBills ∧ 3 ≤ w d)
    (eligible : ∀ d ∈ rows 283, shares w 283 d) :
    ¬ ∃ j d, rows j = {d} ∧ d ∈ rows 283 := by
  rintro ⟨j,d,h,h'⟩
  obtain ⟨hd,hw⟩ := certificate j d h
  exact necessary one wp hw (eligible d h') (excluded d hd)
end SingleBill
#print axioms SingleBill.excluded
#print axioms SingleBill.necessary
#print axioms SingleBill.obstruction283
