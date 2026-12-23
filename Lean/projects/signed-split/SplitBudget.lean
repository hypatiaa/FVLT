import Init

def excess (l r q : Int) := (l+r)*(l+r)-q
def budget (l r q : Int) := 2*l*l + 2*r*r-q

theorem slack (l r q : Int) :
    budget l r q - excess l r q = (l-r)*(l-r) := by
  unfold budget excess
  grind

theorem positiveBound (l r q : Int) :
    (excess l r q).toNat ≤ (budget l r q).toNat := by
  have h := slack l r q
  have hsq : 0 ≤ (l-r)*(l-r) := by
    by_cases hp : 0 ≤ l-r
    · exact Int.mul_nonneg hp hp
    · have hn : 0 ≤ -(l-r) := by omega
      have he : -(l-r) * -(l-r) = (l-r)*(l-r) := by grind
      exact he ▸ Int.mul_nonneg hn hn
  omega

theorem equalityCase (l q : Int) : budget l l q = excess l l q := by
  have h := slack l l q
  simp at h
  omega

#print axioms slack
#print axioms positiveBound
#print axioms equalityCase
