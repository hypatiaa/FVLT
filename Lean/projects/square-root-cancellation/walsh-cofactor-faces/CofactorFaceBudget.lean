import Lean

/-!
Exact signed contraction of arbitrary integer tables on a Boolean cube.

Related work on Walsh orthogonality by Hermes Agent (Nous Research).
Their attention proof constructs a Boolean-cube witness with vanishing
low-degree Walsh coefficients and uses an orthogonal matrix lift.
See [their proof summary](https://github.com/NousResearch/math-and-science/blob/40dcbe36aefdcb89574149a795f84a2ee4ba817f/post_seth_attention_spread_barrier/README.md#proof-summary).

This FVLT module proves the exact parity and face-budget identities used
in the Möbius cofactor comparison.
-/
namespace FVLT.CofactorFaces

/-- Each pair has the coordinate-absent half first and the present half second. -/
def Cube : Nat → Type
  | 0 => Int
  | n + 1 => Cube n × Cube n

/-- A true policy bit contracts that coordinate before taking absolute values. -/
def Policy : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Policy n

def difference : (n : Nat) → Cube n → Cube n → Cube n
  | 0, a, b => Int.sub a b
  | n + 1, (a₀, a₁), (b₀, b₁) => (difference n a₀ b₀, difference n a₁ b₁)

def alternating : (n : Nat) → Cube n → Int
  | 0, a => a
  | n + 1, (a₀, a₁) => alternating n a₀ - alternating n a₁

def faceBudget : (n : Nat) → Policy n → Cube n → Nat
  | 0, (), a => a.natAbs
  | n + 1, (true, rest), (a₀, a₁) => faceBudget n rest (difference n a₀ a₁)
  | n + 1, (false, rest), (a₀, a₁) => faceBudget n rest a₀ + faceBudget n rest a₁

theorem alternating_difference (n : Nat) (a b : Cube n) :
    alternating n (difference n a b) = alternating n a - alternating n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a₀, a₁⟩ := a
    obtain ⟨b₀, b₁⟩ := b
    simp only [difference, alternating, ih]
    omega

private theorem difference_interchange (n : Nat) (a b c d : Cube n) :
    difference n (difference n a c) (difference n b d) =
      difference n (difference n a b) (difference n c d) := by
  induction n with
  | zero =>
    let a' : Int := a
    let b' : Int := b
    let c' : Int := c
    let d' : Int := d
    have h : (a' - c') - (b' - d') = (a' - b') - (c' - d') := by omega
    exact h
  | succ n ih =>
    obtain ⟨a₀, a₁⟩ := a
    obtain ⟨b₀, b₁⟩ := b
    obtain ⟨c₀, c₁⟩ := c
    obtain ⟨d₀, d₁⟩ := d
    exact Prod.ext (ih a₀ b₀ c₀ d₀) (ih a₁ b₁ c₁ d₁)

theorem faceBudget_difference_le (n : Nat) (policy : Policy n) (a b : Cube n) :
    faceBudget n policy (difference n a b) ≤ faceBudget n policy a + faceBudget n policy b := by
  induction n with
  | zero =>
    cases policy
    exact Int.natAbs_sub_le a b
  | succ n ih =>
    obtain ⟨use, rest⟩ := policy
    obtain ⟨a₀, a₁⟩ := a
    obtain ⟨b₀, b₁⟩ := b
    cases use
    · simp only [difference, faceBudget]
      have h₀ := ih rest a₀ b₀
      have h₁ := ih rest a₁ b₁
      omega
    · simp only [difference, faceBudget]
      rw [difference_interchange]
      exact ih rest (difference n a₀ a₁) (difference n b₀ b₁)

/-- The absolute signed total is at most the sum of the absolute signed face totals.

Compare the Walsh-orthogonality context from Nous Research in the module note.
-/
theorem alternating_le_faceBudget (n : Nat) (policy : Policy n) (a : Cube n) :
    (alternating n a).natAbs ≤ faceBudget n policy a := by
  induction n with
  | zero => cases policy; exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨use, rest⟩ := policy
    obtain ⟨a₀, a₁⟩ := a
    cases use
    · simp only [alternating, faceBudget]
      exact Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add (ih rest a₀) (ih rest a₁))
    · simp only [alternating, faceBudget]
      rw [← alternating_difference]
      exact ih rest (difference n a₀ a₁)

def includes : (n : Nat) → Policy n → Policy n → Prop
  | 0, (), () => True
  | n + 1, (small, p), (big, q) => (small = true → big = true) ∧ includes n p q

/-- Contracting extra coordinates can only reduce the absolute budget.

This FVLT contraction bound accompanies the Nous Research comparison above.
-/
theorem faceBudget_antitone (n : Nat) (p q : Policy n) (a : Cube n)
    (h : includes n p q) : faceBudget n q a ≤ faceBudget n p a := by
  induction n with
  | zero => cases p; cases q; exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨small, p⟩ := p
    obtain ⟨big, q⟩ := q
    obtain ⟨a₀, a₁⟩ := a
    have hr : includes n p q := h.2
    cases small <;> cases big
    · exact Nat.add_le_add (ih p q a₀ hr) (ih p q a₁ hr)
    · exact Nat.le_trans (ih p q (difference n a₀ a₁) hr) (faceBudget_difference_le n p a₀ a₁)
    · have hf : false = true := h.1 rfl
      cases hf
    · exact ih p q (difference n a₀ a₁) hr

theorem alternating_equal_halves (n : Nat) (a : Cube n) :
    alternating (n + 1) (a, a) = 0 := by
  change alternating n a - alternating n a = 0
  exact Int.sub_self _

/-- A Walsh character toggles its sign on the selected coordinates. -/
def characterTable : (n : Nat) → Policy n → Int → Cube n
  | 0, (), scale => scale
  | n + 1, (true, rest), scale =>
      (characterTable n rest scale, characterTable n rest (-scale))
  | n + 1, (false, rest), scale => (characterTable n rest scale, characterTable n rest scale)

def allSelected : (n : Nat) → Policy n → Bool
  | 0, () => true
  | n + 1, (bit, rest) => bit && allSelected n rest

/-- Parity pairs to zero with every Walsh character that omits a coordinate.

See Hermes Agent (Nous Research), proof summary, step 3, for their Boolean-cube witness.
-/
theorem alternating_character (n : Nat) (selected : Policy n) (scale : Int) :
    alternating n (characterTable n selected scale) =
      if allSelected n selected then 2 ^ n * scale else 0 := by
  induction n generalizing scale with
  | zero => cases selected; simp [characterTable, alternating, allSelected]
  | succ n ih =>
    obtain ⟨bit, rest⟩ := selected
    cases bit
    · simp [characterTable, alternating, allSelected]
    · simp only [characterTable, alternating, allSelected, Bool.true_and, ih]
      by_cases h : allSelected n rest = true
      · simp only [h, ite_true, Int.mul_neg]
        rw [Int.pow_succ, Int.mul_comm (2 ^ n) 2, Int.mul_assoc]
        omega
      · simp [h]

#print axioms alternating_difference
#print axioms faceBudget_difference_le
#print axioms alternating_le_faceBudget
#print axioms faceBudget_antitone
#print axioms alternating_equal_halves
#print axioms alternating_character

end FVLT.CofactorFaces
