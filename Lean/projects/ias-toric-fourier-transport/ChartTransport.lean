import Std

/-!
Exact transport of finite Fourier sums in lifted turn coordinates.
The character can be any function of the turn, including the complex exponential.
-/

namespace FVLT.ToricChartTransport

universe uA uB uCoeff uTurn uValue

/-- Each entry carries an address and its own coefficient, with no sign
restriction on the coefficient. Repeated addresses are allowed. -/
def finiteFourier {Address : Type uA} {Coeff : Type uCoeff} {Turn : Type uTurn}
    {Value : Type uValue} [Zero Value] [Add Value]
    (weight : Coeff → Value → Value) (character : Turn → Value)
    (phase : Address → Turn) (terms : List (Address × Coeff)) : Value :=
  terms.foldr (fun (address, coeff) sum => weight coeff (character (phase address)) + sum) 0

/-- Replace only the address of each entry. -/
def transportTerms {A : Type uA} {B : Type uB} {Coeff : Type uCoeff}
    (forward : A → B) (terms : List (A × Coeff)) :
    List (B × Coeff) :=
  terms.map fun (address, coeff) => (forward address, coeff)

/-- Precompose the phase with the inverse chart map. For a linear chart on a
lattice this is the inverse-transpose action on its dual. -/
def transportPhase {A : Type uA} {B : Type uB} {Turn : Type uTurn}
    (backward : B → A) (phase : A → Turn) :
    B → Turn :=
  phase ∘ backward

/-- Equality of turns term by term gives equality of the complete weighted
finite sums. Concrete phase coordinates can be used on either chart. -/
theorem finiteFourier_transport_of_phase_eq {A : Type uA} {B : Type uB}
    {Coeff : Type uCoeff} {Turn : Type uTurn} {Value : Type uValue} [Zero Value] [Add Value]
    (weight : Coeff → Value → Value) (character : Turn → Value)
    (forward : A → B) (oldPhase : A → Turn) (newPhase : B → Turn)
    (hphase : ∀ a, newPhase (forward a) = oldPhase a) (terms : List (A × Coeff)) :
    finiteFourier weight character newPhase (transportTerms forward terms) =
      finiteFourier weight character oldPhase terms := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
    rcases term with ⟨address, coeff⟩
    change
      weight coeff (character (newPhase (forward address))) +
          finiteFourier weight character newPhase (transportTerms forward rest) =
        weight coeff (character (oldPhase address)) +
          finiteFourier weight character oldPhase rest
    rw [hphase, ih]

/-- Move the addresses forward and the phase by inverse precomposition.
It suffices to have a left inverse on the original address space. -/
theorem finiteFourier_transport {A : Type uA} {B : Type uB} {Coeff : Type uCoeff}
    {Turn : Type uTurn} {Value : Type uValue} [Zero Value] [Add Value]
    (weight : Coeff → Value → Value) (character : Turn → Value)
    (forward : A → B) (backward : B → A)
    (left_inverse : ∀ a, backward (forward a) = a)
    (phase : A → Turn) (terms : List (A × Coeff)) :
    finiteFourier weight character (transportPhase backward phase)
        (transportTerms forward terms) =
      finiteFourier weight character phase terms :=
  finiteFourier_transport_of_phase_eq weight character forward phase (transportPhase backward phase)
    (fun a => congrArg phase (left_inverse a)) terms

/-- Laurent exponent triples. The fixture selects a nonnegative box. -/
abbrev Exponent := Int × Int × Int

/-- Exact lifted rational turns. -/
abbrev Phase := Rat × Rat × Rat

def pair (exponent : Exponent) (phase : Phase) : Rat :=
  (exponent.1 : Rat) * phase.1 + (exponent.2.1 : Rat) * phase.2.1 +
    (exponent.2.2 : Rat) * phase.2.2

/-- The blowup chart x = u, y = u*v, with the third coordinate fixed. -/
def blowupExponents : Exponent → Exponent
  | (i, j, k) => (i + j, j, k)

def inverseBlowupExponents : Exponent → Exponent
  | (i, j, k) => (i - j, j, k)

def blowupPhase : Phase → Phase
  | (a, b, c) => (a, b - a, c)

def inverseBlowupPhase : Phase → Phase
  | (a, b, c) => (a, b + a, c)

theorem left_inverse_blowupExponents (e : Exponent) :
    inverseBlowupExponents (blowupExponents e) = e := by
  rcases e with ⟨i, j, k⟩
  simp [blowupExponents, inverseBlowupExponents, Int.add_sub_cancel]

theorem left_inverse_blowupPhase (p : Phase) :
    inverseBlowupPhase (blowupPhase p) = p := by
  rcases p with ⟨a, b, c⟩
  simp only [blowupPhase, inverseBlowupPhase, Prod.mk.injEq, true_and, and_true]
  grind

theorem pair_blowup (e : Exponent) (p : Phase) :
    pair (blowupExponents e) (blowupPhase p) = pair e p := by
  rcases e with ⟨i, j, k⟩
  rcases p with ⟨a, b, c⟩
  simp only [pair, blowupExponents, blowupPhase, Rat.intCast_add]
  grind

theorem finiteFourier_blowup {Coeff : Type uCoeff} {Value : Type uValue} [Zero Value] [Add Value]
    (weight : Coeff → Value → Value) (character : Rat → Value)
    (phase : Phase) (terms : List (Exponent × Coeff)) :
    finiteFourier weight character (fun e => pair e (blowupPhase phase))
        (transportTerms blowupExponents terms) =
      finiteFourier weight character (fun e => pair e phase) terms :=
  finiteFourier_transport_of_phase_eq weight character blowupExponents
    (fun e => pair e phase) (fun e => pair e (blowupPhase phase))
    (fun e => pair_blowup e phase) terms

def box720 : List Exponent :=
  (List.range 5).flatMap fun i =>
    (List.range 3).flatMap fun j =>
      (List.range 2).map fun k => (Int.ofNat i, Int.ofNat j, Int.ofNat k)

def phaseGrid720 : List Phase :=
  (List.range 5).flatMap fun u =>
    (List.range 3).flatMap fun v =>
      (List.range 2).map fun w =>
        (Rat.ofInt (Int.ofNat u) / 5, Rat.ofInt (Int.ofNat v) / 3, Rat.ofInt (Int.ofNat w) / 2)

/-- This is the image of the grid in the new chart, retaining its indexing. -/
def transportedGrid720 : List Phase :=
  phaseGrid720.map blowupPhase

theorem box720_size : box720.length = 30 := by decide
theorem phaseGrid720_size : phaseGrid720.length = 30 := by decide
theorem transportedGrid720_size : transportedGrid720.length = 30 := by decide
theorem box720_nodup : box720.Nodup := by decide
theorem phaseGrid720_nodup : phaseGrid720.Nodup := by decide +kernel
theorem transportedGrid720_nodup : transportedGrid720.Nodup := by decide +kernel

theorem transportedGrid720_has_new_point :
    ((1 / 5, -(1 / 5), 0) : Phase) ∈ transportedGrid720 ∧
      ((1 / 5, 4 / 5, 0) : Phase) ∉ phaseGrid720 := by decide +kernel

/-- All 900 pairings follow from the exact turn identity. -/
theorem all_pairs720 :
    ∀ e ∈ box720, ∀ p ∈ phaseGrid720,
      pair (blowupExponents e) (blowupPhase p) = pair e p := by
  intro e _ p _
  exact pair_blowup e p

/-- For any signed assignment to the divisor addresses, the complete ordered
grid of weighted sums is preserved with the grid transported as a whole. -/
theorem finiteFourier_grid720 {Coeff : Type uCoeff} {Value : Type uValue} [Zero Value] [Add Value]
    (weight : Coeff → Value → Value) (character : Rat → Value)
    (coeff : Exponent → Coeff) :
    transportedGrid720.map (fun phase =>
      finiteFourier weight character (fun e => pair e phase)
        (transportTerms blowupExponents (box720.map fun e => (e, coeff e)))) =
    phaseGrid720.map (fun phase =>
      finiteFourier weight character (fun e => pair e phase)
        (box720.map fun e => (e, coeff e))) := by
  rw [transportedGrid720, List.map_map]
  apply List.map_congr_left
  intro phase _
  exact finiteFourier_blowup weight character phase (box720.map fun e => (e, coeff e))

end FVLT.ToricChartTransport

#print axioms FVLT.ToricChartTransport.finiteFourier_transport
#print axioms FVLT.ToricChartTransport.pair_blowup
#print axioms FVLT.ToricChartTransport.all_pairs720
#print axioms FVLT.ToricChartTransport.transportedGrid720_has_new_point
#print axioms FVLT.ToricChartTransport.finiteFourier_grid720
