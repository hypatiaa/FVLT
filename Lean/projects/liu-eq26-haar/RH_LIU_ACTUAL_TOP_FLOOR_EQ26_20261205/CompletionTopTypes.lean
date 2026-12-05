import TopPlaceIndex
import CompactIntegralCell

/-! The coefficient rings of the assembled floor are the original
finite completions and their valuation integer rings. -/

open NumberField Set Topology
open LiuGluedFactors Liu.TopPlaces
open scoped Matrix

namespace Liu.Eq26TopFloor

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

noncomputable section

variable (S : Finset (FinitePlace E)) (stable : ∀ w ∈ S, conjugatePlace w ∈ S)

/-- The scalar ring at one orbit is the product of its actual completions. -/
abbrev orbitCompletion (t : PlaceOrbit S stable) :=
  ∀ w : PlacesInOrbit S stable t, CompletionAt w.val.val

/-- Original local valuation integers, expressed in that same product. -/
def orbitIntegerRing (t : PlaceOrbit S stable) : Subring (orbitCompletion S stable t) :=
  productSubring (fun w : PlacesInOrbit S stable t =>
    (CompletionIntegers w.val.val).toSubring)

/-- The inclusion of the original coefficient field is determined place by place. -/
def orbitCompletionEmbedding (t : PlaceOrbit S stable) : E →+* orbitCompletion S stable t where
  toFun x w := FinitePlace.embedding w.val.val.maximalIdeal x
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' a b := funext fun _ => map_add _ a b
  map_mul' a b := funext fun _ => map_mul _ a b

/-- Liu's actual norm target in the regrouped factors is the same integer -N. -/
theorem orbitCompletionEmbedding_negNat (t : PlaceOrbit S stable) (N : ℕ) :
    orbitCompletionEmbedding S stable t (-(N : E)) =
      -(N : orbitCompletion S stable t) := by simp

theorem orbitIntegerRing_isOpen (t : PlaceOrbit S stable) :
    IsOpen (orbitIntegerRing S stable t : Set (orbitCompletion S stable t)) := by
  apply Liu.Eq26TopOrbit.productIntegerRing_open
  intro w
  exact Valued.isOpen_valuationSubring _

theorem orbitIntegerRing_isCompact (t : PlaceOrbit S stable)
    (hc : ∀ w : PlacesInOrbit S stable t,
      IsCompact ((CompletionIntegers w.val.val).toSubring : Set (CompletionAt w.val.val))) :
    IsCompact (orbitIntegerRing S stable t : Set (orbitCompletion S stable t)) :=
  Liu.Eq26TopOrbit.productIntegerRing_compact _ hc

end

#print axioms orbitCompletionEmbedding_negNat
#print axioms orbitIntegerRing_isOpen

end Liu.Eq26TopFloor
