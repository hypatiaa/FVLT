import DualHallCut
import ClusterCollar
import RadiusCensusData

/-! Arithmetic for exact matching-and-cover counts exported by the native
policy-3 replay. The row checks do not rederive the graph or its maximum
matching in Lean. The general cut and cluster reductions live in the imports. -/

namespace FVLT.RadiusCensus

def positiveDeficit (r : Point) : Nat := r.pos - r.matched
def negativeDeficit (r : Point) : Nat := r.neg - r.matched
def spareSlots (r : Point) : Nat := max r.positiveSlots r.negativeSlots
def unmatchedWeight (r : Point) : Nat := 2 * (positiveDeficit r + negativeDeficit r) + r.boundary

def pointCheck (r : Point) : Bool :=
  decide (0 < r.cutoff ∧ r.budget ^ 2 ≤ r.cutoff ∧ r.cutoff < (r.budget + 1) ^ 2 ∧
    r.matched ≤ min r.pos r.neg ∧ r.boundary ≤ 2 ∧
    positiveDeficit r = r.positiveSlots ∧ negativeDeficit r = r.negativeSlots ∧
    unmatchedWeight r = r.weight)

def weightFailure (r : Point) : Bool := decide (r.budget < r.weight)
def slotFailure (r : Point) : Bool := decide (r.budget < spareSlots r)

theorem point_receipts : points.length = 40 ∧ points.all pointCheck = true := by decide

theorem weight_failure_cutoffs :
    (points.filter weightFailure).map Point.cutoff = [4500000, 5001000, 50000000] := by decide

theorem no_unit_slot_failure_in_points : points.filter slotFailure = [] := by decide

theorem exact_50m_radius_control :
    pointCheck narrow50m = true ∧ pointCheck wide50m = true ∧
    narrow50m.weight = 7879 ∧ wide50m.weight = 6975 ∧ wide50m.budget = 7071 ∧
    spareSlots narrow50m = 2122 ∧ spareSlots wide50m = 1896 ∧
    wide50m.matched - narrow50m.matched = 226 ∧
    wide50m.budget - wide50m.weight = 96 ∧
    (wide50m.budget - wide50m.weight) / 4 = 24 := by decide

def blockLength (r : Block) : Nat := r.last + 1 - r.first

def blockCheck (raw : List Block) (first : Nat) (pass : Bool) : Bool :=
  match raw with
  | [] => true
  | r :: rs =>
      decide (r.first = first ∧ r.first ≤ r.last ∧ r.undecided = 0 ∧
        r.pass = (if pass then blockLength r else 0) ∧
        r.fail = (if pass then 0 else blockLength r)) &&
      blockCheck rs (r.last + 1) pass

def windowCheck (w : Window) : Bool :=
  blockCheck w.blocks w.first w.pass &&
    decide (0 < w.den ∧ w.first ≤ w.last ∧
      (w.blocks.map blockLength).sum = w.last + 1 - w.first)

theorem window_coverage :
    windows.all windowCheck = true ∧
    ((windows.filter fun w => !w.pass).map fun w => w.last + 1 - w.first).sum = 1283 ∧
    ((windows.filter Window.pass).map fun w => w.last + 1 - w.first).sum = 1025 := by decide

theorem genuine_overlap_control :
    (10 : Int) - 14 = -4 ∧ (-13 : Int) + 13 - 4 = -4 := by decide

theorem point_50m_interior_obstruction :
    (-321 : Int) + 2088 = 1767 ∧ 1767 - (1615 : Int) = 152 ∧
    1767 + (50 : Int) = 1817 := by decide

theorem frozen_cut_radius_transition :
    interiorTargetGains = [(2, 35), (4, 143), (6, 95), (8, 68)] ∧
    (interiorTargetGains.map Prod.snd).sum = 341 ∧
    (fullTargetGains.map Prod.snd).sum = 361 ∧
    (1767 : Nat) - 341 = 1426 ∧ (1817 : Nat) - 361 = 1456 ∧
    highInteriorSourceRanks.length = 68 ∧
    highInteriorSourceRanks.all (fun row => decide (row.1 = 8 ∧ row.2 = [8])) = true := by
  decide

theorem critical_radius_receipt_bracket :
    transitionPoints.all (fun row => pointCheck row.point) = true ∧
    (transitionPoints.filter (fun row => row.numerator = 1236)).map (fun row => row.point.weight) =
      [7075] ∧
    (transitionPoints.filter (fun row => row.numerator = 1237)).map (fun row => row.point.weight) =
      [7071] := by decide

#print axioms point_receipts
#print axioms weight_failure_cutoffs
#print axioms no_unit_slot_failure_in_points
#print axioms exact_50m_radius_control
#print axioms window_coverage
#print axioms genuine_overlap_control
#print axioms point_50m_interior_obstruction
#print axioms frozen_cut_radius_transition
#print axioms critical_radius_receipt_bracket

end FVLT.RadiusCensus
