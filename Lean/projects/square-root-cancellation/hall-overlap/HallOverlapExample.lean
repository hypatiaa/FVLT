import OverlappingHallCuts

/-! The X = 3000 FVLT certificate found by Ergo in Mica's Hermes session. -/

namespace FVLT.HallOverlapExample

open Finset

structure Shell where
  left : ℕ
  right : ℕ
  rank : ℕ
  deriving DecidableEq

def Shell.product (s : Shell) : ℕ := s.left * s.right

def cutoff : ℕ := 3000
def radiusNumerator : ℕ := 3974403000
def radiusDenominator : ℕ := 1000000

/-- Exact squared-center distance test used by LongCoreCharge. -/
def near (x y : ℕ) (numerator : ℕ := radiusNumerator) : Bool :=
  let a := min x y
  let b := max x y
  let residual := (b - a) * radiusDenominator - numerator
  decide (residual ^ 2 ≤ 4 * a * radiusDenominator * numerator)

def edge (p n : Shell) : Bool :=
  decide (p.rank = n.rank ∨ (p.rank = 4 ∧ (n.rank = 2 ∨ n.rank = 6)) ∨
    (p.rank = 8 ∧ (n.rank = 6 ∨ n.rank = 10)) ∨ (p.rank = 10 ∧ n.rank = 8)) &&
    near p.product n.product

def shared : Shell := ⟨2267, 2269, 2⟩

def demandA : Finset Shell :=
  {⟨1735, 1739, 4⟩, ⟨1765, 1769, 4⟩, ⟨1793, 1795, 4⟩, ⟨1817, 1819, 4⟩,
  ⟨1837, 1841, 4⟩, ⟨1891, 1895, 4⟩, ⟨1915, 1919, 4⟩, ⟨1921, 1927, 4⟩,
  ⟨1937, 1939, 4⟩, ⟨1943, 1945, 4⟩, ⟨1961, 1963, 4⟩, ⟨1967, 1969, 4⟩,
  ⟨1981, 1985, 4⟩, ⟨2041, 2045, 4⟩, ⟨2047, 2051, 4⟩, ⟨2101, 2105, 4⟩,
  ⟨2117, 2119, 4⟩, ⟨2155, 2159, 4⟩, ⟨2167, 2171, 4⟩, ⟨2173, 2177, 4⟩,
  ⟨2191, 2195, 4⟩, ⟨2215, 2219, 4⟩}

def demandB : Finset Shell :=
  {⟨2317, 2321, 4⟩, ⟨2323, 2327, 4⟩, ⟨2359, 2363, 4⟩, ⟨2453, 2455, 4⟩,
  ⟨2489, 2491, 4⟩, ⟨2495, 2497, 4⟩, ⟨2507, 2509, 4⟩, ⟨2513, 2515, 4⟩,
  ⟨2561, 2563, 4⟩, ⟨2567, 2569, 4⟩}

def neighborsA : Finset Shell :=
  {⟨1697, 1699, 2⟩, ⟨1729, 1733, 4⟩, ⟨1771, 1777, 4⟩, ⟨1787, 1789, 2⟩,
  ⟨1867, 1871, 2⟩, ⟨1873, 1877, 2⟩, ⟨1885, 1889, 4⟩, ⟨1931, 1933, 2⟩,
  ⟨1949, 1951, 2⟩, ⟨1973, 1979, 2⟩, ⟨1993, 1997, 2⟩, ⟨1999, 2003, 2⟩,
  ⟨2015, 2017, 4⟩, ⟨2035, 2039, 4⟩, ⟨2063, 2065, 4⟩, ⟨2083, 2087, 2⟩,
  ⟨2089, 2093, 4⟩, ⟨2111, 2113, 2⟩, ⟨2131, 2135, 4⟩, ⟨2137, 2141, 2⟩,
  ⟨2207, 2213, 2⟩, ⟨2237, 2239, 2⟩, ⟨2267, 2269, 2⟩}

def neighborsB : Finset Shell :=
  {⟨2267, 2269, 2⟩, ⟨2293, 2297, 2⟩, ⟨2341, 2345, 4⟩, ⟨2347, 2351, 2⟩,
  ⟨2371, 2377, 2⟩, ⟨2381, 2383, 2⟩, ⟨2387, 2389, 4⟩, ⟨2399, 2405, 4⟩,
  ⟨2465, 2467, 4⟩, ⟨2549, 2551, 2⟩, ⟨2555, 2557, 4⟩}

def mergedDemand : Finset Shell :=
  {⟨1735, 1739, 4⟩, ⟨1765, 1769, 4⟩, ⟨1793, 1795, 4⟩, ⟨1817, 1819, 4⟩,
  ⟨1837, 1841, 4⟩, ⟨1891, 1895, 4⟩, ⟨1915, 1919, 4⟩, ⟨1921, 1927, 4⟩,
  ⟨1937, 1939, 4⟩, ⟨1943, 1945, 4⟩, ⟨1961, 1963, 4⟩, ⟨1967, 1969, 4⟩,
  ⟨1981, 1985, 4⟩, ⟨2041, 2045, 4⟩, ⟨2047, 2051, 4⟩, ⟨2101, 2105, 4⟩,
  ⟨2117, 2119, 4⟩, ⟨2155, 2159, 4⟩, ⟨2167, 2171, 4⟩, ⟨2173, 2177, 4⟩,
  ⟨2191, 2195, 4⟩, ⟨2215, 2219, 4⟩, ⟨2317, 2321, 4⟩, ⟨2323, 2327, 4⟩,
  ⟨2359, 2363, 4⟩, ⟨2453, 2455, 4⟩, ⟨2489, 2491, 4⟩, ⟨2495, 2497, 4⟩,
  ⟨2507, 2509, 4⟩, ⟨2513, 2515, 4⟩, ⟨2561, 2563, 4⟩, ⟨2567, 2569, 4⟩}

def mergedNeighbors : Finset Shell :=
  {⟨1697, 1699, 2⟩, ⟨1729, 1733, 4⟩, ⟨1771, 1777, 4⟩, ⟨1787, 1789, 2⟩,
  ⟨1867, 1871, 2⟩, ⟨1873, 1877, 2⟩, ⟨1885, 1889, 4⟩, ⟨1931, 1933, 2⟩,
  ⟨1949, 1951, 2⟩, ⟨1973, 1979, 2⟩, ⟨1993, 1997, 2⟩, ⟨1999, 2003, 2⟩,
  ⟨2015, 2017, 4⟩, ⟨2035, 2039, 4⟩, ⟨2063, 2065, 4⟩, ⟨2083, 2087, 2⟩,
  ⟨2089, 2093, 4⟩, ⟨2111, 2113, 2⟩, ⟨2131, 2135, 4⟩, ⟨2137, 2141, 2⟩,
  ⟨2207, 2213, 2⟩, ⟨2237, 2239, 2⟩, ⟨2267, 2269, 2⟩, ⟨2293, 2297, 2⟩,
  ⟨2341, 2345, 4⟩, ⟨2347, 2351, 2⟩, ⟨2371, 2377, 2⟩, ⟨2381, 2383, 2⟩,
  ⟨2387, 2389, 4⟩, ⟨2399, 2405, 4⟩, ⟨2465, 2467, 4⟩, ⟨2549, 2551, 2⟩,
  ⟨2555, 2557, 4⟩}

theorem exact_certificate_sets :
    Disjoint demandA demandB ∧
    demandA ∪ demandB = mergedDemand ∧
    neighborsA ∪ neighborsB = mergedNeighbors ∧
    neighborsA ∩ neighborsB = {shared} := by
  decide

theorem shared_neighbor_edges :
    edge ⟨2215, 2219, 4⟩ shared = true ∧
    edge ⟨2317, 2321, 4⟩ shared = true ∧
    near 4915085 5377757 (16 * radiusNumerator) = true := by
  decide

def deficit (demand supply : Finset Shell) : ℤ :=
  (demand.card : ℤ) - supply.card

theorem exact_certificate_counts :
    demandA.card = 22 ∧ neighborsA.card = 23 ∧
    demandB.card = 10 ∧ neighborsB.card = 11 ∧
    mergedDemand.card = 32 ∧ mergedNeighbors.card = 33 := by
  decide

theorem one_neighbor_changes_cut_deficit :
    deficit demandA neighborsA = -1 ∧ deficit demandB neighborsB = -1 ∧
    deficit (demandA ∪ demandB) (neighborsA ∪ neighborsB) = -1 ∧
    deficit (demandA ∪ demandB) (neighborsA ∪ neighborsB) =
      deficit demandA neighborsA + deficit demandB neighborsB + 1 := by
  decide

/-- The same correction as the generic atlas Hall identity, with no outside
demand and two rows. -/
theorem instance_of_atlas_overlap_charge :
    OverlappingHallCuts.cutDeficit univ
      (fun b : Bool => if b then neighborsB else neighborsA) ∅ 0
      (fun b : Bool => if b then (demandB.card : ℤ) else demandA.card) =
      deficit demandA neighborsA + deficit demandB neighborsB + 1 := by
  rw [OverlappingHallCuts.cutDeficit_eq_overlap_charge]
  decide

/-! Rebuild the shell graph from the same band and pairing rule. For this
fixture the low-rank interior supplies the selected positives. The Lean
check evaluates their complete neighborhoods over the band's negatives. -/

def factors (q : ℕ) : List ℕ := q.primeFactorsList

def paired : List (ℕ × ℕ) :=
  let squarefree := (List.range cutoff).map (· + 1) |>.filter
    (fun q => decide (q.Coprime 6) && decide ((factors q).Nodup))
  let rec takePairs : List ℕ → List (ℕ × ℕ)
    | q :: r :: rest => (q, r) :: takePairs rest
    | _ => []
  takePairs squarefree

def bandShells (parity : ℕ) : List Shell :=
  paired.filterMap fun (q, r) =>
    let qrank := (factors q).length
    let rrank := (factors r).length
    if cutoff < 2 * q ∧ qrank % 2 = parity ∧ rrank % 2 = parity then
      some ⟨q, r, qrank + rrank - 2 * (factors (q.gcd r)).length⟩
    else none

def interior (a b : ℕ) : Finset Shell :=
  ((bandShells 0).filter fun s =>
    decide (a ≤ s.product ∧ s.product ≤ b ∧ (s.rank = 2 ∨ s.rank = 4 ∨ s.rank = 6))).toFinset

def actualNeighbors (demand : Finset Shell) : Finset Shell :=
  ((bandShells 1).filter fun n => decide (demand.filter (fun p => edge p n = true)).Nonempty).toFinset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem rebuilt_core_demands :
    interior 3017165 4915085 = demandA ∧
    interior 5377757 6594623 = demandB ∧
    interior 3017165 6594623 = mergedDemand := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem rebuilt_core_neighbors :
    actualNeighbors demandA = neighborsA ∧
    actualNeighbors demandB = neighborsB ∧
    actualNeighbors mergedDemand = mergedNeighbors := by
  decide +kernel

#print axioms exact_certificate_sets
#print axioms shared_neighbor_edges
#print axioms instance_of_atlas_overlap_charge
#print axioms rebuilt_core_demands
#print axioms rebuilt_core_neighbors

end FVLT.HallOverlapExample
