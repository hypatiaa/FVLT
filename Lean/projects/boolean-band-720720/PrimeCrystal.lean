import ClippedFaces

namespace FVLT.ClippedFaces720720

/-- The four independent colors of the prime crystal. -/
abbrev Color := Fin 4

def bit (i : Color) (v : Vertex) : Bool := v.val.testBit i.val

def prime (i : Color) : ℕ := ![5,7,11,13] i

/-- Kashiwara's `f_i` takes the highest vertex on a two-vertex color string
to the lowest one. In exponent coordinates this adds the prime. -/
def crystalF (i : Color) (v : Vertex) : Option Vertex :=
  if bit i v then none else some (Fin.ofNat 16 (v.val + 2^i.val))

/-- Kashiwara's `e_i` reverses `f_i` on the same color string. -/
def crystalE (i : Color) (v : Vertex) : Option Vertex :=
  if bit i v then some (Fin.ofNat 16 (v.val - 2^i.val)) else none

/-- The i-component of the crystal weight. The other colors are separate
copies of the two-vertex A₁ crystal. -/
def weight (i : Color) (v : Vertex) : ℤ := if bit i v then -1 else 1

theorem crystal_e_f_inverse :
    ∀ (i : Color) (u v : Vertex), crystalF i u = some v ↔ crystalE i v = some u := by
  decide

theorem crystal_f_is_prime_step :
    ∀ (i : Color) (u v : Vertex), crystalF i u = some v →
      divisor v = prime i * divisor u ∧ degree v = degree u + 1 := by
  decide

/-- Lowering the crystal weight in one color leaves all other components
unchanged. A raising exponent therefore lowers the Kashiwara weight. -/
theorem crystal_f_weight :
    ∀ (i j : Color) (u v : Vertex), crystalF i u = some v →
      weight j v = weight j u - (if i = j then 2 else 0) := by
  decide

/-- Divisor Möbius parity reverses along every crystal color edge. -/
theorem crystal_f_flips_moebius {i : Color} {u v : Vertex}
    (h : crystalF i u = some v) :
    ArithmeticFunction.moebius (divisor v) = -ArithmeticFunction.moebius (divisor u) := by
  rw [divisor_moebius, divisor_moebius, (crystal_f_is_prime_step i u v h).2, pow_succ, mul_neg_one]

/-- The dyadic band never contains both ends of a Kashiwara color edge. -/
theorem no_crystal_edge_in_clip {X m : ℕ} {i : Color} {u v : Vertex}
    (hu : active X m u) (hv : active X m v) : crystalF i u ≠ some v := by
  intro h
  have hdegree := (crystal_f_is_prime_step i u v h).2
  have hsame := active_same_degree hu hv
  omega

#print axioms crystal_e_f_inverse
#print axioms crystal_f_is_prime_step
#print axioms crystal_f_weight
#print axioms crystal_f_flips_moebius
#print axioms no_crystal_edge_in_clip

end FVLT.ClippedFaces720720
