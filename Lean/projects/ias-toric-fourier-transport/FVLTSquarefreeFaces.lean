import FVLTDivisorAtlasV1
import SquarefreeFaces

namespace FVLT.SquarefreeFaces

open DivisorAtlasV1

/-- The squarefree part of the existing FVLT divisor poset. -/
abbrev FVLTSquarefreeDivisor (N : ℕ) := {d : Divisor N // Squarefree d.val}

def fvltSquarefreeDivisorIso (N : ℕ) : FVLTSquarefreeDivisor N ≃o SquarefreeDivisor N where
  toFun d := ⟨d.val.val, d.val.dvd_atom, d.property⟩
  invFun d := ⟨⟨d.value, d.dvd_shell⟩, d.squarefree⟩
  left_inv := by rintro ⟨⟨d, hd⟩, hs⟩; rfl
  right_inv := by rintro ⟨d, hd, hs⟩; rfl
  map_rel_iff' := Iff.rfl

/-- Real coordinate faces indexed by the squarefree FVLT divisors. -/
noncomputable def fvltSquarefreeFaceIso {N : ℕ} (hN : N ≠ 0) :
    FVLTSquarefreeDivisor N ≃o CoordinateFaces N :=
  (fvltSquarefreeDivisorIso N).trans (squarefreeDivisorOrderIsoFaces N hN)

theorem fvlt_moebius_face_sign {N : ℕ} (d e : FVLTSquarefreeDivisor N) (hde : d ≤ e) :
    ArithmeticFunction.moebius (e.val.val / d.val.val) =
      (-1 : ℤ) ^ (e.val.val.primeFactors \ d.val.val.primeFactors).card :=
  moebius_quotient_eq_sign d.property e.property hde

#print axioms fvltSquarefreeFaceIso
#print axioms fvlt_moebius_face_sign

end FVLT.SquarefreeFaces
