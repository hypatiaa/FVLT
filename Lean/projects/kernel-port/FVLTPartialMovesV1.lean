import FVLTCoordinateEquivalenceV1

/-! Distinct-colour partial updates commute, including refused boundary moves. -/
namespace FVLT.PartialMovesV1
open ColoredMovesV1
variable {I : Type*} [DecidableEq I] {cap : I → ℕ}

theorem raise_test_other (x : Vertex cap) (i j : I) (hi : CanRaise x i) (hji : j≠i) :
    CanRaise (raise x i hi) j ↔ CanRaise x j := by simp [CanRaise,raise,rawRaise,hji]

theorem lower_test_other (x : Vertex cap) (i j : I) (hi : CanLower x i) (hji : j≠i) :
    CanLower (lower x i hi) j ↔ CanLower x j := by simp [CanLower,lower,rawLower,hji]

theorem raise_preserves_lower_test (x : Vertex cap) (i j : I) (hi : CanRaise x i) (hji : j≠i) :
    CanLower (raise x i hi) j ↔ CanLower x j := by simp [CanLower,raise,rawRaise,hji]

theorem lower_preserves_raise_test (x : Vertex cap) (i j : I) (hi : CanLower x i) (hji : j≠i) :
    CanRaise (lower x i hi) j ↔ CanRaise x j := by simp [CanRaise,lower,rawLower,hji]

theorem raise_partial_commute (x : Vertex cap) (i j : I) (hij : i≠j) :
    (raise? x i).bind (fun y => raise? y j) =
      (raise? x j).bind (fun y => raise? y i) := by
  by_cases hi : CanRaise x i <;> by_cases hj : CanRaise x j
  · have h1 := (raise_test_other x i j hi (Ne.symm hij)).mpr hj
    have h2 := (raise_test_other x j i hj hij).mpr hi
    simpa only [raise?,show x.value i<cap i from hi,show x.value j<cap j from hj,
      show (raise x i hi).value j<cap j from h1,show (raise x j hj).value i<cap i from h2,
      dite_true,Option.bind_some] using congrArg some (raise_commute x i j hi hj hij)
  · have hn : ¬ CanRaise (raise x i hi) j := by rwa [raise_test_other x i j hi (Ne.symm hij)]
    simp only [raise?,show x.value i<cap i from hi,show ¬ x.value j<cap j from hj,
      show ¬ (raise x i hi).value j<cap j from hn,dite_true,dite_false,Option.bind_some,Option.bind_none]
  · have hn : ¬ CanRaise (raise x j hj) i := by rwa [raise_test_other x j i hj hij]
    simp only [raise?,show ¬ x.value i<cap i from hi,show x.value j<cap j from hj,
      show ¬ (raise x j hj).value i<cap i from hn,dite_true,dite_false,Option.bind_some,Option.bind_none]
  · simp only [raise?,show ¬ x.value i<cap i from hi,show ¬ x.value j<cap j from hj,
      dite_false,Option.bind_none]

theorem lower_partial_commute (x : Vertex cap) (i j : I) (hij : i≠j) :
    (lower? x i).bind (fun y => lower? y j) =
      (lower? x j).bind (fun y => lower? y i) := by
  by_cases hi : CanLower x i <;> by_cases hj : CanLower x j
  · have h1 := (lower_test_other x i j hi (Ne.symm hij)).mpr hj
    have h2 := (lower_test_other x j i hj hij).mpr hi
    simpa only [lower?,show 0<x.value i from hi,show 0<x.value j from hj,
      show 0<(lower x i hi).value j from h1,show 0<(lower x j hj).value i from h2,
      dite_true,Option.bind_some] using congrArg some (lower_commute x i j hi hj hij)
  · have hn : ¬ CanLower (lower x i hi) j := by rwa [lower_test_other x i j hi (Ne.symm hij)]
    simp only [lower?,show 0<x.value i from hi,show ¬ 0<x.value j from hj,
      show ¬ 0<(lower x i hi).value j from hn,dite_true,dite_false,Option.bind_some,Option.bind_none]
  · have hn : ¬ CanLower (lower x j hj) i := by rwa [lower_test_other x j i hj hij]
    simp only [lower?,show ¬ 0<x.value i from hi,show 0<x.value j from hj,
      show ¬ 0<(lower x j hj).value i from hn,dite_true,dite_false,Option.bind_some,Option.bind_none]
  · simp only [lower?,show ¬ 0<x.value i from hi,show ¬ 0<x.value j from hj,
      dite_false,Option.bind_none]

theorem lower_raise_partial_commute (x : Vertex cap) (i j : I) (hij : i≠j) :
    (lower? x i).bind (fun y => raise? y j) =
      (raise? x j).bind (fun y => lower? y i) := by
  by_cases hi : CanLower x i <;> by_cases hj : CanRaise x j
  · have h1 := (lower_preserves_raise_test x i j hi (Ne.symm hij)).mpr hj
    have h2 := (raise_preserves_lower_test x j i hj hij).mpr hi
    simp only [lower?,raise?,show 0<x.value i from hi,show x.value j<cap j from hj,
      show (lower x i hi).value j<cap j from h1,show 0<(raise x j hj).value i from h2,
      dite_true,Option.bind_some]
    congr 1
    apply vertex_ext
    intro k
    exact congrFun (rawRaise_rawLower_commute x.value i j hij) k
  · have hn : ¬ CanRaise (lower x i hi) j := by rwa [lower_preserves_raise_test x i j hi (Ne.symm hij)]
    simp only [lower?,raise?,show 0<x.value i from hi,show ¬ x.value j<cap j from hj,
      show ¬ (lower x i hi).value j<cap j from hn,dite_true,dite_false,Option.bind_some,Option.bind_none]
  · have hn : ¬ CanLower (raise x j hj) i := by rwa [raise_preserves_lower_test x j i hj hij]
    simp only [lower?,raise?,show ¬ 0<x.value i from hi,show x.value j<cap j from hj,
      show ¬ 0<(raise x j hj).value i from hn,dite_true,dite_false,Option.bind_some,Option.bind_none]
  · simp only [lower?,raise?,show ¬ 0<x.value i from hi,show ¬ x.value j<cap j from hj,
      dite_false,Option.bind_none]

end FVLT.PartialMovesV1
