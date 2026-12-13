import FVLT.Prime

open IntermediateField Set
noncomputable section
namespace FVLT

def five : Unit ↪ Nat.Primes :=
  ⟨fun _ => ⟨5, by decide⟩, fun _ _ _ => Subsingleton.elim ..⟩

/-- The two rows encode 2 log 5 ± (18/25) π i. -/
def pair : Matrix (Option Unit) (Option Unit) ℚ :=
  Matrix.of fun i j => j.elim (i.elim (18/25) (fun _ => -18/25)) (fun _ => 2)

theorem pair_rank : pair.rank = 2 := by
  let B : Matrix (Option Unit) (Option Unit) ℚ := Matrix.of fun i j =>
    i.elim (j.elim (25/36) (fun _ => -25/36)) (fun _ => 1/4)
  have e : pair * B = 1 := by
    ext i j
    cases i <;> cases j <;>
      norm_num [Matrix.mul_apply, Fintype.sum_option, pair, B, Matrix.one_apply]
  have h := Matrix.rank_mul_le_left pair B
  rw [e, Matrix.rank_one] at h
  exact le_antisymm (by simpa using pair.rank_le_card_height) (by simpa using h)

theorem pair_trdeg (H : SchanuelBound) :
    Algebra.trdeg ℚ (adjoin ℚ (range (lifts pair (coords five)))) = 2 := by
  rw [prime_rank (of_schanuel H), pair_rank]
  norm_num

end FVLT
#print axioms FVLT.pair_trdeg
