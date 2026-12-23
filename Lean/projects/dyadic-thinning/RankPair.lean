import HeightBand
open Reflected DirectTail LiftVernier Garcia.DivRows
namespace RankPair
def unitAt (x d e i : Nat) := delta (foldQ x d e) i
theorem flip (x d e f : Nat) (hd : d ∈ ds x) (he : e ∈ ds x) (hf : f ∈ ds x)
    (rank : omegaCount e = omegaCount f + 1)
    (phase : clock x d e = clock x d f) (i : Nat) (hi36 : i < 36) :
    unitAt x d e i + unitAt x d f i = 0 := by
  have nz (a : Nat) (h : a ∈ ds x) : mu a ≠ 0 := by
    simpa using (List.mem_filter.mp h).2
  have opp : mu e = -mu f := by
    rw [signOf e (nz e he),signOf f (nz f hf),rank,Int.pow_succ]; simp
  unfold unitAt delta foldQ
  have cap : clock x d f < 72 := Nat.mod_lt _ (by decide)
  have h1 := HeightBand.good d x hd
  have h2 := HeightBand.good f x hf
  rcases h1 with a|a <;> rcases h2 with b|b <;> simp [opp,phase,a,b] <;> grind only
theorem sameBand (x d e f : Nat) (hx : 2 ≤ x) (hd : d ∈ ds x) (he : e ∈ ds x)
    (hf : f ∈ ds x) (hi : 2*x < d*d) (de : d < e) (df : d < f)
    (rank : omegaCount e = omegaCount f + 1) (i : Nat) (hi36 : i < 36) :
    unitAt x d e i + unitAt x d f i = 0 :=
  flip x d e f hd he hf rank
    ((HeightBand.zone x d e hx hi he de).2.trans (HeightBand.zone x d f hx hi hf df).2.symm) i hi36
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem example457 : hgt 457 = 37 ∧ 31 ∈ ds 457 ∧ 2*457 < 31*31 ∧
    (ds 457).filter (eligible 457 31) = [35,37] ∧
    omegaCount 35 = omegaCount 37 + 1 ∧ cost (phases 457 31) = 0 := by decide +kernel
theorem antichain (x d e f : Nat) (hi : 2*x < d*d) (de : d < e)
    (ef : e < f) (fh : f ≤ hgt x) : ¬ e ∣ f := by
  rintro ⟨k,rfl⟩
  have hk : 2 ≤ k := by
    by_cases h : k = 0
    · simp [h] at ef
    by_cases g : k = 1
    · simp [g] at ef
    omega
  have h : hgt x * hgt x ≤ 3*x := height _ _
  have t : 2*d ≤ hgt x := by
    have := Nat.mul_le_mul (Nat.le_of_lt de) hk
    omega
  have a := Nat.mul_le_mul t t
  rw [Nat.mul_mul_mul_comm] at a
  omega
theorem lanes (a b c : Nat) :
    let p := min a b
    let q := min (b-p) c
    let leftover := a-p+(b-p-q)+(c-q)
    leftover = ((a:Int) - b + c).natAbs := by
  simp only
  omega
theorem fourLanes :
    (1:Int) - 0 + 0 - 1 = 0 ∧ min 1 0 + min 0 0 + min 0 1 = (0:Nat) := by decide
#print axioms antichain
#print axioms lanes
#print axioms fourLanes
#print axioms flip
#print axioms sameBand
#print axioms example457
end RankPair


