import RankPair
open Garcia.DivRows LiftVernier
namespace FourRanks
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000
theorem window :
    5005*5005 ≤ 3*8350009 ∧ 3*8350009 < 5006*5006 ∧
    2*8350009 < 4999*4999 ∧ mu 4999 ≠ 0 ∧
    ([5000,5001,5002,5003,5004,5005].filter fun e => mu e != 0) = [5003,5005] ∧
    omegaCount 5003 = 1 ∧ omegaCount 5005 = 4 ∧
    clock 8350009 4999 5003 = 2 ∧ clock 8350009 4999 5005 = 2 ∧
    mu 5003 + mu 5005 = 0 := by decide +kernel
open DirectTail RankPair
theorem oddGap (x d e f k : Nat) (hd : d ∈ ds x) (he : e ∈ ds x) (hf : f ∈ ds x)
    (rank : omegaCount e = omegaCount f + (2*k+1))
    (phase : clock x d e = clock x d f) (i : Nat) (hi : i < 36) :
    unitAt x d e i + unitAt x d f i = 0 := by
  have nz (a : Nat) (h : a ∈ ds x) : mu a ≠ 0 := by
    simpa using (List.mem_filter.mp h).2
  have opp : mu e = -mu f := by
    rw [signOf e (nz e he),signOf f (nz f hf),rank,Int.pow_add,Int.pow_succ,Int.pow_mul]
    simp [show (-1:Int)^2 = 1 by decide,Int.one_pow]
  unfold unitAt Reflected.delta Reflected.foldQ
  have cap : clock x d f < 72 := Nat.mod_lt _ (by decide)
  rcases HeightBand.good d x hd with a|a <;> rcases HeightBand.good f x hf with b|b <;>
    simp [opp,phase,a,b] <;> grind only
#print axioms oddGap
#print axioms window
end FourRanks

