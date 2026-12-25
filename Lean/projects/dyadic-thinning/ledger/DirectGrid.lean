import PacketParity
open Finset WindCap.Family WindCap.Gram
namespace Ledger
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
theorem directKept (p : I → Packet) (g : ℕ → ℕ) (e : Pairing (fold p g))
    (b c : Blocks n) :
    Y (rawGrid p g n) b c ≤ W (keptGrid p g e n) b c := by
  rw [grid p g e n]
  unfold Y W
  apply sum_le_sum
  intro i _
  simpa [total, width, signed, sum_add_distrib] using
    (WindCap.Family.square (signed (keptGrid p g e n) b c) i)
theorem mandatory (bills near far bound : ℕ)
    (full : near + far = bills) (cut : near ≤ bound) :
    bills - bound ≤ far := by omega
theorem finiteBudgets :
    10*11063488201+15*5963174650 ≤ 6*58803640057 ∧
    10*12829546725+15*7855099619 ≤ 6*69927745481 ∧
    10*20908129796+15*10345724936 ≤ 6*124045940321 ∧
    10*40292859198+15*20606153370 ≤ 6*202821320561 := by decide
#print axioms directKept
#print axioms mandatory
#print axioms finiteBudgets
end Ledger
