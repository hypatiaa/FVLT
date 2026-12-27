import Locked
open Locked ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Anchor
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
def K := 16*1024^4
def InPacket (e : ℕ) := Squarefree e ∧ Nat.Coprime e 6 ∧
    1024^4 ≤ e ∧ e ≤ K ∧ 1031 < e ∧ K < 1031*e ∧
    tick K 1031 e = 64973878788 ∧ tick K 1031 e < e ∧
    ∀ f, tick K 1031 e = tick K 1031 f → Swap e f → e = f

theorem certify (e : ℕ) (l : List ℕ) (prod : l.prod = e)
    (hp : ∀ p ∈ l, Nat.Prime p) (hd : l.Nodup) (sm : ∀ p ∈ l, p ≤ 2048)
    (ok : Nat.Coprime e 6 ∧ 1024^4 ≤ e ∧ e ≤ K ∧ 1031 < e ∧ K < 1031*e ∧
      tick K 1031 e = 64973878788 ∧ tick K 1031 e < e) :
    InPacket e ∧ μ e = (-1)^l.length := by
  have eq := Nat.primeFactorsList_unique prod hp
  have ne : e ≠ 0 := by have := ok.2.2.2.1; omega
  have sf := (Nat.squarefree_iff_nodup_primeFactorsList ne).mpr (eq.nodup_iff.mp hd)
  refine ⟨⟨sf,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1,ok.2.2.2.2.2.2,?_⟩,?_⟩
  · intro f same edge
    refine isolated (y := 1024) (by decide) (by decide) ?_ ?_ same edge
    · rw [ok.2.2.2.2.2.1]; decide
    · intro p prime dv
      exact sm p (eq.mem_iff.mpr (Nat.mem_primeFactorsList'.mpr ⟨prime,dv,ne⟩))
  · rw [moebius_apply_of_squarefree sf, cardFactors_apply,eq.length_eq]

theorem isolatedCancellation :
    Nat.Prime 1031 ∧ InPacket 9240003908123 ∧ InPacket 9240003908135 ∧
    μ 9240003908123 + μ 9240003908135 = 0 := by
  have a := certify 9240003908123 [1733,1741,1747,1753] (by decide)
    (by simp; norm_num) (by decide) (by simp) (by decide +kernel)
  have b := certify 9240003908135 [5,7,11,13,17,19,37,179,863] (by decide)
    (by simp; norm_num) (by decide) (by simp) (by decide +kernel)
  refine ⟨by norm_num,a.1,b.1,?_⟩
  rw [a.2,b.2]
  decide
#print axioms isolatedCancellation
end Anchor
