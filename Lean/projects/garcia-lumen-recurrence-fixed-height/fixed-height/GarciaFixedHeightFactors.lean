import GarciaFixedHeightAssembly

namespace AtlasPairs.SupercharUnconditional.FixedHeight
open Finset
open scoped ArithmeticFunction.Moebius

/-- Untrusted factor lists become certificates only after checking the product and primality. -/
def mobiusOfList (ps : List ℕ) : ℤ := if ps.Nodup then (-1) ^ ps.length else 0

theorem mobiusOfList_eq {n : ℕ} {ps : List ℕ} (hn : n ≠ 0)
    (hprod : ps.prod = n) (hprimes : ∀ p ∈ ps, Nat.Prime p) :
    mobiusOfList ps = μ n := by
  have hp := Nat.primeFactorsList_unique hprod hprimes
  have hs : Squarefree n ↔ ps.Nodup :=
    (Nat.squarefree_iff_nodup_primeFactorsList hn).trans hp.nodup_iff.symm
  by_cases h : ps.Nodup
  · rw [mobiusOfList, if_pos h, ArithmeticFunction.moebius_apply_of_squarefree (hs.mpr h),
      ArithmeticFunction.cardFactors_apply, hp.length_eq]
  · rw [mobiusOfList, if_neg h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree (mt hs.mp h)]

theorem factorList_toFinset {n : ℕ} {ps : List ℕ} (hprod : ps.prod = n)
    (hprimes : ∀ p ∈ ps, Nat.Prime p) : ps.toFinset = n.primeFactors := by
  have hp := Nat.primeFactorsList_unique hprod hprimes
  ext p
  simpa only [Nat.primeFactors, List.mem_toFinset] using (hp.mem_iff (a := p))

def weightIVOfList (S : ℤ) (n : ℕ) (ps : List ℕ) : IV :=
  rat S
    (if 1 ≤ n ∧ n.Coprime 6 then mobiusOfList ps * ∏ p ∈ ps.toFinset, (p : ℤ) else 0)
    (∏ p ∈ ps.toFinset, ((p : ℤ) + 1))

theorem weightIVOfList_eq (S : ℤ) {n : ℕ} {ps : List ℕ} (hn : n ≠ 0)
    (hprod : ps.prod = n) (hprimes : ∀ p ∈ ps, Nat.Prime p) :
    weightIVOfList S n ps = weightIV S n := by
  unfold weightIVOfList weightIV weightNum weightDen
  rw [factorList_toFinset hprod hprimes, mobiusOfList_eq hn hprod hprimes]

private theorem factors_64463 : ∀ p ∈ ([7,9209] : List ℕ), Nat.Prime p := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

/-- Certify the endpoint's last layer using the checked factorization 7 × 9209. -/
theorem layer_64463_64463 : layer scale 64463 64463 = ⟨5937194,5937195⟩ := by
  have hp : ([7,9209] : List ℕ).prod = 64463 := by decide
  have hc : Nat.Coprime 64463 6 := by decide
  have hfac := factorList_toFinset hp factors_64463
  have hm : μ 64463 = 1 := by
    rw [← mobiusOfList_eq (by decide) hp factors_64463]
    norm_num [mobiusOfList]
  norm_num [layer, hc, hm, sumI, prefixTable, window, scale, weightIV, weightNum, weightDen,
    rat, ceilDiv, zero, add, sub, square, mulRat, ← hfac]

#print axioms weightIVOfList_eq
#print axioms layer_64463_64463

end AtlasPairs.SupercharUnconditional.FixedHeight
