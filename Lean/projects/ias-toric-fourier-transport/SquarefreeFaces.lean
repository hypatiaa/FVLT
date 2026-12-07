import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open scoped BigOperators

namespace FVLT.SquarefreeFaces

/-- A squarefree positive divisor of the specified shell. -/
structure SquarefreeDivisor (N : ℕ) where
  value : ℕ
  dvd_shell : value ∣ N
  squarefree : Squarefree value

instance (N : ℕ) : PartialOrder (SquarefreeDivisor N) where
  le d e := d.value ∣ e.value
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans
  le_antisymm d e hde hed := by
    obtain ⟨d, hd, hds⟩ := d
    obtain ⟨e, he, hes⟩ := e
    have h : d = e := Nat.dvd_antisymm hde hed
    subst e
    rfl

abbrev PrimeCoordinate (N : ℕ) := {p : ℕ // p ∈ N.primeFactors}

/-- The coordinate face of the nonnegative orthant whose free coordinates are in `S`. -/
def coordinateFace (N : ℕ) (S : Finset ℕ) : Set (PrimeCoordinate N → ℝ) :=
  {x | (∀ p, 0 ≤ x p) ∧ ∀ p : PrimeCoordinate N, p.val ∉ S → x p = 0}

/-- Test inclusion by the extreme ray at any coordinate in the smaller face's support. -/
theorem coordinateFace_subset_iff {N : ℕ} {S T : Finset ℕ}
    (hS : S ⊆ N.primeFactors) :
    coordinateFace N S ⊆ coordinateFace N T ↔ S ⊆ T := by
  constructor
  · intro h p hp
    let seat : PrimeCoordinate N := ⟨p, hS hp⟩
    let ray : PrimeCoordinate N → ℝ := fun q => if q = seat then 1 else 0
    have hRay : ray ∈ coordinateFace N S := by
      refine ⟨fun q => ?_, fun q hq => ?_⟩
      · simp only [ray]
        split <;> norm_num
      · have hne : q ≠ seat := by
          intro heq
          exact hq (heq ▸ hp)
        simp [ray, hne]
    by_contra hnot
    have hzero := (h hRay).2 seat hnot
    simp [ray] at hzero
  · intro h x hx
    exact ⟨hx.1, fun p hp => hx.2 p (fun hs => hp (h hs))⟩

/-- The coordinate faces, ordered by inclusion of their underlying sets. -/
abbrev CoordinateFaces (N : ℕ) :=
  {F : Set (PrimeCoordinate N → ℝ) //
    ∃ S : Finset ℕ, S ⊆ N.primeFactors ∧ F = coordinateFace N S}

theorem primeFactors_subset_iff_dvd {d e : ℕ} (hd : Squarefree d) (he : e ≠ 0) :
    d.primeFactors ⊆ e.primeFactors ↔ d ∣ e := by
  rw [← Nat.prod_primeFactors_dvd_iff he, Nat.prod_primeFactors_of_squarefree hd]

theorem primeProduct_squarefree {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hprime := hS p (Finset.mem_insert_self p S)
    have hrest : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ S, q) := by
      apply hprime.coprime_iff_not_dvd.mpr
      intro hdiv
      obtain ⟨q, hq, hpq⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hdiv
      have heq := ((hrest q hq).dvd_iff_eq hprime.ne_one).mp hpq
      exact hp (heq.symm ▸ hq)
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul hcop).mpr ⟨hprime.prime.squarefree, ih hrest⟩

def divisorFace {N : ℕ} (hN : N ≠ 0) (d : SquarefreeDivisor N) : CoordinateFaces N :=
  ⟨coordinateFace N d.value.primeFactors, d.value.primeFactors,
    Nat.primeFactors_mono d.dvd_shell hN, rfl⟩

/-- An order isomorphism between actual squarefree divisors and the coordinate faces. -/
noncomputable def squarefreeDivisorOrderIsoFaces (N : ℕ) (hN : N ≠ 0) :
    SquarefreeDivisor N ≃o CoordinateFaces N where
  toEquiv := Equiv.ofBijective (divisorFace hN) <| by
    constructor
    · intro d e heq
      apply le_antisymm
      · exact (primeFactors_subset_iff_dvd d.squarefree e.squarefree.ne_zero).mp
          ((coordinateFace_subset_iff (Nat.primeFactors_mono d.dvd_shell hN)).mp
            (le_of_eq (congrArg Subtype.val heq)))
      · exact (primeFactors_subset_iff_dvd e.squarefree d.squarefree.ne_zero).mp
          ((coordinateFace_subset_iff (Nat.primeFactors_mono e.dvd_shell hN)).mp
            (le_of_eq (congrArg Subtype.val heq.symm)))
    · rintro ⟨F, S, hS, rfl⟩
      have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS hp)
      have hpfs := Nat.primeFactors_prod hprime
      have hsq := primeProduct_squarefree hprime
      have hdvd : (∏ p ∈ S, p) ∣ N :=
        (primeFactors_subset_iff_dvd hsq hN).mp (hpfs.symm ▸ hS)
      refine ⟨⟨∏ p ∈ S, p, hdvd, hsq⟩, Subtype.ext ?_⟩
      change coordinateFace N (∏ p ∈ S, p).primeFactors = coordinateFace N S
      rw [hpfs]
  map_rel_iff' := by
    intro d e
    change coordinateFace N d.value.primeFactors ⊆ coordinateFace N e.value.primeFactors ↔
      d.value ∣ e.value
    rw [coordinateFace_subset_iff (Nat.primeFactors_mono d.dvd_shell hN),
      primeFactors_subset_iff_dvd d.squarefree e.squarefree.ne_zero]

/-- The distinct primes in the Boolean interval difference are precisely the
prime factors of the quotient. -/
theorem quotient_eq_primeProduct_sdiff {d e : ℕ}
    (hd : Squarefree d) (he : Squarefree e) (hde : d ∣ e) :
    e / d = ∏ p ∈ e.primeFactors \ d.primeFactors, p := by
  rw [Nat.prod_primeFactors_sdiff_of_squarefree he (Nat.primeFactors_mono hde he.ne_zero),
    Nat.prod_primeFactors_of_squarefree hd]

theorem moebius_quotient_eq_sign {d e : ℕ}
    (hd : Squarefree d) (he : Squarefree e) (hde : d ∣ e) :
    ArithmeticFunction.moebius (e / d) = (-1 : ℤ) ^ (e.primeFactors \ d.primeFactors).card := by
  have hq : Squarefree (e / d) := he.squarefree_of_dvd (Nat.div_dvd_of_dvd hde)
  have hcount : ArithmeticFunction.cardFactors (e / d) = (e / d).primeFactors.card := by
    rw [ArithmeticFunction.cardFactors_apply, ← Nat.toFinset_factors,
      List.toFinset_card_of_nodup hq.nodup_primeFactorsList]
  have hpfs : (e / d).primeFactors = e.primeFactors \ d.primeFactors := by
    rw [quotient_eq_primeProduct_sdiff hd he hde]
    exact Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  rw [ArithmeticFunction.moebius_apply_of_squarefree hq, hcount, hpfs]

/-- The alternating signs on subsets sum to the Kronecker delta at the empty set. -/
theorem powerset_sign_sum {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card = if S = ∅ then 1 else 0 := by
  classical
  have h := (Finset.prod_one_add (f := fun _ : α => (-1 : ℤ)) S).symm
  by_cases hS : S = ∅
  · simp [hS]
  · simpa [Finset.prod_const, hS, Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)]
      using h

private theorem union_sdiff_eq_of_subset_sdiff {α : Type*} [DecidableEq α]
    {S T U : Finset α} (hU : U ⊆ T \ S) : (S ∪ U) \ S = U := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hp | hp, hnot⟩
    · exact (hnot hp).elim
    · exact hp
  · intro hp
    exact ⟨Or.inr hp, (Finset.mem_sdiff.mp (hU hp)).2⟩

/-- The Möbius recurrence on an actual interval of the Boolean support lattice. -/
theorem interval_sign_sum {α : Type*} [DecidableEq α] {S T : Finset α} (hST : S ⊆ T) :
    ∑ U ∈ Finset.Icc S T, (-1 : ℤ) ^ (U \ S).card = if S = T then 1 else 0 := by
  rw [Finset.Icc_eq_image_powerset hST, Finset.sum_image]
  · calc
      _ = ∑ U ∈ (T \ S).powerset, (-1 : ℤ) ^ U.card := by
        refine Finset.sum_congr rfl ?_
        intro U hU
        rw [union_sdiff_eq_of_subset_sdiff (Finset.mem_powerset.mp hU)]
      _ = if S = T then 1 else 0 := by
        rw [powerset_sign_sum]
        have h : T ⊆ S ↔ S = T := ⟨fun hTS => Finset.Subset.antisymm hST hTS, by
          rintro rfl
          exact Finset.Subset.rfl⟩
        simp [Finset.sdiff_eq_empty_iff_subset, h]
  · intro U hU V hV heq
    simpa only [union_sdiff_eq_of_subset_sdiff (Finset.mem_powerset.mp hU),
      union_sdiff_eq_of_subset_sdiff (Finset.mem_powerset.mp hV)] using
      congrArg (· \ S) heq

/-- The same interval recurrence with the actual arithmetic Möbius value
evaluated on each squarefree quotient. -/
theorem arithmetic_moebius_interval_sum {d e : ℕ}
    (hd : Squarefree d) (he : Squarefree e) (hde : d ∣ e) :
    ∑ S ∈ Finset.Icc d.primeFactors e.primeFactors,
      ArithmeticFunction.moebius ((∏ p ∈ S, p) / d) = if d = e then 1 else 0 := by
  have hsub := Nat.primeFactors_mono hde he.ne_zero
  calc
    _ = ∑ S ∈ Finset.Icc d.primeFactors e.primeFactors,
        (-1 : ℤ) ^ (S \ d.primeFactors).card := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hS
      have hprimes : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hhi hp)
      have hprod := primeProduct_squarefree hprimes
      have hpfs := Nat.primeFactors_prod hprimes
      have hdiv : d ∣ ∏ p ∈ S, p :=
        (primeFactors_subset_iff_dvd hd hprod.ne_zero).mp (hpfs.symm ▸ hlo)
      rw [moebius_quotient_eq_sign hd hprod hdiv, hpfs]
    _ = if d = e then 1 else 0 := by
      rw [interval_sign_sum hsub]
      have h : d.primeFactors = e.primeFactors ↔ d = e := by
        refine ⟨fun h => ?_, fun h => congrArg Nat.primeFactors h⟩
        simpa only [Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_of_squarefree he]
          using congrArg (fun S : Finset ℕ => ∏ p ∈ S, p) h
      simp [h]

/-- The incidence recurrence indexed by the actual divisors in the interval. -/
theorem arithmetic_moebius_divisor_interval_sum {d e : ℕ}
    (he : Squarefree e) (hde : d ∣ e) :
    ∑ k ∈ e.divisors.filter (fun k => d ∣ k),
      ArithmeticFunction.moebius (k / d) = if d = e then 1 else 0 := by
  have hd := he.squarefree_of_dvd hde
  rw [← arithmetic_moebius_interval_sum hd he hde]
  have intervalBounds : ∀ {k}, k ∈ e.divisors.filter (fun k => d ∣ k) → d ∣ k ∧ k ∣ e := by
    intro k hk
    obtain ⟨hk, hdk⟩ := Finset.mem_filter.mp hk
    exact ⟨hdk, (Nat.mem_divisors.mp hk).1⟩
  have productData : ∀ {S}, S ∈ Finset.Icc d.primeFactors e.primeFactors →
      Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S := by
    intro S hS
    have hSe := (Finset.mem_Icc.mp hS).2
    have hp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hSe hp)
    exact ⟨primeProduct_squarefree hp, Nat.primeFactors_prod hp⟩
  refine Finset.sum_bij' (fun k _ => k.primeFactors) (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hdk, hke⟩ := intervalBounds hk
    exact Finset.mem_Icc.mpr ⟨Nat.primeFactors_mono hdk (he.squarefree_of_dvd hke).ne_zero,
      Nat.primeFactors_mono hke he.ne_zero⟩
  · intro S hS
    obtain ⟨hsq, hpfs⟩ := productData hS
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hS
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_, he.ne_zero⟩, ?_⟩
    · exact (primeFactors_subset_iff_dvd hsq he.ne_zero).mp (hpfs.symm ▸ hhi)
    · exact (primeFactors_subset_iff_dvd hd hsq.ne_zero).mp (hpfs.symm ▸ hlo)
  · intro k hk
    exact Nat.prod_primeFactors_of_squarefree (he.squarefree_of_dvd (intervalBounds hk).2)
  · intro S hS
    exact (productData hS).2
  · intro k hk
    rw [Nat.prod_primeFactors_of_squarefree (he.squarefree_of_dvd (intervalBounds hk).2)]

end FVLT.SquarefreeFaces

#print axioms FVLT.SquarefreeFaces.coordinateFace_subset_iff
#print axioms FVLT.SquarefreeFaces.squarefreeDivisorOrderIsoFaces
#print axioms FVLT.SquarefreeFaces.quotient_eq_primeProduct_sdiff
#print axioms FVLT.SquarefreeFaces.moebius_quotient_eq_sign
#print axioms FVLT.SquarefreeFaces.interval_sign_sum
#print axioms FVLT.SquarefreeFaces.arithmetic_moebius_interval_sum
#print axioms FVLT.SquarefreeFaces.arithmetic_moebius_divisor_interval_sum
