import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-! The coefficients here are Mathlib's Möbius partial sums on the smooth support
of the fair small-prime rosette. Product indices are ordinary natural numbers. -/
namespace Rosette.CoreArithmetic

def muFast (n : ℕ) : ℤ :=
  if n = 0 then 0 else
    if n.primeFactorsList.Nodup then (-1 : ℤ) ^ n.primeFactorsList.length else 0

theorem muFast_eq (n : ℕ) : muFast n = ArithmeticFunction.moebius n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [muFast]
  · by_cases h : Squarefree n
    · simp [muFast, hn, h.nodup_primeFactorsList,
        ArithmeticFunction.moebius_apply_of_squarefree h, ArithmeticFunction.cardFactors_apply]
    · have hf := mt (Nat.squarefree_iff_nodup_primeFactorsList hn).mpr h
      simp [muFast, hn, hf, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

def mertens (n : ℕ) : ℤ := ((List.range n).map (fun j => muFast (j+1))).sum

theorem mertens_eq (n : ℕ) :
    mertens n = ∑ j ∈ Finset.range n, ArithmeticFunction.moebius (j+1) := by
  induction n with
  | zero => simp [mertens]
  | succ n ih =>
    simpa [mertens, List.range_succ, Finset.sum_range_succ, muFast_eq] using ih

def small (X d : ℕ) : Bool := d.primeFactorsList.all (fun p => decide (p*p ≤ X))

theorem small_iff (X d : ℕ) : small X d = true ↔ ∀ p ∈ d.primeFactorsList, p*p ≤ X := by
  simp [small]

def coeffs (X : ℕ) : List (ℕ × ℤ) :=
  ((List.range X).map (fun j => (j+1, mertens (X/(j+1))))).filter
    (fun z => small X z.1 && decide (z.2 ≠ 0))

theorem mem_coeffs (X d : ℕ) (a : ℤ) :
    (d,a) ∈ coeffs X ↔ 0 < d ∧ d ≤ X ∧
      a = mertens (X/d) ∧ (∀ p ∈ d.primeFactorsList, p*p ≤ X) ∧ a ≠ 0 := by
  simp only [coeffs, List.mem_filter, List.mem_map, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, small_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨j,hj,hj',ha⟩,hs,hn⟩
    exact ⟨by omega,by omega,hj' ▸ ha.symm,hs,hn⟩
  · rintro ⟨hd,hX,rfl,hs,hn⟩
    refine ⟨⟨d-1,by omega,by omega,?_⟩,hs,hn⟩
    congr 2
    omega

def energy (c : List (ℕ × ℤ)) : ℤ := (c.map (fun z => z.2*z.2)).sum

def signedBucket (c : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  (c.map fun x => (c.map fun y =>
    if x.1*y.1 = n then x.2*y.2 else 0).sum).sum

def unsignedBucket (c : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  (c.map fun x => (c.map fun y =>
    if x.1*y.1 = n then |x.2*y.2| else 0).sum).sum

def posBucket (c : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  (c.map fun x => (c.map fun y =>
    if x.1*y.1 = n then max (x.2*y.2) 0 else 0).sum).sum

def negBucket (c : List (ℕ × ℤ)) (n : ℕ) : ℤ :=
  (c.map fun x => (c.map fun y =>
    if x.1*y.1 = n then max (-(x.2*y.2)) 0 else 0).sum).sum

private theorem sum_add' {α : Type} (L : List α) (f g : α → ℤ) :
    (L.map (fun t => f t + g t)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]; omega

private theorem sum_sub' {α : Type} (L : List α) (f g : α → ℤ) :
    (L.map (fun t => f t - g t)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]; omega

theorem signed_bucket (c : List (ℕ × ℤ)) (n : ℕ) :
    signedBucket c n = posBucket c n - negBucket c n := by
  unfold signedBucket posBucket negBucket
  rw [← sum_sub']
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [← sum_sub']
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  split <;> simp_all <;> omega

theorem unsigned_bucket (c : List (ℕ × ℤ)) (n : ℕ) :
    unsignedBucket c n = posBucket c n + negBucket c n := by
  unfold unsignedBucket posBucket negBucket
  rw [← sum_add']
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [← sum_add']
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  split <;> simp_all [abs, max_def] <;> split_ifs <;> omega

theorem signed_saving (c : List (ℕ × ℤ)) (n : ℕ) :
    (unsignedBucket c n)^2 - (signedBucket c n)^2 = 4*posBucket c n*negBucket c n := by
  rw [unsigned_bucket, signed_bucket]
  ring

end Rosette.CoreArithmetic
