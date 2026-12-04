import VacuumOperators
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

noncomputable section

open Finset MvPolynomial
namespace FVLT.VacuumOperators

abbrev OscEnd := Module.End ℚ Fock

/-- The right argument of the commutator is fixed. -/
def rightBracket (B : OscEnd) : OscEnd →ₗ[ℚ] OscEnd where
  toFun A := A * B - B * A
  map_add' A C := by simp only [add_mul, mul_add]; abel
  map_smul' r A := by simp [smul_sub]

private theorem bracket_comp (A B C : OscEnd) :
    rightBracket C (A.comp B) = A * rightBracket C B + rightBracket C A * B := by
  change (A * B) * C - C * (A * B) = A * (B * C - C * B) + (A * C - C * A) * B
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private theorem bracket_create_create (i j : ℕ) :
    rightBracket (create j) (create i) = 0 := by
  apply LinearMap.ext
  intro p
  change X i * (X j * p) - X j * (X i * p) = (0 : Fock)
  ring

private theorem bracket_ann_ann (i j : ℕ) :
    rightBracket (annihilate j) (annihilate i) = 0 := by
  apply LinearMap.ext
  intro p
  change annihilate i (annihilate j p) - annihilate j (annihilate i p) = 0
  simp only [annihilate_apply, map_smul, smul_smul]
  rw [pderiv_comm i j, mul_comm (i : ℚ)]
  exact sub_self _

private theorem bracket_ann_create (i j : ℕ) :
    rightBracket (create j) (annihilate i) = if i = j then (j : ℚ) • 1 else 0 := by
  apply LinearMap.ext
  intro p
  change (i : ℚ) • pderiv i (X j * p) - X j * ((i : ℚ) • pderiv i p) =
    (if i = j then (j : ℚ) • (1 : OscEnd) else 0) p
  by_cases h : i = j
  · subst i
    simp [smul_add]
  · simp [pderiv_X_of_ne (Ne.symm h), h]

private theorem bracket_create_ann (i j : ℕ) :
    rightBracket (annihilate j) (create i) = if i = j then -((j : ℚ) • 1) else 0 := by
  have h : rightBracket (annihilate j) (create i) = -rightBracket (create i) (annihilate j) := by
    exact (neg_sub _ _).symm
  rw [h, bracket_ann_create]
  by_cases he : i = j
  · subst j; simp
  · simp [he, Ne.symm he]

private theorem pick_pair (m k : ℕ) (f : ℕ → OscEnd) :
    (∑ i ∈ pairs m (fun _ => True), if i = k then f i else 0) =
    if 0 < k ∧ k < m then f k else 0 := by
  classical
  simp [pairs]

private theorem pick_partner (m k : ℕ) (hk : 0 < k) (f : ℕ → OscEnd) :
    (∑ i ∈ pairs m (fun _ => True), if m-i = k then f i else 0) =
    if k < m then f (m-k) else 0 := by
  classical
  have eq : (∑ i ∈ pairs m (fun _ => True), if m-i = k then f i else 0) =
      ∑ i ∈ pairs m (fun _ => True), if i = m-k then f i else 0 := by
    apply sum_congr rfl
    intro i hi
    have hi' : 0 < i ∧ i < m := by simpa [pairs] using hi
    have he : m-i = k ↔ i = m-k := by omega
    simp [he]
  rw [eq, pick_pair]
  split_ifs <;> simp_all

private theorem pick_mixed (K m k : ℕ) (hk : 0 < k) (hK : k < K) (f : ℕ → OscEnd) :
    (∑ i ∈ mixedLabels K m (fun _ => True), if i = k then f i else 0) = f k := by
  classical
  simp [mixedLabels, hk, hK]

private theorem pick_sum (K m k : ℕ) (hK : k < K) (f : ℕ → OscEnd) :
    (∑ i ∈ mixedLabels K m (fun _ => True), if m+i = k then f i else 0) =
    if m < k then f (k-m) else 0 := by
  classical
  have eq : (∑ i ∈ mixedLabels K m (fun _ => True), if m+i = k then f i else 0) =
      ∑ i ∈ mixedLabels K m (fun _ => True), if i = k-m then f i else 0 := by
    apply sum_congr rfl
    intro i hi
    have hi' : 0 < i ∧ i < K := by simpa [mixedLabels] using hi
    have he : m+i = k ↔ i = k-m := by omega
    simp [he]
  rw [eq]
  simp only [mixedLabels, and_self, sum_ite_eq']
  have he : k - m ∈ (Ioo 0 K).filter (fun _ : ℕ => True) ↔ m < k := by
    simp; omega
  rw [if_congr he rfl rfl]

/-- Finite positive modes bracketed with multiplication by a single variable. -/
theorem pos_create_bracket (K m k : ℕ) (hk : 0 < k) (hK : k < K) :
    rightBracket (create k) (positiveMode K m (fun _ => True)) =
      (k : ℚ) • (if k < m then annihilate (m-k) else if m < k then create (k-m) else 0) := by
  classical
  simp only [positiveMode, pairRemoval, map_add, map_sum, map_smul, bracket_comp,
    bracket_ann_create, bracket_create_create, mul_ite, ite_mul, mul_zero, zero_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul, add_zero, sum_add_distrib]
  rw [pick_partner _ _ hk, pick_pair, pick_sum _ _ _ hK]
  simp only [hk, true_and]
  have hhalf : (1 / 2 : ℚ) * (k + k) = k := by ring
  split_ifs <;> first | omega | simp_all [← add_smul, smul_smul]

theorem neg_create_bracket (K m k : ℕ) (hk : 0 < k) (hK : k < K) :
    rightBracket (create k) (negativeMode K m (fun _ => True)) =
      (k : ℚ) • create (m+k) := by
  classical
  simp only [negativeMode, pairCreation, map_add, map_sum, map_smul, bracket_comp,
    bracket_ann_create, bracket_create_create, mul_ite, mul_zero, zero_mul,
    mul_smul_comm, mul_one, zero_add, add_zero, sum_const_zero, smul_zero]
  exact pick_mixed K m k hk hK _

theorem pos_ann_bracket (K m k : ℕ) (hk : 0 < k) (hK : k < K) :
    rightBracket (annihilate k) (positiveMode K m (fun _ => True)) =
      -((k : ℚ) • annihilate (m+k)) := by
  classical
  simp only [positiveMode, pairRemoval, map_add, map_sum, map_smul, bracket_comp,
    bracket_create_ann, bracket_ann_ann, ite_mul, mul_zero, zero_mul,
    zero_add, add_zero, sum_const_zero, smul_zero]
  exact pick_mixed K m k hk hK _

theorem neg_ann_bracket (K m k : ℕ) (hk : 0 < k) (hK : k < K) :
    rightBracket (annihilate k) (negativeMode K m (fun _ => True)) =
      -((k : ℚ) • (if k < m then create (m-k) else if m < k then annihilate (k-m) else 0)) := by
  classical
  simp only [negativeMode, pairCreation, map_add, map_sum, map_smul, bracket_comp,
    bracket_create_ann, bracket_ann_ann, mul_ite, ite_mul, mul_zero, zero_mul,
    zero_add, sum_add_distrib]
  have hright (E : OscEnd) : E * -((k : ℚ) • 1) = -((k : ℚ) • E) := by
    apply LinearMap.ext
    intro v
    change E (-((k : ℚ) • v)) = -((k : ℚ) • E v)
    simp
  have hleft (E : OscEnd) : -((k : ℚ) • 1) * E = -((k : ℚ) • E) := by
    apply LinearMap.ext
    intro v
    rfl
  rw [pick_partner _ _ hk, pick_pair, pick_sum _ _ _ hK]
  simp only [hk, true_and]
  have hhalf : (1 / 2 : ℚ) * (k + k) = k := by ring
  split_ifs <;> first | omega | simp_all [← neg_add, ← add_smul, smul_smul]


end FVLT.VacuumOperators
