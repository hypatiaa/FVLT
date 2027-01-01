import RosZero

/-!
Uniform finite shuffle of a centered complex cloud. Permutations act on the
labels, including when two labels carry the same complex number. No limit law
and no distributional assumption about the input values is used.
-/
noncomputable section
open Finset Equiv
open scoped RealInnerProductSpace

namespace ShuffleRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of real scalar products over all label permutations, before normalization. -/
def cross (z : ι → ℂ) (i j : ι) : ℝ :=
  ∑ σ : Perm ι, ⟪z (σ i), z (σ j)⟫

/-- Mean squared length of the centered cloud. -/
def energy (z : ι → ℂ) : ℝ := (∑ i, ‖z i‖ ^ 2) / Fintype.card ι

theorem relabel (z : ι → ℂ) (i j : ι) (τ : Perm ι) :
    cross z (τ i) (τ j) = cross z i j := by
  exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Perm ι => ⟪z (σ i), z (σ j)⟫)

theorem diagonal (z : ι → ℂ) (i : ι) :
    cross z i i = Fintype.card (Perm ι) * energy z := by
  have hq : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have h : (Fintype.card ι : ℝ) * cross z i i =
      Fintype.card (Perm ι) * (∑ u, ‖z u‖ ^ 2) := by
    calc
      _ = ∑ u, cross z u u := by
        have ha (u : ι) : cross z u u = cross z i i := by
          simpa using relabel z i i (swap i u)
        simp [ha]
      _ = _ := by
        unfold cross
        rw [sum_comm]
        simp_rw [real_inner_self_eq_norm_sq]
        have hb (σ : Perm ι) : (∑ u, ‖z (σ u)‖ ^ 2) = ∑ u, ‖z u‖ ^ 2 :=
          Equiv.sum_comp σ (fun u => ‖z u‖ ^ 2)
        simp [hb]
  unfold energy
  rw [← mul_div_assoc, eq_div_iff hq, mul_comm]
  exact h

theorem offDiagonal (z : ι → ℂ) (hz : ∑ u, z u = 0)
    (hq : 1 < Fintype.card ι) {i j : ι} (hij : i ≠ j) :
    cross z i j = -cross z i i / ((Fintype.card ι : ℝ) - 1) := by
  have hzero : ∑ u, cross z i u = 0 := by
    unfold cross
    rw [sum_comm]
    apply sum_eq_zero
    intro σ _
    rw [← inner_sum, Equiv.sum_comp σ z, hz, inner_zero_right]
  have hrow (u : ι) :
      cross z i u = (if i = u then cross z i i - cross z i j else 0) + cross z i j := by
    by_cases hi : i = u
    · subst u; simp
    · have hrs := relabel z i j (swap j u)
      rw [swap_apply_of_ne_of_ne hij hi, swap_apply_left] at hrs
      simp [hi, hrs]
  rw [sum_congr rfl (fun u _ => hrow u)] at hzero
  rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _), sum_const, card_univ,
    nsmul_eq_mul] at hzero
  have hgt : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hq
  rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')]
  linarith

/-- Expected squared norm of the sum on any fixed set of positions after a
uniform permutation. An initial segment gives the shuffled walk statistic. -/
theorem mean_square (z : ι → ℂ) (hz : ∑ u, z u = 0) (hq : 1 < Fintype.card ι)
    (s : Finset ι) :
    (∑ σ : Perm ι, ‖∑ i ∈ s, z (σ i)‖ ^ 2) / Fintype.card (Perm ι) =
      (s.card : ℝ) * ((Fintype.card ι : ℝ) - s.card) / ((Fintype.card ι : ℝ) - 1) *
        energy z := by
  have hgt : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hq
  have hn := sub_ne_zero.mpr hgt.ne'
  have hp : (Fintype.card (Perm ι) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have expand : (∑ σ : Perm ι, ‖∑ i ∈ s, z (σ i)‖ ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, cross z i j := by
    simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_comm
  let D := (Fintype.card (Perm ι) : ℝ) * energy z
  let O := -D / ((Fintype.card ι : ℝ) - 1)
  have row (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, cross z i j) = D - O + (s.card : ℝ) * O := by
    have h (j : ι) : cross z i j = (if i = j then D - O else 0) + O := by
      by_cases he : i = j
      · subst j; simp [D, diagonal]
      · rw [offDiagonal z hz hq he, diagonal, ite_eq_right he, zero_add]
    simp_rw [h]
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left hi, sum_const, nsmul_eq_mul]
  rw [expand, sum_congr rfl row, sum_const, nsmul_eq_mul]
  unfold O D
  field_simp
  ring

end ShuffleRing
#print axioms ShuffleRing.mean_square

