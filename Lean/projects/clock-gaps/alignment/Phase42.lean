import Align
open Finset ZMod Actual Trim39 Mask40
open scoped Classical
noncomputable section
namespace Phase42

variable {L : ℕ} [NeZero L]

def cut (L h : ℕ) (x : ZMod L) : ℂ := if x.val < L-h then 1 else 0

omit [NeZero L] in
theorem same (x h : ℕ) (hh : h < L) :
    x / L = (x+h) / L ↔ ((x : ZMod L).val < L-h) := by
  rw [val_natCast, Nat.add_div (Nat.zero_lt_of_lt hh), Nat.mod_eq_of_lt hh,
    Nat.div_eq_of_lt hh]
  split <;> omega

theorem expansion (s : Finset ℕ) (g t : ℕ) (hh : g*t < L) (f : ℕ → ℂ) :
    (∑ u ∈ s with g*u/L = g*(u+t)/L, f u) =
    (L:ℂ)⁻¹ * ∑ k : ZMod L, dft (cut L (g*t)) k *
      ∑ u ∈ s, f u * stdAddChar (k * (↑(g*u) : ZMod L)) := by
  rw [sum_filter]
  simp_rw [mul_sum]
  rw [sum_comm (s := univ) (t := s)]
  apply sum_congr rfl
  intro u _
  have h := congrFun (dft.symm_apply_apply (cut L (g*t))) (↑(g*u) : ZMod L)
  rw [invDFT_apply, smul_eq_mul] at h
  calc
    _ = f u * cut L (g*t) (↑(g*u)) := by
      simp only [Nat.mul_add, same _ _ hh]
      unfold cut
      split <;> simp
    _ = _ := by
      rw [← h, mul_sum, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [smul_eq_mul]
      ring

theorem diagonal (t u : ℕ) [NeZero t] (hu : u.Coprime t)
    (χ : DirichletCharacter ℂ t) :
    χ ((u+t : ℕ) : ZMod t) * χ ((u : ℕ) : ZMod t)⁻¹ = 1 := by
  have h := (ZMod.isUnit_iff_coprime u t).mpr hu
  rw [Nat.cast_add, ZMod.natCast_self, add_zero, ← map_mul,
    ZMod.mul_inv_of_unit _ h, map_one]

theorem retain (s : Finset ℕ) (g t : ℕ) [NeZero t]
    (hu : ∀ u ∈ s, u.Coprime t) (χ : DirichletCharacter ℂ t)
    (k : ZMod L) (f : ℕ → ℂ) :
    (∑ u ∈ s, f u * stdAddChar (k * (↑(g*u) : ZMod L)) *
      (χ ((u+t : ℕ) : ZMod t) * χ ((u : ℕ) : ZMod t)⁻¹)) =
    ∑ u ∈ s, f u * stdAddChar (k * (↑(g*u) : ZMod L)) := by
  apply sum_congr rfl
  intro u h
  rw [diagonal t u (hu u h) χ, mul_one]

theorem actual (s : Finset ℕ) (g t : ℕ) [NeZero t] (hh : g*t < L)
    (χ : DirichletCharacter ℂ t) :
    let r := s.filter (fun u => eligible (6*g) u (u+t))
    let b := r.filter (fun u => g*u/L = g*(u+t)/L)
    ((A b t + D b t : ℤ) : ℂ) =
    (L:ℂ)⁻¹ * ∑ k : ZMod L, dft (cut L (g*t)) k *
      ∑ u ∈ r, ((ArithmeticFunction.moebius u * ArithmeticFunction.moebius (u+t) : ℤ) : ℂ)
         * stdAddChar (k * (↑(g*u) : ZMod L)) *
         (χ ((u+t : ℕ) : ZMod t) * χ ((u : ℕ) : ZMod t)⁻¹) := by
  intro r b
  have hu : ∀ u ∈ r, u.Coprime t := by
    intro u h
    exact Nat.coprime_self_add_right.mp (mem_filter.mp h).2.2.2.2.2
  rw [Actual.identity, Int.cast_sum]
  unfold b
  rw [expansion r g t hh]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [retain r g t hu χ k (fun u => ((ArithmeticFunction.moebius u * ArithmeticFunction.moebius (u+t) : ℤ) : ℂ))]

#print axioms actual
#print axioms expansion
#print axioms retain
end Phase42
