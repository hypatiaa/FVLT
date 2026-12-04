import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Ring.Basic

namespace FVLT.DirectedLadder

/-- Rows of the old odd covector on columns 1 and 3: the added 3→1
coefficient forces its first entry to vanish in any odd-supported eigenrow. -/
theorem odd_seed_vanishes {F : Type*} [Field F] (q₁ q₃ l h : F)
    (hh : h ≠ 0) (one : l*q₁ = -q₁) (three : l*q₃ = -q₃ + h*q₁) : q₁ = 0 := by
  by_contra hn
  have h1 : (l+1)*q₁=0 := by rw [add_mul,one,one_mul,neg_add_cancel]
  have hl := (mul_eq_zero.mp h1).resolve_right hn
  have he : l = -1 := eq_neg_of_add_eq_zero_left hl
  rw [he,neg_one_mul] at three
  exact hn ((mul_eq_zero.mp (show h*q₁=0 by
    simpa using (add_left_cancel (a := -q₃) (b := 0) (c := h*q₁) (by simpa using three)))).resolve_left hh)

theorem propagate_zero {F : Type*} [Field F] (l u q r : F) (hu : u ≠ 0)
    (prev : q=0) (evenColumn : l*q+u*r=0) : r=0 := by
  rw [prev,mul_zero,zero_add] at evenColumn
  exact (mul_eq_zero.mp evenColumn).resolve_left hu

/-- q j is the left row at energy 2j+1, with its even entries zero.
The first and third columns force q 0=0; the even columns propagate it
through every odd coordinate of the finite compression. -/
theorem no_odd_eigenrow {F : Type*} [Field F] (d : ℕ) (q lo up : ℕ → F)
    (l h : F) (hh : h ≠ 0)
    (first : l*q 0 = -q 0) (third : l*q 1 = -q 1 + h*q 0)
    (hu : ∀ j < d, up j ≠ 0)
    (even : ∀ j < d, lo j*q j + up j*q (j+1) = 0) :
    ∀ j ≤ d, q j = 0 := by
  intro j
  induction j with
  | zero => intro _; exact odd_seed_vanishes _ _ _ _ hh first third
  | succ j ih =>
    intro hj
    exact propagate_zero _ _ _ _ (hu _ (by omega)) (ih (by omega)) (even _ (by omega))

theorem old_row_leak {F : Type*} [Field F] (down up q h : F)
    (old : down + up*q = 0) : -down + up*(-q+h) = up*h := by
  calc
    _ = -(down+up*q)+up*h := by ring
    _ = _ := by rw [old]; simp

/-- In the finite bulk model adding a 3→1 entry with no 1→3 entry
is incompatible with any nonzero diagonal balancing weight there. -/
theorem directed_edge_unbalanced {F : Type*} [Field F] (h d : F) (hh : h ≠ 0)
    (hd : d ≠ 0) : h*d ≠ 0 := mul_ne_zero hh hd

/-- Applying T twice tests the old row on energy 2: only the upward step
to energy 3 followed by the new shortcut survives. -/
theorem old_row_two_steps (g b : ℚ) : (b/2)*(3*g/4) = 3*b*g/8 := by ring

/-- Error in recovering a single directed odd-to-odd shortcut J from T². -/
theorem shortcut_square {R : Type*} [Ring R] (Z H J : R)
    (hz : Z*Z=1) (hH : Z*H+H*Z=0) (hJ : Z*J+J*Z=-(J+J)) (hn : J*J=0) :
    1-(Z+H+J)^2 = J+J-(H^2+H*J+J*H) := by
  calc
    _ = 1-Z*Z-(Z*H+H*Z)-(Z*J+J*Z)-J*J-(H^2+H*J+J*H) := by noncomm_ring
    _ = _ := by rw [hz,hH,hJ,hn]; noncomm_ring

/-- If a polynomial P carries an endpoint to a second site and the same
P carries its dual row to the second row, all polynomials G commuting
with P have reciprocal entries at that pair. -/
theorem endpoint_reciprocity {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (P G : V →ₗ[K] V) (v w : V) (f g : V →ₗ[K] K)
    (col : P v = w) (row : ∀ x, g x = f (P x)) (comm : P (G v) = G (P v)) :
    g (G v) = f (G w) := by rw [row,comm,col]

theorem commutator_floor {R : Type*} [NormedRing R] (T C G : R) (hg : T*G=G*T) :
    ‖T*C-C*T‖ ≤ 2*‖T‖*‖C-G‖ := by
  have he : T*C-C*T = T*(C-G)-(C-G)*T := by rw [mul_sub, sub_mul,hg]; abel
  rw [he]
  calc
    _ ≤ ‖T*(C-G)‖ + ‖(C-G)*T‖ := norm_sub_le _ _
    _ ≤ ‖T‖*‖C-G‖+‖C-G‖*‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

theorem contraction_rescale (err normR : ℝ) (h : err ≤ 4/15) (hn : normR ≤ 1+err) :
    (15/19)*normR ≤ 1 ∧ (15/19)*err+4/19 ≤ 8/19 := by constructor <;> linarith

theorem tail_square_reciprocity {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T G : V →ₗ[K] V) (v w : V) (f g : V →ₗ[K] K) (a b : K) (hb : b ≠ 0)
    (col : T (T v) = a • v + b • w)
    (row : ∀ x, f (T (T x)) = a * f x + b * g x)
    (comm : T (T (G v)) = G (T (T v))) : g (G v) = f (G w) := by
  have h := congrArg f comm
  rw [row, col] at h
  simp only [map_add, map_smul, smul_eq_mul] at h
  exact mul_left_cancel₀ hb (add_left_cancel h)

theorem reciprocal_error_floor (err : ℝ) (x : ℂ)
    (left : ‖1-x‖ ≤ err) (right : ‖x‖ ≤ err) : 1/2 ≤ err := by
  have h := norm_add_le (1-x) x
  rw [sub_add_cancel, norm_one] at h
  linarith

theorem bulk_floor_exceeds_budget : (3/32 : ℚ)^2 < 20/1083 := by norm_num

end FVLT.DirectedLadder
