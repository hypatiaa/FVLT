import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FVLT.RaisedLadder

/-- A left eigenfunctional annihilating a seed annihilates its polynomial orbit. -/
theorem blind_orbit {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (f : V →ₗ[K] K) (mu : K)
    (left : ∀ x, f (T x) = mu * f x) (v : V) (hv : f v = 0)
    (s : Finset ℕ) (c : ℕ → K) : f (∑ k ∈ s, c k • (T^[k]) v) = 0 := by
  have h : ∀ k : ℕ, f ((T^[k]) v) = 0 := by
    intro k
    induction k with
    | zero => exact hv
    | succ k ih => simp [Function.iterate_succ_apply', left, ih]
  simp [map_sum, h]

/-- Left and right eigenvectors with distinct eigenvalues have zero pairing. -/
theorem eigenfunctional_separates {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (f : V →ₗ[K] K) (v : V) (l m : K)
    (right : T v = l • v) (left : f (T v) = m * f v) (different : l ≠ m) :
    f v = 0 := by
  rw [right, map_smul, smul_eq_mul] at left
  exact (mul_eq_zero.mp (show (l-m)*f v=0 by rw [sub_mul,left,sub_self])).resolve_left
    (sub_ne_zero.mpr different)

/-- The odd test functional is recursively chosen to cancel both outgoing
neighbors of each even column, including their different FVLT weights. -/
theorem dark_step {K : Type*} [Field K] (lower up value : K) (hu : up ≠ 0) :
    lower*value + up*(-(lower*value)/up) = 0 := by
  field_simp
  ring

/-- On a ladder with one more odd site than even sites, write a test on the
odd sites as q and set all its even coordinates to zero. Pairing the even
columns with q leaves these two cancelling terms per column. The odd
columns contribute only their diagonal -1. -/
theorem odd_ladder_left {K : Type*} [Field K] (d : ℕ)
    (q : Fin (d+1) → K) (x : Fin (d+1) → K) (y lo up : Fin d → K)
    (hu : ∀ i, up i ≠ 0)
    (hq : ∀ i : Fin d, q i.succ = -(lo i * q i.castSucc) / up i) :
    -(∑ i, q i * x i) + (∑ i, y i * (lo i * q i.castSucc + up i * q i.succ))
      = -(∑ i, q i * x i) := by
  have cancel (i : Fin d) : lo i * q i.castSucc + up i * q i.succ = 0 := by
    rw [hq i]
    exact dark_step (lo i) (up i) (q i.castSucc) (hu i)
  simp [cancel]

/-- The last odd site holds at least one quarter of the squared norm when
successive squared weights grow by at least 4/3. -/
theorem endpoint_mass (w : ℕ → ℝ) (w0 : 0 ≤ w 0)
    (growth : ∀ k, 4*w k ≤ 3*w (k+1)) (d : ℕ) :
    ∑ k ∈ Finset.range (d+1), w k ≤ 4*w d := by
  induction d with
  | zero => simp; linarith
  | succ d ih =>
    rw [Finset.sum_range_succ]
    linarith [growth d]

/-- Exact evaluation of the odd-supported covector on the unnormalized X_e. -/
noncomputable def darkQ (down up : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | j+2 => -(down (j+1) * darkQ down up j) / up (j+1)

theorem darkQ_even (down up : ℕ → ℚ) (k : ℕ) : darkQ down up (2*k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = (2*k)+2 by omega]
    simp [darkQ, ih]

/-- Column pairing of the compressed operator, with bottom and top edges omitted. -/
def dualStep (top : ℕ) (down up q : ℕ → ℚ) (e : ℕ) : ℚ :=
  (if e%2=0 then 1 else -1)*q e +
    (if 1<e then down e*q (e-1) else 0) + (if e<top then up e*q (e+1) else 0)

/-- Exact default raising event in the polynomial square ideal. dualStep on
the coordinate functional at 3 computes the X_3 coefficient from X_2. -/
theorem default_cube_at_three (top : ℕ) (h : 4 ≤ top) :
    let c := fun e : ℕ => if e%2=0 then (1/4 : ℚ) else 1/8
    let down := fun e : ℕ => c e * e / (e+1)
    let up := fun e : ℕ => c (e+1) * e / (e+2)
    ((dualStep top down up)^[3] (fun j => if j=3 then 1 else 0)) 2 =
      120931/1843200 := by
  by_cases h4 : 4 < top <;>
    norm_num [Function.iterate_succ_apply', dualStep, show 1 < top by omega,
      show 2 < top by omega, show 3 < top by omega, h4]

/-- Every odd compression has an explicit left eigenfunctional of eigenvalue -1.
It evaluates to 1 at energy 1 and to zero on every even seed. -/
theorem darkQ_all_odd_cutoffs (down up : ℕ → ℚ) (hup : ∀ e, 0 < e → up e ≠ 0)
    (d e : ℕ) (hlo : 1 ≤ e) (hhi : e ≤ 2*d+1) :
    dualStep (2*d+1) down up (darkQ down up) e = -darkQ down up e := by
  by_cases he : e%2 = 0
  · obtain ⟨k,hk⟩ : ∃ k, e = 2*k+2 := ⟨e/2-1, by omega⟩
    subst e
    have q0 := darkQ_even down up (k+1)
    rw [show 2*(k+1) = 2*k+2 by omega] at q0
    simp only [dualStep, ite_eq_left he, ite_eq_left (show 1<2*k+2 by omega),
      ite_eq_left (show 2*k+2<2*d+1 by omega), q0, mul_zero, zero_add, neg_zero]
    change down (2*k+2) * darkQ down up (2*k+1) +
      up (2*k+2)*(-(down (2*k+2)*darkQ down up (2*k+1))/up (2*k+2)) = 0
    exact dark_step _ _ _ (hup _ (by omega))
  · obtain ⟨k,hk⟩ : ∃ k, e = 2*k+1 := ⟨e/2, by omega⟩
    subst e
    have qnext := darkQ_even down up (k+1)
    rw [show 2*(k+1) = 2*k+1+1 by omega] at qnext
    simp [dualStep, darkQ_even, qnext]

/-- Starting at site zero, a nonvanishing upper edge reaches the next site
after subtracting the diagonal and the already generated lower neighbor.
At site zero the lower coefficient is zero in the compressed ladder. -/
theorem endpoint_cyclic {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (M : Submodule K V) (stable : ∀ x ∈ M, T x ∈ M)
    (v : ℕ → V) (down diag up : ℕ → K) (h : ℕ) (seed : v 0 ∈ M)
    (step : ∀ j < h, T (v j) = down j • v (j-1) + diag j • v j + up j • v (j+1))
    (hu : ∀ j < h, up j ≠ 0) : ∀ j ≤ h, v j ∈ M := by
  have spanThrough : ∀ j ≤ h, ∀ k ≤ j, v k ∈ M := by
    intro j
    induction j with
    | zero => intro _ k hk; simpa [show k=0 by omega] using seed
    | succ j ih =>
      intro hj k hk
      have old := ih (by omega : j ≤ h)
      by_cases prev : k ≤ j
      · exact old k prev
      · have hv := old j (by omega)
        have known := M.add_mem (M.smul_mem (down j) (old (j-1) (by omega)))
          (M.smul_mem (diag j) hv)
        have hx := M.sub_mem (stable _ hv) known
        rw [step j (by omega), add_sub_cancel_left] at hx
        have hy := M.smul_mem ((up j)⁻¹) hx
        rw [show k=j+1 by omega]
        simpa [smul_smul, hu j (by omega)] using hy
  exact spanThrough h (by omega)

/-- Weighted transpose reciprocity survives all powers of a single matrix. -/
theorem power_balance {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    (T D : Matrix ι ι K) (h : T*D = D*T.transpose) (n : ℕ) :
    T^n*D = D*(T^n).transpose := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      T^(n+1)*D = T^n*(T*D) := by rw [pow_succ, mul_assoc]
      _ = (T^n*D)*T.transpose := by rw [h, mul_assoc]
      _ = D*(T^(n+1)).transpose := by
        rw [ih, mul_assoc, pow_succ' T n, Matrix.transpose_mul]

/-- A complex polynomial inherits the same reciprocity; no conjugation of
its coefficients is required. -/
theorem polynomial_balance {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (T D : Matrix ι ι K) (h : T*D = D*T.transpose) (s : Finset ℕ) (c : ℕ → K) :
    (∑ n ∈ s, c n • T^n)*D = D*(∑ n ∈ s, c n • T^n).transpose := by
  simp [Finset.sum_mul, Finset.mul_sum, Matrix.transpose_sum, Matrix.transpose_smul,
    power_balance T D h]

/-- Scalar certificate for a forward target 1 and reverse target 0.
Use x = Re of the forward matrix entry and r = rho^4. -/
theorem split_error_floor (r x err : ℝ) (hr : 0 ≤ r)
    (forward : 1-x ≤ err) (reverse : r*x ≤ err) : r/(1+r) ≤ err := by
  apply (div_le_iff₀ (by linarith : 0 < 1+r)).2
  nlinarith [mul_le_mul_of_nonneg_left forward hr]

#print axioms blind_orbit
#print axioms eigenfunctional_separates
#print axioms dark_step
#print axioms odd_ladder_left
#print axioms default_cube_at_three
#print axioms darkQ_all_odd_cutoffs
#print axioms endpoint_cyclic
#print axioms endpoint_mass
#print axioms power_balance
#print axioms polynomial_balance
#print axioms split_error_floor
end FVLT.RaisedLadder
