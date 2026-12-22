import GearboxWordTurns

/-! Coherent finite-register semantics of Hexagon 2612.05861v1, IV.2.
The zero block of a unitary is selected by initializing and projecting
ancillas. We do not assume an arbitrary entrywise phase preserves unitarity. -/
noncomputable section
namespace Ratioque.GearboxGauss.ShiftAverage.Coherent
open Matrix
open scoped Matrix Kronecker
variable {Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [DecidableEq D]
abbrev Gate (T : Type) := Matrix T T ℂ
def OK (U : Gate D) : Prop := Uᴴ * U = 1
theorem OK.mul {U V : Gate D} (hu : OK U) (hv : OK V) : OK (U * V) := by
  unfold OK at *
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hu, one_mul, hv]

theorem OK.tensor {U : Gate Q} {V : Gate D} (hu : OK U) (hv : OK V) :
    OK (U ⊗ₖ V) := by
  unfold OK at *
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hu, hv, one_kronecker_one]

theorem identity_ok : OK (1 : Gate D) := by simp [OK]

/-- Coherent branching, with the control register unchanged. -/
def select (B : Q → Gate D) : Gate (Q × D) :=
  fun p q => if p.1 = q.1 then B p.1 p.2 q.2 else 0

theorem select_ok (B : Q → Gate D) (h : ∀ q, OK (B q)) : OK (select B) := by
  apply Matrix.ext
  rintro ⟨a,i⟩ ⟨b,j⟩
  by_cases e : a = b
  · subst b
    have he := congrArg (fun M : Gate D => M i j) (h a)
    simp [Matrix.mul_apply, Fintype.sum_prod_type, select, Matrix.one_apply] at he ⊢
    exact he
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, select, e, Ne.symm e]

def liftQ (P : Gate Q) (D : Type) [DecidableEq D] : Gate (Q × D) :=
  P ⊗ₖ (1 : Gate D)

def sandwich (P : Gate Q) (B : Q → Gate D) : Gate (Q × D) :=
  (liftQ P D)ᴴ * select B * liftQ P D

theorem sandwich_ok (P : Gate Q) (hp : OK P) (hp' : OK Pᴴ)
    (B : Q → Gate D) (hb : ∀ q, OK (B q)) : OK (sandwich P B) := by
  have ha : OK (liftQ P D)ᴴ := by
    rw [liftQ, conjTranspose_kronecker, conjTranspose_one]
    exact hp'.tensor identity_ok
  exact (ha.mul (select_ok B hb)).mul (hp.tensor identity_ok)

theorem sandwich_entry (P : Gate Q) (B : Q → Gate D) (z : Q) (i j : D) :
    sandwich P B (z,i) (z,j) =
      ∑ q, star (P q z) * B q i j * P q z := by
  simp [sandwich, liftQ, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, select, Finset.sum_ite_eq', mul_ite, apply_ite (starRingEnd ℂ)]

variable {N : ℕ} [NeZero N]
omit [NeZero N] in
theorem fourier_ok (hn : 2 ≤ N) : OK (S N) := S_unitary_left N hn
omit [NeZero N] in
theorem inverse_ok (hn : 2 ≤ N) : OK (S N)ᴴ := by
  rw [OK, conjTranspose_conjTranspose, S_unitary_right N hn]

lemma uniform (x : Fin N) : S N x 0 = scale N := by
  simp [S, F, scale]

lemma real_scale (n : ℕ) : star (scale n) = scale n := by
  rw [scale, star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- Precompose by input permutation c and input phase g. Postcompose by
the inverse of output reindexing r and the phase f on the preimage. -/
def dress (U : Gate D) (r c : Equiv.Perm D) (f g : D → ℝ) : Gate D :=
  fun i j => cis (f (r i)) * U (r i) (c j) * cis (g j)

theorem dress_ok {U : Gate D} (hu : OK U) (r c : Equiv.Perm D) (f g : D → ℝ) :
    OK (dress U r c f g) := by
  apply Matrix.ext
  intro i j
  have he := congrArg (fun M : Gate D => M (c i) (c j)) hu
  change (Uᴴ * U) (c i) (c j) = (1 : Gate D) (c i) (c j) at he
  simp only [Matrix.mul_apply, Matrix.one_apply, c.injective.eq_iff] at he
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc
    _ = star (cis (g i)) * cis (g j) *
        ∑ k, (Uᴴ) (c i) (r k) * U (r k) (c j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Matrix.conjTranspose_apply, dress, star_mul]
      linear_combination (star (cis (g i)) * cis (g j) * star (U (r k) (c i)) *
        U (r k) (c j)) * (cis_cancel (f (r k)))
    _ = _ := by
      rw [Equiv.sum_comp r (fun k => (Uᴴ) (c i) k * U k (c j)), he]
      split
      · subst j
        rw [mul_one, mul_comm, cis_cancel]
      · rw [mul_zero]

variable {W : Type} [Fintype W] [DecidableEq W]
abbrev Sys (N : ℕ) (W : Type) := Fin N × W

def block (U : Gate (Sys N W)) (w : W) : Mat N :=
  fun y x => U (y,w) (x,w)

def branch (φ R : Angle N) (B : Gate (Sys N W)) (p : Fin N × Fin N) :
    Gate (Sys N W) :=
  dress B ((Equiv.subRight p.2).prodCongr (Equiv.refl W))
    ((Equiv.addRight p.1).prodCongr (Equiv.refl W))
    (fun v => -φ p.1 v.1 - R p.1 v.1) (fun x => φ x.1 p.2 + R x.1 p.2)

def shifts (φ R : Angle N) (B : Gate (Sys N W)) :=
  sandwich (S N ⊗ₖ S N) (branch φ R B)

theorem shifts_ok (hn : 2 ≤ N) (φ R : Angle N) {B : Gate (Sys N W)} (hb : OK B) :
    OK (shifts φ R B) := by
  apply sandwich_ok
  · exact (fourier_ok hn).tensor (fourier_ok hn)
  · rw [conjTranspose_kronecker]
    exact (inverse_ok hn).tensor (inverse_ok hn)
  · intro p
    exact dress_ok hb _ _ _ _

def zeroShifts (φ R : Angle N) (B : Gate (Sys N W)) (w : W) : Mat N :=
  fun y x => shifts φ R B ((0,0),(y,w)) ((0,0),(x,w))

/-- B carries only the joint (u,v) correction. The two remaining
corrections and both modular additions are part of the circuit. -/
theorem shifts_block (φ R : Angle N) (B : Gate (Sys N W)) (w : W)
    (A : Mat N) (c : ℂ)
    (hb : ∀ v u, block B w v u = c * cis (R u v) * A v u) (x y : Fin N) :
    zeroShifts φ R B w y x = c * average φ R A x y := by
  unfold zeroShifts shifts average
  rw [sandwich_entry, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.kronecker_apply, uniform, uniform, scale_sq, star_inv₀, star_natCast]
  change _ * (cis (-φ a (y-t) - R a (y-t)) * block B w (y-t) (x+a) *
    cis (φ x t + R x t)) * _ = _
  rw [hb, show angle φ R x y a t =
    (-φ a (y-t) - R a (y-t)) + R (x+a) (y-t) + (φ x t + R x t) by unfold angle; ring,
    cis_add (_ + R (x+a) (y-t)), cis_add (-φ a (y-t) - R a (y-t))]
  ring

/-- Only the prepared column matters. This also covers tensor Hadamards
when their uniform first column and unitarity have been supplied. -/
theorem uniform_preparation (P : Mat N) (hp : OK P) (ha : OK Pᴴ)
    (flat : ∀ a, P a 0 = scale N) (φ R : Angle N)
    {B : Gate (Sys N W)} (hb : OK B) (w : W) :
    OK (sandwich (P ⊗ₖ P) (branch φ R B)) ∧
    ∀ x y, sandwich (P ⊗ₖ P) (branch φ R B) ((0,0),(y,w)) ((0,0),(x,w)) =
      zeroShifts φ R B w y x := by
  constructor
  · apply sandwich_ok _ (hp.tensor hp)
    · rw [conjTranspose_kronecker]
      exact ha.tensor ha
    · intro p
      exact dress_ok hb _ _ _ _
  · intro x y
    rw [sandwich_entry, zeroShifts, shifts, sandwich_entry]
    apply Finset.sum_congr rfl
    rintro ⟨a,t⟩ _
    rw [Matrix.kronecker_apply, Matrix.kronecker_apply, flat, flat, uniform, uniform]

/-- Exact normalized interface when the supplied circuit already encodes
the joint correction. No assertion that such a unit-scale block always exists. -/
theorem corrected_shifts (hn : 2 ≤ N) {φ R : Angle N} (hs : Split φ R)
    {B : Gate (Sys N W)} (hu : OK B) (w : W) (A : Mat N)
    (hb : ∀ v u, block B w v u = cis (R u v) * A v u) :
    OK (shifts φ R B) ∧ zeroShifts φ R B w =
      (Matrix.trace ((V φ)ᴴ * A) / (N : ℂ)) • S N := by
  refine ⟨shifts_ok hn _ _ hu, ?_⟩
  apply Matrix.ext
  intro y x
  rw [shifts_block φ R B w A 1 (by simpa using hb), one_mul, lemma_IV_2 hn hs]
  rfl

/-- Retain u in a fresh register by modular addition before the oracle. -/
def remember : Equiv.Perm (Sys N (Fin N × W)) where
  toFun p := (p.1,p.2.1+p.1,p.2.2)
  invFun p := (p.1,p.2.1-p.1,p.2.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

/-- Oracle applied at fixed memory label. -/
def oracle (U : Gate (Sys N W)) : Gate (Sys N (Fin N × W)) :=
  fun i j => if i.2.1 = j.2.1 then U (i.1,i.2.2) (j.1,j.2.2) else 0

omit [NeZero N] in
theorem oracle_ok {U : Gate (Sys N W)} (hu : OK U) : OK (oracle U) := by
  apply Matrix.ext
  rintro ⟨x,a,w⟩ ⟨y,b,z⟩
  by_cases e : a = b
  · subst b
    have he := congrArg (fun M : Gate (Sys N W) => M (x,w) (y,z)) hu
    simp [Matrix.mul_apply, Fintype.sum_prod_type, oracle, Matrix.one_apply] at he ⊢
    exact he
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, oracle, e, Ne.symm e]

def erase : Gate (Sys N (Fin N × W)) :=
  (1 : Mat N) ⊗ₖ ((S N)ᴴ ⊗ₖ (1 : Gate W))

def joint (R : Angle N) (U : Gate (Sys N W)) :=
  erase * dress (oracle U) (Equiv.refl _) remember (fun p => R p.2.1 p.1) (fun _ => 0)

theorem joint_ok (hn : 2 ≤ N) (R : Angle N) {U : Gate (Sys N W)} (hu : OK U) :
    OK (joint R U) :=
  (identity_ok.tensor ((inverse_ok hn).tensor identity_ok)).mul
    (dress_ok (oracle_ok hu) _ _ _ _)

theorem joint_block (R : Angle N) (U : Gate (Sys N W)) (w : W) (v u : Fin N) :
    block (joint R U) (0,w) v u = scale N * cis (R u v) * block U w v u := by
  have hz : cis 0 = 1 := by simp [cis]
  simp [block, joint, erase, dress, remember, oracle, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, hz, mul_ite, ite_mul, uniform,
    real_scale, mul_assoc]

/-- Exact direct implementation with the explicit memory projection factor. -/
theorem direct (hn : 2 ≤ N) {φ R : Angle N} (hs : Split φ R)
    {U : Gate (Sys N W)} (hu : OK U) (w : W) :
    OK (shifts φ R (joint R U)) ∧
    zeroShifts φ R (joint R U) (0,w) =
      (scale N * (Matrix.trace ((V φ)ᴴ * block U w) / (N : ℂ))) • S N := by
  refine ⟨shifts_ok hn _ _ (joint_ok hn R hu), ?_⟩
  apply Matrix.ext
  intro y x
  rw [shifts_block φ R _ _ _ _ (joint_block R U w), lemma_IV_2 hn hs]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- When no residual is needed the two additional shift registers suffice. -/
theorem direct_full (hn : 2 ≤ N) {U : Gate (Sys N W)} (hu : OK U) (w : W) :
    OK (shifts full (fun _ _ => 0) U) ∧
    zeroShifts full (fun _ _ => 0) U w =
      (Matrix.trace ((S N)ᴴ * block U w) / (N : ℂ)) • S N := by
  refine ⟨shifts_ok hn _ _ hu, ?_⟩
  apply Matrix.ext
  intro y x
  rw [shifts_block full (fun _ _ => 0) U w (block U w) 1 (by simp [cis]),
    one_mul, exact_fourier hn]
  rfl

/-! Exact reference implementation. The control holds u and the second
register starts at zero. Add u, call U, apply −φ(u,v), then unprepare v.
The outer sandwich unprepares u. The data wire uses S explicitly. -/
def overlapBranch (φ : Angle N) (U : Gate (Sys N W)) (u : Fin N) :=
  liftQ (S N)ᴴ W * dress U (Equiv.refl _)
    ((Equiv.addRight u).prodCongr (Equiv.refl W))
    (fun v => -φ u v.1) (fun _ => 0)

def overlap (φ : Angle N) (U : Gate (Sys N W)) :=
  sandwich (S N) (overlapBranch φ U)

theorem overlap_ok (hn : 2 ≤ N) (φ : Angle N) {U : Gate (Sys N W)} (hu : OK U) :
    OK (overlap φ U) := by
  apply sandwich_ok _ (fourier_ok hn) (inverse_ok hn)
  intro u
  exact ((inverse_ok hn).tensor identity_ok).mul (dress_ok hu _ _ _ _)

lemma overlap_entry (φ : Angle N) (U : Gate (Sys N W)) (w : W) (u : Fin N) :
    overlapBranch φ U u (0,w) (0,w) =
    scale N * ∑ v, star (cis (φ u v)) * block U w v u := by
  have hz : cis 0 = 1 := by simp [cis]
  simp [overlapBranch, liftQ, Matrix.mul_apply, Fintype.sum_prod_type,
    dress, block, Matrix.one_apply, hz, cis_neg, uniform, real_scale,
    Finset.mul_sum]

theorem overlap_block (φ : Angle N) (U : Gate (Sys N W)) (w : W) :
    overlap φ U (0,0,w) (0,0,w) =
      Matrix.trace ((V φ)ᴴ * block U w) / (N : ℂ) := by
  rw [overlap, sandwich_entry, trace_formula, div_eq_mul_inv]
  simp only [uniform, real_scale, overlap_entry, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  linear_combination (scale N * star (cis (φ u v)) * block U w v u) *
    (scale_sq (N := N))

def reference (φ : Angle N) (U : Gate (Sys N W)) := S N ⊗ₖ overlap φ U

/-- Each individual shift path has the reference amplitude after relabeling
u = x+a, v = y-t. The 1/N² average is outside this identity. -/
theorem path_identity (hn : 2 ≤ N) {φ R : Angle N} (hs : Split φ R)
    (A : Mat N) (x y a t : Fin N) :
    cis (angle φ R x y a t) * A (y-t) (x+a) =
      (N : ℂ) * S N y x * star (V φ (y-t) (x+a)) * A (y-t) (x+a) := by
  have hn' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have he : (N : ℂ) * (scale N * scale N) = 1 := by
    rw [scale_sq, mul_inv_cancel₀ hn']
  rw [correction hn hs]
  change _ = (N : ℂ) * (scale N * F N y x) *
    star (scale N * cis (φ (x+a) (y-t))) * _
  rw [star_mul, real_scale]
  linear_combination -(F N y x * star (cis (φ (x+a) (y-t))) * A (y-t) (x+a)) * he

theorem exact_block (hn : 2 ≤ N) {φ R : Angle N} (hs : Split φ R)
    {U : Gate (Sys N W)} (hu : OK U) (w : W) :
    OK (reference φ U) ∧ block (reference φ U) (0,0,w) =
      (fun y x => average φ R (block U w) x y : Mat N) := by
  refine ⟨(fourier_ok hn).tensor (overlap_ok hn φ hu), ?_⟩
  apply Matrix.ext
  intro y x
  change (S N ⊗ₖ overlap φ U) (y, (0,0,w)) (x, (0,0,w)) = average _ _ _ x y
  rw [Matrix.kronecker_apply, overlap_block, lemma_IV_2 hn hs, mul_comm]

open Words
variable {M L r : ℕ} [NeZero (M^r)]

/-- Both constructions for the same concrete square-radix phases. -/
theorem square_circuits (hl : 2 ≤ L) (hm : M = L^2) (hr : 0 < r)
    {U : Gate (Sys (M^r) W)} (hu : OK U) (w : W) :
    OK (reference (Φ M L r) U) ∧
    OK (shifts (Φ M L r) (R M L r) (joint (R M L r) U)) ∧
    block (reference (Φ M L r) U) (0,0,w) =
      (fun y x => average (Φ M L r) (R M L r) (block U w) x y : Mat (M^r)) ∧
    zeroShifts (Φ M L r) (R M L r) (joint (R M L r) U) (0,w) =
      scale (M^r) • block (reference (Φ M L r) U) (0,0,w) := by
  have h := exact_block (Words.dim hl hm hr) (eq14 hl hm hr) hu w
  have d := direct (Words.dim hl hm hr) (eq14 hl hm hr) hu w
  refine ⟨h.1, d.1, h.2, ?_⟩
  rw [h.2, word_IV_2 hl hm hr, smul_smul, d.2]

end Ratioque.GearboxGauss.ShiftAverage.Coherent
open Ratioque.GearboxGauss.ShiftAverage.Coherent
#print axioms uniform_preparation
#print axioms corrected_shifts
#print axioms path_identity
#print axioms shifts_ok
#print axioms shifts_block
#print axioms joint_block
#print axioms direct
#print axioms direct_full
#print axioms overlap_block
#print axioms exact_block
#print axioms square_circuits
