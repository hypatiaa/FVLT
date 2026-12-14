import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

namespace FVLT.FockCheck
noncomputable section
open Finset MvPolynomial

/-- Positive representatives of the conjugate pairs in the historical 720-shell proposal. -/
def paired : Finset (Fin 720) :=
  univ.filter (fun k => 1 ≤ k.val ∧ k.val ≤ 360 ∧ k.val.Coprime 720)

abbrev Mode := {k : Fin 720 // k ∈ paired}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem paired_count : paired.card = 96 := by decide

theorem one_is_paired : (1 : Fin 720) ∈ paired := mem_filter.mpr ⟨mem_univ _, by decide⟩

theorem even_sumset_obstruction {N j k : ℕ} (hN : 2 ∣ N)
    (hj : j.Coprime N) (hk : k.Coprime N) : ¬(j+k).Coprime N := by
  have odd_of {i : ℕ} (hi : i.Coprime N) : ¬2 ∣ i := by
    intro hd
    have h := Nat.dvd_gcd hd hN
    rw [hi.gcd_eq_one] at h
    omega
  have oj := odd_of hj
  have ok := odd_of hk
  intro hs
  have os := odd_of hs
  omega

/-- The displayed Witt bracket, evaluated on two basis vectors as a finitely supported
coefficient function. The central term is absent when the indices do not sum to zero. -/
def wittBracketBasis (j k : ℤ) : ℤ →₀ ℂ :=
  Finsupp.single (j+k) ((j-k : ℤ) : ℂ)

theorem coprime_span_obstruction :
    (Nat.Coprime 1 720 ∧ Nat.Coprime 7 720) ∧ ¬ Nat.Coprime 8 720 ∧
    wittBracketBasis 1 7 8 = -6 := by
  refine ⟨by decide, by decide, ?_⟩
  norm_num [wittBracketBasis]

theorem complementary_span_obstruction :
    ¬ Nat.Coprime 8 720 ∧ Nat.Coprime 7 720 ∧ Nat.Coprime 1 720 ∧
    wittBracketBasis 8 (-7) 1 = 15 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  norm_num [wittBracketBasis]

theorem mode_one_normalization (c : ℝ) :
    Real.sqrt ((c / 12) * ((1:ℝ)^3 - 1)) = 0 := by simp

/-- In any associative-algebra realization of the degree-zero Virasoro relation,
setting L₀ to zero also kills every generator of nonzero degree. -/
theorem kill_zero_mode {A : Type*} [Ring A] [Algebra ℂ A] (L : ℤ → A)
    (h : ∀ k, L 0 * L k - L k * L 0 = (-(k:ℂ)) • L k) (h0 : L 0 = 0)
    (k : ℤ) (hk : k ≠ 0) : L k = 0 := by
  have he := h k
  rw [h0] at he
  have hz : (-(k:ℂ)) • L k = 0 := by simpa using he.symm
  exact (smul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (by exact_mod_cast hk))

/-- At degree one the Virasoro cocycle vanishes. Enforcing the proposed
central-only bracket there forces the degree-zero image, hence all modes, to vanish. -/
theorem central_only_at_one_collapses {A : Type*} [Ring A] [Algebra ℂ A]
    (L : ℤ → A) (hdeg : ∀ k, L 0 * L k - L k * L 0 = (-(k:ℂ)) • L k)
    (hpair : L 1 * L (-1) - L (-1) * L 1 = (2:ℂ) • L 0)
    (hvan : L 1 * L (-1) - L (-1) * L 1 = 0) : ∀ k, L k = 0 := by
  have h0 : L 0 = 0 := (smul_eq_zero.mp (hpair.symm.trans hvan)).resolve_left (by norm_num)
  intro k
  by_cases hk : k = 0
  · simpa [hk] using h0
  · exact kill_zero_mode L hdeg h0 k hk

section Polynomial
variable {ι : Type*}
abbrev Poly (ι : Type*) := MvPolynomial ι ℂ
def create (i : ι) (f : Poly ι) := X i * f
def annihilate (i : ι) (f : Poly ι) := pderiv i f
def number (i : ι) (f : Poly ι) := create i (annihilate i f)

theorem mixed_ccr [DecidableEq ι] (i j : ι) (f : Poly ι) :
    annihilate i (create j f) - create j (annihilate i f) = if i=j then f else 0 := by
  by_cases h : i=j
  · subst j; simp [annihilate,create]
  · simp [annihilate,create,h,Ne.symm h]

theorem annihilators_commute (i j : ι) (f : Poly ι) :
    annihilate i (annihilate j f) = annihilate j (annihilate i f) := pderiv_comm .. 

theorem creators_commute (i j : ι) (f : Poly ι) :
    create i (create j f) = create j (create i f) := mul_left_comm ..

theorem vacuum (i : ι) : annihilate i (1 : Poly ι) = 0 := pderiv_one

theorem number_monomial (i : ι) (m : ι →₀ ℕ) (c : ℂ) :
    number i (monomial m c) = m i • monomial m c := X_mul_pderiv_monomial

theorem total_number_monomial [Fintype ι] (m : ι →₀ ℕ) (c : ℂ) :
    ∑ i : ι, number i (monomial m c) = (∑ i : ι, m i) • monomial m c := by
  simp only [number_monomial, Finset.sum_smul]

/-- Linear polynomials form the one-particle sector, in Fourier-bin coordinates. -/
def oneParticle [Fintype ι] (b : ι → ℂ) : Poly ι := ∑ k, C (b k) * X k

theorem number_oneParticle [Fintype ι] (i : ι) (b : ι → ℂ) :
    number i (oneParticle b) = C (b i) * X i := by
  classical
  simp [number, create, annihilate, oneParticle, map_sum, pderiv_X, Pi.single_apply, mul_comm]

theorem sector_oneParticle [Fintype ι] [DecidableEq ι] (s : Finset ι) (b : ι → ℂ) :
    ∑ i ∈ s, number i (oneParticle b) = oneParticle (fun i => if i ∈ s then b i else 0) := by
  calc
    _ = ∑ i ∈ s, C (b i) * X i := sum_congr rfl (fun i _ => number_oneParticle i b)
    _ = _ := by simp [oneParticle, apply_ite C, ite_mul]

theorem coeff_oneParticle [Fintype ι] [DecidableEq ι] (b : ι → ℂ) (i : ι) :
    (oneParticle b).coeff (Finsupp.single i 1) = b i := by
  simp [oneParticle, coeff_C_mul, coeff_X, Finsupp.single_left_inj,
    mul_ite]
end Polynomial


end
end FVLT.FockCheck
