import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! Liu's compositum contains a fourth root of unity and a square root of
`-d`, where `d ≡ 3 (mod 4)`. Two explicit integral elements jointly detect
complex conjugation modulo every proper ideal, including those over 2. -/

open NumberField Polynomial Algebra
open scoped NumberField ComplexConjugate

namespace Liu.FixedCompletion

section Arithmetic

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation "F" => maximalRealSubfield E
local notation "c" => IsCMField.complexConj E

private theorem conjugation_of_negative_square {d : ℕ} (hd : 0 < d) {t : E}
    (ht : t ^ 2 = -(d : E)) : c t = -t := by
  have hsq : (c t) ^ 2 = t ^ 2 := by
    rw [← map_pow, ht, map_neg, map_natCast]
  have hprod : (c t - t) * (c t + t) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hprod with hfix | hneg
  · exfalso
    let φ : E →+* ℂ := Classical.choice (inferInstance : Nonempty (E →+* ℂ))
    have hconj : conj (φ t) = φ t := by
      rw [← IsCMField.complexEmbedding_complexConj E φ, sub_eq_zero.mp hfix]
    have him : (φ t).im = 0 := by
      have h := congrArg Complex.im hconj
      rw [Complex.conj_im] at h
      linarith
    have hz : (φ t) ^ 2 = -(d : ℂ) := by
      rw [← map_pow, ht, map_neg, map_natCast]
    have hre := congrArg Complex.re hz
    simp only [pow_two, Complex.mul_re, him, mul_zero, sub_zero,
      Complex.neg_re, Complex.natCast_re] at hre
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    nlinarith [sq_nonneg (φ t).re]
  · exact eq_neg_of_add_eq_zero_left hneg

omit [NumberField E] [IsCMField E] in
private theorem integral_of_square_neg_one {i : E} (hi : i ^ 2 = -1) :
    IsIntegral ℤ i := by
  refine ⟨X ^ 2 + C 1, monic_X_pow_add_C 1 (by decide), ?_⟩
  change aeval i (X ^ 2 + C (1 : ℤ)) = 0
  simp [hi]

omit [IsCMField E] in
private theorem integral_half_one_add {d : ℕ} (hd : d % 4 = 3) {t : E}
    (ht : t ^ 2 = -(d : E)) : IsIntegral ℤ ((1 + t) / 2) := by
  set a : ℕ := (d + 1) / 4
  have ha : 4 * a = d + 1 := by omega
  have ha' : (4 : E) * a = d + 1 := by exact_mod_cast ha
  refine ⟨X ^ 2 + (-X + C (a : ℤ)), monic_X_pow_add ?_, ?_⟩
  · apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · rw [degree_neg, degree_X]
      norm_num
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  · change aeval ((1 + t) / 2) (X ^ 2 + (-X + C (a : ℤ))) = 0
    simp only [map_add, map_pow, map_neg, aeval_X, map_natCast]
    linear_combination ht / 4 + ha' / 4

omit [NumberField E] [IsCMField E] in
private theorem square_neg_one_of_primitive_root {q : ℕ} (hq : 0 < q) (h4 : 4 ∣ q)
    {ζ : E} (hζ : IsPrimitiveRoot ζ q) : ∃ i : E, i ^ 2 = -1 := by
  obtain ⟨m, hm⟩ := h4
  let i : E := ζ ^ m
  have hprim : IsPrimitiveRoot i 4 := IsPrimitiveRoot.pow hq hζ (by omega)
  have hfour := hprim.pow_eq_one
  have hnon : i ^ 2 ≠ 1 := ((IsPrimitiveRoot.iff (by decide : 0 < 4)).mp hprim).2
    2 (by decide) (by decide)
  have hprod : (i ^ 2 - 1) * (i ^ 2 + 1) = 0 := by linear_combination hfour
  refine ⟨i, ?_⟩
  rcases mul_eq_zero.mp hprod with hbad | hgood
  · exact (hnon (sub_eq_zero.mp hbad)).elim
  · exact eq_neg_of_add_eq_zero_left hgood

/-- If complex conjugation acted trivially modulo a proper ideal, the
integral element `i` would put `2` in the ideal, and the integral element
`(1 + √(-d))/2` would put `1` there. -/
theorem complexConj_moves_residue {d q : ℕ} (hd : 0 < d) (hd4 : d % 4 = 3)
    (hq : 0 < q) (h4 : 4 ∣ q) {t ζ : E} (ht : t ^ 2 = -(d : E))
    (hζ : IsPrimitiveRoot ζ q) (P : Ideal (𝓞 E)) (hP : P ≠ ⊤) :
    ¬ ∀ x : 𝓞 E, IsCMField.ringOfIntegersComplexConj E x - x ∈ P := by
  obtain ⟨i, hi⟩ := square_neg_one_of_primitive_root hq h4 hζ
  have hci : c i = -i := conjugation_of_negative_square (d := 1) (by decide) (by simpa using hi)
  have hct : c t = -t := conjugation_of_negative_square hd ht
  let I : 𝓞 E := ⟨i, integral_of_square_neg_one hi⟩
  let U : 𝓞 E := ⟨(1 + t) / 2, integral_half_one_add hd4 ht⟩
  intro h
  have hI := P.mul_mem_left I (h I)
  have h2eq : I * (IsCMField.ringOfIntegersComplexConj E I - I) = 2 := by
    apply Subtype.ext
    change i * (c i - i) = 2
    rw [hci]
    linear_combination -2 * hi
  rw [h2eq] at hI
  have hU := h U
  have hUeq : IsCMField.ringOfIntegersComplexConj E U - U = 1 - 2 * U := by
    apply Subtype.ext
    change c ((1 + t) / 2) - (1 + t) / 2 = 1 - 2 * ((1 + t) / 2)
    rw [map_div₀, map_add, map_one, map_ofNat, hct]
    ring
  rw [hUeq] at hU
  have hone := P.add_mem hU (P.mul_mem_right U hI)
  rw [sub_add_cancel] at hone
  exact hP (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

/-- The relative Galois group has order two, and its unique nonidentity
element acts nontrivially on the residues at every proper ideal. -/
theorem relative_inertia_eq_bot {d q : ℕ} (hd : 0 < d) (hd4 : d % 4 = 3)
    (hq : 0 < q) (h4 : 4 ∣ q) {t ζ : E} (ht : t ^ 2 = -(d : E))
    (hζ : IsPrimitiveRoot ζ q) (P : Ideal (𝓞 E)) (hP : P ≠ ⊤) :
    P.inertia (E ≃ₐ[F] E) = ⊥ := by
  let G := E ≃ₐ[F] E
  have hcard : Nat.card G = 2 := by
    rw [IsGalois.card_aut_eq_finrank, IsQuadraticExtension.finrank_eq_two]
  have huniq := (Nat.card_eq_two_iff' (1 : G)).mp hcard
  have hc : c ∉ P.inertia G := by
    intro hc
    apply complexConj_moves_residue hd hd4 hq h4 ht hζ P hP
    intro x
    exact (Ideal.mem_inertia.mp hc) x
  apply le_antisymm ?_ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hne
  have hgc : g = c := ExistsUnique.unique huniq hne (IsCMField.complexConj_ne_one E)
  exact hc (hgc ▸ hg)

/-- Every nonzero finite prime of Liu's extension has relative
ramification index one over its original maximal real subfield. -/
theorem relative_ramificationIdx_eq_one {d q : ℕ} (hd : 0 < d) (hd4 : d % 4 = 3)
    (hq : 0 < q) (h4 : 4 ∣ q) {t ζ : E} (ht : t ^ 2 = -(d : E))
    (hζ : IsPrimitiveRoot ζ q) (P : Ideal (𝓞 E)) [P.IsPrime] (hP : P ≠ ⊥) :
    P.ramificationIdx (𝓞 F) = 1 := by
  let G := E ≃ₐ[F] E
  let p := P.under (𝓞 F)
  have : P.LiesOver p := ⟨rfl⟩
  have : p.IsPrime := Ideal.IsPrime.under (𝓞 F) P
  have hp : p ≠ ⊥ := by
    intro h
    have : P.LiesOver (⊥ : Ideal (𝓞 F)) := h ▸ (inferInstance : P.LiesOver p)
    exact hP (Ideal.eq_bot_of_liesOver_bot (𝓞 F) P)
  have : p.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hp inferInstance
  have : PerfectField p.ResidueField := inferInstance
  have : Module.Finite (𝓞 F) (𝓞 E) := IsIntegralClosure.finite (𝓞 F) F E (𝓞 E)
  have : IsGaloisGroup G (𝓞 F) (𝓞 E) := IsGaloisGroup.of_isFractionRing G _ _ F E
  have hinertia := Ideal.card_inertia_eq_ramificationIdxIn (G := G) p P
  rw [relative_inertia_eq_bot hd hd4 hq h4 ht hζ P (Ideal.IsPrime.ne_top inferInstance),
    Ideal.ramificationIdxIn_eq_ramificationIdx p P G, Nat.card_unique] at hinertia
  exact hinertia.symm

/-- Liu's printed progression gives the required prime-square-root parity. -/
theorem liu_progression_mod_four {d : ℕ} (hd : d % 18480 = 9239) : d % 4 = 3 := by omega

/-- Liu's cyclotomic conductor is a multiple of 18480, hence contains the
fourth-root direction used to establish relative unramifiedness. -/
theorem liu_conductor_four_dvd {q : ℕ} (hq : 18480 ∣ q) : 4 ∣ q :=
  dvd_trans (by decide : 4 ∣ 18480) hq

/-- There is a residue mover among the original integral elements at
each Liu place. The witness can be mapped into the completion directly. -/
theorem liu_finitePlace_residue_mover {d q : ℕ} (hd : d % 18480 = 9239)
    (hq : 0 < q) (hq₀ : 18480 ∣ q) {t ζ : E} (ht : t ^ 2 = -(d : E))
    (hζ : IsPrimitiveRoot ζ q) (w : FinitePlace E) :
    ∃ x : 𝓞 E, IsCMField.ringOfIntegersComplexConj E x - x ∉ w.maximalIdeal.asIdeal := by
  classical
  exact not_forall.mp (complexConj_moves_residue (by omega) (liu_progression_mod_four hd)
    hq (liu_conductor_four_dvd hq₀) ht hζ _ (Ideal.IsPrime.ne_top inferInstance))

/-- The relative index at an actual place, with Liu's progression and
conductor divisibilities instead of abstract ramification inputs. -/
theorem liu_finitePlace_ramificationIdx_eq_one {d q : ℕ} (hd : d % 18480 = 9239)
    (hq : 0 < q) (hq₀ : 18480 ∣ q) {t ζ : E} (ht : t ^ 2 = -(d : E))
    (hζ : IsPrimitiveRoot ζ q) (w : FinitePlace E) :
    w.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) = 1 :=
  relative_ramificationIdx_eq_one (by omega) (liu_progression_mod_four hd) hq
    (liu_conductor_four_dvd hq₀) ht hζ _ w.maximalIdeal.ne_bot

end Arithmetic

end Liu.FixedCompletion
