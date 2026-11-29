import FVLTSignedSheetV1
import FVLTColoredMovesV1

/-! Explicit arithmetic-to-coordinate bridge. No harmonic action is inferred. -/
namespace FVLT.ArithmeticMovesV1
open DivisorAtlasV1 OmegaV1

def coordinates {N : ℕ} (hN : N ≠ 0) (d : Divisor N) :
    ColoredMovesV1.Vertex N.factorization :=
  ⟨d.val.factorization,fun p => (encode hN d).property p⟩

theorem coordinates_injective {N : ℕ} (hN : N ≠ 0) :
    Function.Injective (coordinates hN) := by
  intro d e h
  apply (divisorOrderIso hN).injective
  apply Subtype.ext
  apply Finsupp.ext
  intro p
  exact congrFun (congrArg ColoredMovesV1.Vertex.value h) p

theorem factorization_prime_step {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (d e : Divisor N) (he : e.val = d.val*p) :
    (coordinates hN e).value = ColoredMovesV1.rawRaise (coordinates hN d).value p := by
  funext r
  change e.val.factorization r = _
  rw [he,Nat.factorization_mul (divisor_ne_zero hN d) hp.ne_zero,hp.factorization]
  simp only [Finsupp.add_apply,Finsupp.single_apply,ColoredMovesV1.rawRaise,coordinates]
  by_cases h : r=p
  · subst r; simp
  · simp [h,Ne.symm h]

theorem canRaise_iff_mul_dvd {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (d : Divisor N) :
    ColoredMovesV1.CanRaise (coordinates hN d) p ↔ d.val*p ∣ N := by
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero (divisor_ne_zero hN d) hp.ne_zero) hN]
  rw [Nat.factorization_mul (divisor_ne_zero hN d) hp.ne_zero,hp.factorization]
  change d.val.factorization p < N.factorization p ↔ _
  constructor
  · intro h r
    by_cases hr : r=p
    · subst r; simp; omega
    · have hb : d.val.factorization r ≤ N.factorization r := (encode hN d).property r
      simpa [hr,Ne.symm hr] using hb
  · intro h
    have hr := h p
    simp at hr
    omega

def raise {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) (d : Divisor N)
    (h : ColoredMovesV1.CanRaise (coordinates hN d) p) : Divisor N :=
  ⟨d.val*p,(canRaise_iff_mul_dvd hN hp d).mp h⟩

theorem raise_value {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) (d : Divisor N)
    (h : ColoredMovesV1.CanRaise (coordinates hN d) p) :
    (raise hN hp d h).val = d.val*p := rfl

theorem coordinates_raise {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) (d : Divisor N)
    (h : ColoredMovesV1.CanRaise (coordinates hN d) p) :
    coordinates hN (raise hN hp d h) = ColoredMovesV1.raise (coordinates hN d) p h := by
  apply ColoredMovesV1.vertex_ext
  intro r
  exact congrFun (factorization_prime_step hN hp d (raise hN hp d h) rfl) r

theorem raise_is_primeMove {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime) (d : Divisor N)
    (h : ColoredMovesV1.CanRaise (coordinates hN d) p) :
    PrimeMove d (raise hN hp d h) := ⟨p,hp,rfl⟩

theorem coordinates_lower_after_raise {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (d : Divisor N) (h : ColoredMovesV1.CanRaise (coordinates hN d) p) :
    ColoredMovesV1.rawLower (coordinates hN (raise hN hp d h)).value p =
      (coordinates hN d).value := by
  rw [factorization_prime_step hN hp d (raise hN hp d h) rfl]
  exact ColoredMovesV1.rawLower_rawRaise _ _

def lower {N p : ℕ} (d : Divisor N) (h : p ∣ d.val) : Divisor N :=
  ⟨d.val/p,dvd_trans (Nat.div_dvd_of_dvd h) d.dvd_atom⟩

theorem lower_mul_prime {N p : ℕ} (d : Divisor N) (h : p ∣ d.val) :
    (lower d h).val*p = d.val := Nat.div_mul_cancel h

theorem coordinates_lower {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (d : Divisor N) (h : p ∣ d.val) :
    (coordinates hN (lower d h)).value =
      ColoredMovesV1.rawLower (coordinates hN d).value p := by
  have he := factorization_prime_step hN hp (lower d h) d (lower_mul_prime d h).symm
  rw [he,ColoredMovesV1.rawLower_rawRaise]

theorem lower_coordinate_admissible {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (d : Divisor N) (h : p ∣ d.val) :
    ColoredMovesV1.CanLower (coordinates hN d) p := by
  have he := congrFun (factorization_prime_step hN hp (lower d h) d
    (lower_mul_prime d h).symm) p
  simp only [ColoredMovesV1.rawRaise,ite_true] at he
  unfold ColoredMovesV1.CanLower
  omega

theorem coordinates_lower_bounded {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (d : Divisor N) (h : p ∣ d.val) :
    coordinates hN (lower d h) = ColoredMovesV1.lower (coordinates hN d) p
      (lower_coordinate_admissible hN hp d h) := by
  apply ColoredMovesV1.vertex_ext
  intro r
  exact congrFun (coordinates_lower hN hp d h) r

theorem lower_is_primeMove {N p : ℕ} (hp : p.Prime)
    (d : Divisor N) (h : p ∣ d.val) : PrimeMove (lower d h) d :=
  ⟨p,hp,(lower_mul_prime d h).symm⟩

theorem lower_after_raise {N p : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (d : Divisor N) (h : ColoredMovesV1.CanRaise (coordinates hN d) p) :
    lower (raise hN hp d h) (by change p ∣ d.val*p; exact ⟨d.val,Nat.mul_comm _ _⟩) = d := by
  apply Divisor.ext
  change d.val*p/p = d.val
  exact Nat.mul_div_left _ hp.pos

end FVLT.ArithmeticMovesV1
