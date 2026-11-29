import FVLTHasseDistanceV1
import Mathlib.Order.Cover

/-! FVLT v3.3.0 I.8: coprime divisor products, with the literal gcd map. -/
namespace FVLT.CoprimeProductV1
open DivisorAtlasV1

def split {A B : ℕ} (d : Divisor (A*B)) : Divisor A × Divisor B :=
  (⟨Nat.gcd d.val A,Nat.gcd_dvd_right _ _⟩,
   ⟨Nat.gcd d.val B,Nat.gcd_dvd_right _ _⟩)

def merge {A B : ℕ} (d : Divisor A × Divisor B) : Divisor (A*B) :=
  ⟨d.1.val*d.2.val,Nat.mul_dvd_mul d.1.dvd_atom d.2.dvd_atom⟩

theorem merge_split {A B : ℕ} (h : Nat.Coprime A B) (d : Divisor (A*B)) :
    merge (split d) = d := by
  apply Divisor.ext
  exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime h).mpr d.dvd_atom

theorem split_merge {A B : ℕ} (h : Nat.Coprime A B) (d : Divisor A × Divisor B) :
    split (merge d) = d := by
  apply Prod.ext <;> apply Divisor.ext
  · change Nat.gcd (d.1.val*d.2.val) A = d.1.val
    rw [Nat.gcd_comm]
    rw [(h.symm.of_dvd_left d.2.dvd_atom).gcd_mul_right_cancel_right]
    exact Nat.gcd_eq_right d.1.dvd_atom
  · change Nat.gcd (d.1.val*d.2.val) B = d.2.val
    rw [Nat.gcd_comm]
    rw [(h.of_dvd_left d.1.dvd_atom).gcd_mul_left_cancel_right]
    exact Nat.gcd_eq_right d.2.dvd_atom

theorem split_monotone {A B : ℕ} : Monotone (@split A B) := by
  intro d e hde
  constructor
  · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hde) (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hde) (Nat.gcd_dvd_right _ _)

theorem merge_monotone {A B : ℕ} : Monotone (@merge A B) := by
  intro d e hde
  exact Nat.mul_dvd_mul hde.1 hde.2

def productOrderIso {A B : ℕ} (h : Nat.Coprime A B) :
    Divisor (A*B) ≃o Divisor A × Divisor B where
  toFun := split
  invFun := merge
  left_inv := merge_split h
  right_inv := split_merge h
  map_rel_iff' := by
    intro d e
    change split d ≤ split e ↔ d ≤ e
    constructor
    · intro hs
      simpa only [merge_split h] using merge_monotone hs
    · exact fun hd => split_monotone hd

theorem unique_factorization {A B : ℕ} (h : Nat.Coprime A B)
    (d : Divisor (A*B)) : ∃! ab : Divisor A × Divisor B, merge ab = d := by
  refine ⟨split d,merge_split h d,?_⟩
  intro ab hab
  have hs := congrArg split hab
  simpa only [split_merge h] using hs

theorem split_inf {A B : ℕ} (h : Nat.Coprime A B) (d e : Divisor (A*B)) :
    split (d ⊓ e) = split d ⊓ split e :=
  (productOrderIso h).map_inf d e

theorem split_sup {A B : ℕ} (h : Nat.Coprime A B) (d e : Divisor (A*B)) :
    split (d ⊔ e) = split d ⊔ split e :=
  (productOrderIso h).map_sup d e

theorem cover_split_iff {A B : ℕ} (h : Nat.Coprime A B) (d e : Divisor (A*B)) :
    CovBy d e ↔
      (CovBy (split d).1 (split e).1 ∧ (split d).2 = (split e).2) ∨
      (CovBy (split d).2 (split e).2 ∧ (split d).1 = (split e).1) := by
  rw [← apply_covBy_apply_iff (productOrderIso h)]
  exact Prod.covBy_iff

theorem adjacent_split_iff {A B : ℕ} [NeZero A] [NeZero B]
    (h : Nat.Coprime A B) (d e : Divisor (A*B)) :
    (HasseGraphV1.graph (A*B)).Adj d e ↔
      ((HasseGraphV1.graph A).Adj (split d).1 (split e).1 ∧ (split d).2 = (split e).2) ∨
      ((HasseGraphV1.graph B).Adj (split d).2 (split e).2 ∧ (split d).1 = (split e).1) := by
  simp only [HasseGraphV1.adj_iff_covBy,cover_split_iff h]
  constructor
  · rintro ((⟨hd,he⟩ | ⟨hd,he⟩) | (⟨hd,he⟩ | ⟨hd,he⟩))
    · exact Or.inl ⟨Or.inl hd,he⟩
    · exact Or.inr ⟨Or.inl hd,he⟩
    · exact Or.inl ⟨Or.inr hd,he.symm⟩
    · exact Or.inr ⟨Or.inr hd,he.symm⟩
  · rintro (⟨hd|hd,he⟩ | ⟨hd|hd,he⟩)
    · exact Or.inl (Or.inl ⟨hd,he⟩)
    · exact Or.inr (Or.inl ⟨hd,he.symm⟩)
    · exact Or.inl (Or.inr ⟨hd,he⟩)
    · exact Or.inr (Or.inr ⟨hd,he.symm⟩)

end FVLT.CoprimeProductV1
