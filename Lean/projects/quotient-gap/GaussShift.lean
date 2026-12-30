import Mathlib
import AxisDepth

noncomputable section
namespace GaussShift

variable {q : ℕ} [NeZero q]

theorem parity (a b : ZMod q) (ha : IsUnit a) :
    (∑ χ : DirichletCharacter ℂ q, (1 + χ (-1)) * (χ a⁻¹ * χ b)) =
    (if a = b then (q.totient : ℂ) else 0) +
    (if a = -b then (q.totient : ℂ) else 0) := by
  rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b,
      ← DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (-b), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [show -b = (-1 : ZMod q)*b by simp, map_mul]
  ring

omit [NeZero q] in
theorem noMirror (a b : ℕ) (hp : 0 < a+b) (hs : a+b < q) :
    (a : ZMod q) ≠ -(b : ZMod q) := by
  intro h
  have hz : ((a+b : ℕ) : ZMod q) = 0 := by rw [Nat.cast_add, h]; simp
  have hd := (ZMod.natCast_eq_zero_iff (a+b) q).mp hz
  exact (not_le.mpr hs) (Nat.le_of_dvd hp hd)

omit [NeZero q] in
theorem equalSites (a b : ℕ) (ha : a < q) (hb : b < q) :
    ((a : ZMod q) = (b : ZMod q)) ↔ a = b := by
  constructor
  · intro h
    have e := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using e
  · exact fun h => by rw [h]

theorem cell (a b : ℕ) (ha : IsUnit (a : ZMod q)) (hp : 0 < a+b) (hs : a+b < q) :
    (∑ χ : DirichletCharacter ℂ q, (1 + χ (-1)) * (χ (a : ZMod q)⁻¹ * χ b)) =
    if a = b then (q.totient : ℂ) else 0 := by
  simp only [parity _ _ ha, noMirror a b hp hs, ↓reduceIte, add_zero,
    equalSites a b (by omega : a < q) (by omega : b < q)]

def twist (V : Finset ℕ) (K : ℕ → ℕ → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a ∈ V, ∑ b ∈ V, K a b * (χ (a : ZMod q)⁻¹ * χ b)

theorem average (V : Finset ℕ) (K : ℕ → ℕ → ℂ)
    (hu : ∀ a ∈ V, IsUnit (a : ZMod q)) (hs : ∀ a ∈ V, 0 < a ∧ 2*a < q) :
    (∑ χ : DirichletCharacter ℂ q, (1 + χ (-1)) * twist V K χ) =
    (q.totient : ℂ) * ∑ a ∈ V, K a a := by
  unfold twist
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  have h (b : ℕ) (hb : b ∈ V) :
      (∑ χ : DirichletCharacter ℂ q, (1 + χ (-1)) *
        (K a b * (χ (a : ZMod q)⁻¹ * χ b))) =
      if a = b then (q.totient : ℂ) * K a b else 0 := by
    have := hs a ha
    have := hs b hb
    rw [show (if a = b then (q.totient : ℂ) * K a b else 0) =
        K a b * (if a = b then (q.totient : ℂ) else 0) by split <;> ring,
        ← cell a b (hu a ha) (by omega) (by omega), Finset.mul_sum]
    exact Finset.sum_congr rfl fun χ _ => by ring
  rw [Finset.sum_congr rfl h]
  simp [ha]

omit [NeZero q] in
theorem principal (V : Finset ℕ) (K : ℕ → ℕ → ℂ)
    (hu : ∀ a ∈ V, IsUnit (a : ZMod q)) :
    twist V K (1 : DirichletCharacter ℂ q) = ∑ a ∈ V, ∑ b ∈ V, K a b := by
  unfold twist
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have he : (a : ZMod q)⁻¹ * a = 1 := (ZMod.inv_mul_eq_one_of_isUnit (hu a ha) _).mpr rfl
  have e : IsUnit (a : ZMod q)⁻¹ :=
    ⟨⟨_, _, he, by rw [mul_comm]; exact he⟩, rfl⟩
  simp [MulChar.one_apply, hu b hb, e]

theorem loss (D H M W R : ℤ) (hd : 0 < D) (hs : 6*D ≤ H)
    (hm : H ≤ M) (hw : W ≤ 2*D^2) (he : M*D ≤ 2*W+R) :
    2*D^2 ≤ R := by
  nlinarith [mul_le_mul_of_nonneg_right (hs.trans hm) hd.le]

theorem mismatch (D R : ℤ) (hd : 0 < D) (hr : 2*D^2 ≤ R) : R ≠ 0 := by
  nlinarith

theorem transfer (W R M C : ℤ) (h : 2*W + R = M) :
    |W| ≤ C ↔ |M-R| ≤ 2*C := by
  simp only [abs_le]
  omega

theorem complement (V : Finset ℕ) (K : ℕ → ℕ → ℂ)
    (hu : ∀ a ∈ V, IsUnit (a : ZMod q)) (hs : ∀ a ∈ V, 0 < a ∧ 2*a < q) :
    2*(∑ a ∈ V, ∑ b ∈ V, K a b) +
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      (1 + χ (-1)) * twist V K χ) = (q.totient : ℂ) * ∑ a ∈ V, K a a := by
  have h := average V K hu hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q)),
    principal V K hu] at h
  have e : (1 : DirichletCharacter ℂ q) (-1) = 1 := by simp [MulChar.one_apply]
  rw [e, one_add_one_eq_two] at h
  exact h

def signed (n a b : ℕ) : ℂ :=
  (ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) * AxisDepth.strip n a b

theorem helix (V : Finset ℕ) (n : ℕ) (d : ℕ → ℝ)
    (hv : ∀ a ∈ V, 1 < a ∧ Odd a)
    (hu : ∀ a ∈ V, IsUnit (a : ZMod q)) (hs : ∀ a ∈ V, 0 < a ∧ 2*a < q) :
    AxisDepth.measure V (AxisDepth.strip n) d 0 +
    2*(∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      (1 + χ (-1)) * twist V (signed n) χ) =
    2*((q.totient : ℂ) * ∑ a ∈ V, signed n a a) := by
  rw [AxisDepth.recover V hv, ← complement V (signed n) hu hs]
  change 4*AxisDepth.mass V n + 2*_ = 2*(2*AxisDepth.mass V n + _)
  ring

omit [NeZero q] in
theorem uniquePartner (x : ZMod q) (b c : ℕ) (hb : 0 < b ∧ 2*b < q)
    (hc : 0 < c ∧ 2*c < q)
    (hx : x = b ∨ x = -(b : ZMod q)) (hy : x = c ∨ x = -(c : ZMod q)) :
    b = c := by
  have h := noMirror b c (by omega) (by omega : b+c < q)
  apply (equalSites b c (by omega : b < q) (by omega : c < q)).mp
  rcases hx with e | e <;> rcases hy with f | f <;> subst x
  · exact f
  · exact (h f).elim
  · exact (h (by rw [← f, neg_neg])).elim
  · exact neg_injective f

theorem density (D H n : ℤ) (h : 3*D ≤ H-n+6) (hn : 48 ≤ n)
    (hh : 4*H ≤ 7*n) : 6*D ≤ H := by omega

omit [NeZero q] in
theorem shiftedBound (V : Finset ℕ) (g : ℕ → ℕ → ℤ) (t : ZMod q)
    (hs : ∀ a ∈ V, 0 < a ∧ 2*a < q)
    (hw : ∀ a ∈ V, ∀ b ∈ V, |g a b| ≤ 2)
    (mask : ∀ a ∈ V, ∀ b ∈ V, g a b ≠ 0 → t*a = b ∨ t*a = -(b : ZMod q)) :
    |∑ a ∈ V, ∑ b ∈ V, g a b| ≤ 2*(V.card : ℤ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ V, (2:ℤ) := by
      refine Finset.sum_le_sum fun a ha => ?_
      by_cases h : ∃ b ∈ V, g a b ≠ 0
      · obtain ⟨b,hb,hn⟩ := h
        rw [Finset.sum_eq_single_of_mem b hb]
        · exact hw a ha b hb
        · intro c hc hne
          by_contra he
          exact hne (uniquePartner _ c b (hs c hc) (hs b hb)
            (mask a ha c hc he) (mask a ha b hb hn))
      · push Not at h
        rw [Finset.sum_eq_zero h]
        norm_num
    _ = _ := by simp [mul_comm]

end GaussShift

#print axioms GaussShift.parity
#print axioms GaussShift.noMirror
#print axioms GaussShift.equalSites
#print axioms GaussShift.cell
#print axioms GaussShift.average
#print axioms GaussShift.principal
#print axioms GaussShift.loss
#print axioms GaussShift.mismatch
#print axioms GaussShift.transfer
#print axioms GaussShift.complement
#print axioms GaussShift.helix
#print axioms GaussShift.uniquePartner
#print axioms GaussShift.density
#print axioms GaussShift.shiftedBound
