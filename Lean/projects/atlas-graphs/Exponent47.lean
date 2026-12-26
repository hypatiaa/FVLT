import Filter47
open Power46 Filter47 Dilation46 Boundary45
namespace Exponent47
lemma factor (p : ℕ) (z : ℝ) : |(chi.val p : ℝ) * z| ≤ |z| := by
  rcases chi.val_cases p with h|h|h <;> simp [h]

theorem onePrime {θ : ℝ} (ht : 0 < θ) {p d : ℕ}
    (hp : Nat.Prime p) (hd : Nat.Coprime p d) : Bound θ (S d) ↔ Bound θ (S (d*p)) := by
  constructor
  · rintro ⟨C,hc,b⟩
    have ha : 0 < (1:ℝ)/p := by have := hp.pos; positivity
    have hb : (1:ℝ)/p < 1 := by
      have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      exact (div_lt_one (by linarith : (0:ℝ) < p)).mpr hh
    have van (Y : ℝ) (hy : Y < 1) : S (d*p) ⌊Y⌋₊ = 0 := by
      have e : ⌊Y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy
      simp [e,S]
    have step (Y : ℝ) :
        |S (d*p) ⌊Y⌋₊| ≤ |S d ⌊1*Y⌋₊| + |S (d*p) ⌊1/(p:ℝ)*Y⌋₊| := by
      rw [one_mul,one_div,inv_mul_eq_div,Nat.floor_div_natCast]
      have eq : S (d*p) ⌊Y⌋₊ = S d ⌊Y⌋₊ + (chi.val p:ℝ)*S (d*p) (⌊Y⌋₊/p) := by
        rw [splitPrime hp hd]; ring
      conv_lhs => rw [eq]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (factor p _))
    have bg (Y : ℝ) (hy : 0 ≤ Y) : |S d ⌊Y⌋₊| ≤ C * Y^θ :=
      (b _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (Nat.floor_le hy) ht.le) hc)
    have out := Dilation19Over13.contraction_envelope_transfer
      (f := fun y => S (d*p) ⌊y⌋₊) (g := fun y => S d ⌊y⌋₊)
      (by norm_num : (0:ℝ)<1) ha hb (by norm_num : (0:ℝ)<1) hc ht van step bg
    have hpos : 0 < 1-((1:ℝ)/p)^θ := sub_pos.mpr (Real.rpow_lt_one ha.le hb ht)
    refine ⟨C * (1:ℝ)^θ / (1-((1:ℝ)/p)^θ), by positivity, ?_⟩
    intro n
    simpa only [Nat.floor_natCast] using out n (by positivity)
  · rintro ⟨C,hc,b⟩
    refine ⟨2*C,by positivity,?_⟩
    intro n
    rw [splitPrime hp hd]
    have h := (factor p _).trans (b (n/p))
    have hle : ((n/p:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n p
    apply (abs_sub _ _).trans
    linarith [b n,h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle ht.le) hc)]

theorem stripFilters {θ : ℝ} (ht : 0 < θ) : Bound θ F ↔ Bound θ (S 1) := by
  rw [original]
  exact ((onePrime ht (p:=2) (d:=1) (by decide) (by decide)).trans
    ((onePrime ht (p:=3) (by decide) (by decide)).trans
    ((onePrime ht (p:=5) (by decide) (by decide)).trans
    ((onePrime ht (p:=7) (by decide) (by decide)).trans
    ((onePrime ht (p:=11) (by decide) (by decide)).trans
    ((onePrime ht (p:=13) (by decide) (by decide)).trans
     (onePrime ht (p:=19) (by decide) (by decide)))))))).symm

theorem boundary_iff {θ : ℝ} (ht : 0 < θ) : Bound θ T ↔ Bound θ (S 1) :=
  (power_iff ht).trans (stripFilters ht)
#print axioms onePrime
#print axioms stripFilters
#print axioms boundary_iff
end Exponent47
