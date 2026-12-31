import TernaryArc

open ZMod AddChar Filter Asymptotics ExactDFT TernaryArc
noncomputable section
namespace ShortArc
variable {N : ℕ} [NeZero N]

theorem drift (h : ℕ) (k : ZMod N) :
    ‖gain h k - (h : ℂ)‖ ≤ (h:ℝ)^2 * ‖stdAddChar k - 1‖ := by
  have u : gain h k - (h:ℂ) = ∑ j ∈ Finset.range h, (stdAddChar k ^ j - 1) := by
    simp [gain,Finset.sum_sub_distrib]
  rw [u]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range h, (h:ℝ)*‖stdAddChar k - 1‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← geom_sum_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right ((cap j k).trans (by exact_mod_cast
        (Finset.mem_range.mp hj).le)) (norm_nonneg _)
    _ = _ := by simp; ring

theorem capture (h b : ℕ) (D : ℝ) (hb : 0 < b) (hs : 4*h*D ≤ b)
    (k : ZMod N) (hk : b * ‖stdAddChar k - 1‖ ≤ 2*D) :
    (h:ℝ) ≤ 2*‖gain h k‖ := by
  have p : (0:ℝ) < b := by exact_mod_cast hb
  have m : 2*(h:ℝ)*‖stdAddChar k - 1‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ p
    nlinarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) h)]
  have t := norm_sub_norm_le (h:ℂ) (gain h k)
  rw [norm_sub_rev, Complex.norm_natCast] at t
  nlinarith [drift h k, mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℝ) h)]

theorem reverseBox (f : ZMod N → ℂ) (h b : ℕ) (D : ℝ)
    (hb : 0 < b) (hs : 4*h*D ≤ b) :
    (h:ℝ)^2 * low b D f ≤ 4 * (N:ℝ) * power (box h f) := by
  rw [mul_assoc, ← parseval]
  unfold low power
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [multiplier,norm_mul,mul_pow]
  split_ifs with hk
  · have p := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) h) (capture h b D hb hs k hk) 2
    nlinarith [mul_le_mul_of_nonneg_right p (sq_nonneg ‖dft f k‖)]
  · rw [mul_zero]
    positivity

theorem transfer (f : ZMod N → ℂ) (h b : ℕ) (D C : ℝ)
    (hh : 0 < h) (hb : 0 < b) (hs : 4*h*D ≤ b)
    (hm : D^2 * power (box h f) ≤ C * N * (h:ℝ)^2) :
    D^2 * low b D f ≤ 4*C*(N:ℝ)^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (h:ℝ)^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (reverseBox f h b D hb hs) (sq_nonneg D),
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) N)]

def ShortMoment : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ b h : ℕ, 0 < b ∧ b ≤ n ∧
    4*b*(Real.log n)^8 ≤ Real.sqrt n ∧ 0 < h ∧ 4*h*(Real.log n)^16 ≤ b ∧
    ∀ r : ℕ, r = 1 ∨ r = 5 → ∀ [NeZero (4*n)],
      ((Real.log n)^16)^2 * power (box h (signal (N := 4*n) n r))
        ≤ C * ((4*n:ℕ):ℝ) * (h:ℝ)^2

theorem arc (hm : ShortMoment) : ArcPower := by
  obtain ⟨C,hc,ht⟩ := hm
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨b,h,hb,bn,bs,hh,hs,m⟩ := hn
  refine ⟨b,hb,bn,bs,?_⟩
  intro r hr inst
  exact transfer _ h b _ C hh hb hs (m r hr)

theorem crossing (hm : ShortMoment) :
    TileMean.avg =O[atTop] (fun n : ℕ => (n:ℝ)/(Real.log n)^4) := by
  exact ExactDFT.crossing (arc hm)

theorem exceptional (f : ZMod N → ℂ) (h : ℕ) (D C : ℝ) (bad : Finset (ZMod N))
    (count : D^2 * bad.card ≤ C * N)
    (good : ∀ x ∉ bad, D^2 * ‖box h f x‖^2 ≤ (h:ℝ)^2)
    (bounded : ∀ x, ‖box h f x‖ ≤ (h:ℝ)) :
    D^2 * power (box h f) ≤ (1+C) * N * (h:ℝ)^2 := by
  unfold power
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ x : ZMod N, ((h:ℝ)^2 + if x ∈ bad then D^2 * (h:ℝ)^2 else 0) := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs with hx
      · exact le_add_of_nonneg_of_le (sq_nonneg _) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (bounded x) 2) (sq_nonneg _))
      · simpa using good x hx
    _ = (N:ℝ)*(h:ℝ)^2 + bad.card * (D^2*(h:ℝ)^2) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [ZMod.card]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right count (sq_nonneg (h:ℝ))]

theorem balance (n b h J : ℕ) (D C : ℝ) (hh : 0 < h) (hb : 0 < b)
    (hs : 4*h*D ≤ b)
    (hm : ∀ r : ℕ, r = 1 ∨ r = 5 →
      D^2 * power (box h (signal (N := N) n r)) ≤ C * N * (h:ℝ)^2) :
    let f := signal (N := N) n 1 + signal (N := N) n 5
    D^2 * (2^J * layer f b D (3*2^J)) ≤
      D^2 * (∑ j ∈ Finset.range J, 2^j * detail f b D (3*2^j)) + 8*C*(N:ℝ)^2 := by
  intro f
  have e := account (N := N) n b D J
  dsimp only at e
  rw [← e, exactCost]
  have u := transfer _ h b D C hh hb hs (hm 1 (Or.inl rfl))
  have v := transfer _ h b D C hh hb hs (hm 5 (Or.inr rfl))
  unfold f
  linarith


end ShortArc

#print axioms ShortArc.drift
#print axioms ShortArc.capture
#print axioms ShortArc.reverseBox
#print axioms ShortArc.transfer
#print axioms ShortArc.arc
#print axioms ShortArc.crossing
#print axioms ShortArc.exceptional
#print axioms ShortArc.balance
