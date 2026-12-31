import StarLane
import Moving
open MeasureTheory Filter StarLane PartnerBand TypeTwo
noncomputable section
namespace AnalyticPass

/-- External input only. Even exponents A = 2k suffice. The loss c is fixed before k. -/
def VK : Prop :=
  ∃ c : ℕ, ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ a b : ℕ, 3 ≤ a → a < b → b ≤ 2*a → ∀ t : ℝ, |t| ≤ (a:ℝ)^(2*k) →
      ∀ m : ℕ, 0 < m → ∀ i ∈ Finset.range m,
        ‖PrimeLanes.cell (Finset.Ioc a b) (raw t) m i‖ * (Real.log a)^k ≤ C * (Real.log a)^c

def Band (U p : ℕ) (E : ℝ) :=
  ∀ t : ℝ, |t| ≤ (U:ℝ)^(2*p) → ∀ a b : ℕ, U ≤ a → a < b → b ≤ 2*a → Star a b t E

theorem absorb (c h k : ℕ) (x L y C D : ℝ) (e : 0 ≤ x) (d : 0 < D)
    (l : 1 ≤ L) (ly : L ≤ y) (size : C*D ≤ L) (spare : c+h+1 ≤ k)
    (hx : x*y^k ≤ C*y^c) : x ≤ 1/(D*L^h) := by
  have y1 : 1 ≤ y := l.trans ly
  have yp : 0 < y := by linarith
  have lp : 0 < L := by linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < y^c * y by positivity)
  calc
    _ ≤ x * (D*y^h) * (y^c*y) := by gcongr
    _ = x*y^(c+h+1)*D := by ring
    _ ≤ x*y^k*D := by gcongr
    _ ≤ C*y^c*D := mul_le_mul_of_nonneg_right hx d.le
    _ = C*D*y^c := by ring
    _ ≤ y*y^c := mul_le_mul_of_nonneg_right (size.trans ly) (by positivity)
    _ = _ := by ring

theorem uniform (src : VK) (p h : ℕ) (D : ℝ) (d : 0 < D) :
    ∀ᶠ U : ℕ in atTop, 1 ≤ Real.log U ∧ Band U p (1/(D*(Real.log U)^h)) := by
  obtain ⟨c,hc⟩ := src
  let k := p+c+h+1
  obtain ⟨C,_,est⟩ := hc k (by unfold k; omega)
  have grows : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3,grows.eventually (eventually_ge_atTop 1),
    grows.eventually (eventually_ge_atTop (C*D))] with U u l large
  refine ⟨l,?_⟩
  intro t ht a b ua ab cap m pos i hi
  have ha : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have reach : |t| ≤ (a:ℝ)^(2*k) :=
    ht.trans ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast ua) (2*p)).trans
      (pow_le_pow_right₀ ha (by unfold k; omega)))
  have ly : Real.log U ≤ Real.log a :=
    Real.log_le_log (by exact_mod_cast (show 0 < U by omega)) (by exact_mod_cast ua)
  exact absorb c h k _ _ _ C D (norm_nonneg _) d l ly large (by unfold k; omega)
    (est a b (by omega) ab cap t reach m pos i hi)

theorem six (a b r : ℕ) (t E : ℝ) (hr : r = 1 ∨ r = 5) (s : Star a b t E) :
    ‖lane r t a b‖ ≤ E := by
  have eq : lane r t a b = PrimeLanes.cell (Finset.Ioc a b) (raw t) 6 r := by
    unfold lane PrimeLanes.cell
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : n%6 = r <;> simp [TypeTwo.mark,raw,h]
  rw [eq]
  exact s 6 (by decide) r (Finset.mem_range.mpr (by omega))

theorem source (U N p : ℕ) (E : ℝ) (bd : Band U p E) (t : ℝ) (ht : |t| ≤ (U:ℝ)^(2*p)) :
    Source U N t E := by
  intro a b ua _ ab cap r hr
  exact six a b r t E hr (bd t ht a b ua ab cap)

theorem cost (u v : ℕ) (D R F Y : ℝ) (d : 0 < D) (y : 1 ≤ Y)
    (rp : 0 ≤ R) (fp : 0 ≤ F) (r : R ≤ Y^u) (f : F ≤ Y^v) :
    D*R^10*F^2*(1/(D*Y^(10*u+2*v))) ≤ 1 := by
  have yp : 0 < Y := by linarith
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ D*(Y^u)^10*(Y^v)^2 := by gcongr
    _ = _ := by rw [pow_add,mul_comm 10 u,mul_comm 2 v,pow_mul,pow_mul]; ring

theorem product (src : VK) (p u z : ℕ) :
    ∀ᶠ U : ℕ in atTop, ∀ (sw odd : Bool) (a b l r c d v w : ℕ) (n L R M X H : ℝ),
    2 ≤ L → L^3 ≤ R → 1 ≤ M → M ≤ X →
    (∀ k ∈ Finset.Ioc a b, M ≤ k ∧ (k:ℝ) ≤ 2*M) →
    (∀ k ∈ Finset.Ioc c d, X/M ≤ 3*k ∧ (k:ℝ) ≤ 3*(X/M)) →
    X ≤ 2*n → R^9 ≤ H → Real.sqrt n ≤ 64*H*L^24 → M ≤ Real.sqrt X →
    ∀ (N J : ℕ) (F : ℝ), 1 ≤ F → (J:ℝ) ≤ F → 1+Real.log (N/(U+1) : ℕ) ≤ F →
    N ≤ 2^J*U → R^21 ≤ X → X ≤ (U:ℝ)^p → b ≤ N →
    R ≤ (Real.log U)^u → F ≤ (Real.log U)^z →
    let A := fun t => FreqGate.first sw odd U a b l r t * FreqGate.first (!sw) odd U c d v w t
    Integrable (TailPower.density (X/H) A) ∧
      R^9*(∫ t, TailPower.density (X/H) A t) ≤ 6*LogMean.constant X := by
  filter_upwards [uniform src p (10*u+2*z) 15120 (by norm_num)] with U hu
  obtain ⟨ly,bd⟩ := hu
  intro sw odd a b l r c d v w n L R M X H hl hr m x left right xx h base scaleM
    N J F fl hj hf cap sc up hb rl ff
  have rp : 0 < R := lt_of_lt_of_le (by positivity) hr
  have lp : 0 < Real.log U := by linarith
  exact SlotPower.product sw odd U a b l r c d v w n L R M X H hl hr m x left right xx h base
    scaleM N J F _ (by positivity) fl hj hf cap p sc up
    (StarLane.fine U N p _ (by positivity) (fun t ht i j ui _ => bd t ht i j ui)) hb
    (cost u z 15120 R F _ (by norm_num) ly rp.le (by linarith) rl ff)

theorem moving (src : VK) (p u z : ℕ) :
    ∀ᶠ U : ℕ in atTop, ∀ (sw odd : Bool) (a b l r c d v w : ℕ) (n L R M X H : ℝ),
    2 ≤ L → L^3 ≤ R → H ≤ X → 1 ≤ M → M ≤ X →
    (∀ k ∈ Finset.Ioc a b, M ≤ k ∧ (k:ℝ) ≤ 2*M) →
    (∀ k ∈ Finset.Ioc c d, X/M ≤ 3*k ∧ (k:ℝ) ≤ 3*(X/M)) →
    X ≤ 2*n → R^9 ≤ H → Real.sqrt n ≤ 64*H*L^24 → M ≤ Real.sqrt X →
    ∀ (N J : ℕ) (F : ℝ), 1 ≤ F → (J:ℝ) ≤ F → 1+Real.log (N/(U+1) : ℕ) ≤ F →
    N ≤ 2^J*U → R^21 ≤ X → X ≤ (U:ℝ)^p → b ≤ N →
    R ≤ (Real.log U)^u → F ≤ (Real.log U)^z →
    R^9*((∫ x in Set.Icc X (2*X), Moving.window (Moving.sites a b c d)
      (Moving.weights sw odd U a b l r c d v w) H x ^2)/X) ≤ 4380*LogMean.constant X/Real.pi := by
  filter_upwards [uniform src p (10*u+2*z) 2 (by norm_num)] with U hu
  obtain ⟨ly,bd⟩ := hu
  intro sw odd a b l r c d v w n L R M X H hl hr hx m x left right xx h base scaleM
    N J F fl hj hf cap sc up hb rl ff
  have rp : 0 < R := lt_of_lt_of_le (by positivity) hr
  have lp : 0 < Real.log U := by linarith
  have pay := cost u z 2 R F _ (by norm_num) ly rp.le (by linarith) rl ff
  refine Moving.product sw odd U a b l r c d v w n L R M X H hl hr hx m x left right xx h base
    scaleM N J F (1/(2*(Real.log U)^(10*u+2*z))) (by positivity) fl hj hf cap
    (fun t ht => source U N p _ bd t
      (ht.trans (SlotPower.reach U p X R H (by linarith) rp h sc up))) hb ?_
  convert pay using 1
  ring

theorem partner (src : VK) (p K z : ℕ) :
    ∀ᶠ U : ℕ in atTop, ∀ (N J : ℕ) (F : ℝ), 1 ≤ F → (J:ℝ) ≤ F →
      1+Real.log (N/(U+1) : ℕ) ≤ F → N ≤ 2^J*U → F ≤ (Real.log U)^z →
      ∀ (odd : Bool) (t : ℝ), |t| ≤ (U:ℝ)^(2*p) → ∀ a b : ℕ, b ≤ N →
      ‖poly (tailMu U) odd t a b‖ ≤ 1/F^K ∧
      ‖poly (TypeTwo.partner U) odd t a b‖ ≤ 1/F^K := by
  filter_upwards [uniform src p (z*(K+2)) 2 (by norm_num)] with U hu
  obtain ⟨ly,bd⟩ := hu
  intro N J F fl hj hf cap ff odd t ht a b hb
  have lp : 0 < Real.log U := by linarith
  let V := 1/(2*(Real.log U)^(z*(K+2)))
  have pos : 0 ≤ V := by unfold V; positivity
  have pay : 2*F^(K+2)*V ≤ 1 := by
    unfold V
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul,pow_mul]
    gcongr
  have save := PartnerBand.saving K F V fl pay
  obtain ⟨l,r⟩ := PartnerBand.band U N J F V _ pos fl hj hf cap
    (source U N p V bd) odd t ht a b hb
  exact ⟨l.trans save,r.trans save⟩

theorem slotCost (a b r i : ℕ) (t E : ℝ) (hi : i ∈ Finset.range 1260)
    (pos : 0 ≤ E) (s : Star a b t E) :
    SixGrid.charge (SixGrid.slot (Finset.Ioc a b) (LaneFold.signal r t) i) ≤ (6*E)^2 := by
  unfold SixGrid.charge FockResidual.best
  apply le_trans (min_le_left _ _)
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ ∑ _j ∈ Finset.range 6, E := by
      apply Finset.sum_le_sum
      intro j hj
      have u := Finset.mem_range.mp hi
      have v := Finset.mem_range.mp hj
      rw [SixGrid.fine _ _ _ _ u v]
      exact marked a b r 7560 _ t E pos s (by decide) (by decide) (Finset.mem_range.mpr (by omega))
    _ = _ := by simp

theorem signedCost (a b r : ℕ) (t E : ℝ) (hr : r = 1 ∨ r = 5)
    (pos : 0 ≤ E) (s : Star a b t E) (ps : List ℕ) (endpt : 6*ps.prod = 1260) :
    SixGrid.signed (Finset.Ioc a b) (LaneFold.signal r t) ps ≤ 45361*E^2 := by
  rw [SixGrid.signedCost _ _ _ endpt,SixGrid.actual,SixGrid.slack]
  calc
    _ ≤ E^2 + ∑ _i ∈ Finset.range 1260, (6*E)^2 := by
      apply add_le_add (pow_le_pow_left₀ (norm_nonneg _) (six a b r t E hr s) 2)
      apply Finset.sum_le_sum
      intro i hi
      exact (sub_le_self _ (sq_nonneg _)).trans (slotCost a b r i t E hi pos s)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; norm_num; ring

theorem signed (src : VK) (p K : ℕ) :
    ∀ᶠ U : ℕ in atTop, ∀ t : ℝ, |t| ≤ (U:ℝ)^(2*p) →
      ∀ a b : ℕ, U ≤ a → a < b → b ≤ 2*a → ∀ r : ℕ, r = 1 ∨ r = 5 →
      ∀ ps : List ℕ, 6*ps.prod = 1260 →
      SixGrid.signed (Finset.Ioc a b) (LaneFold.signal r t) ps ≤ (1/(Real.log U)^K)^2 := by
  filter_upwards [uniform src p K 213 (by norm_num)] with U hu
  obtain ⟨ly,bd⟩ := hu
  intro t ht a b ua ab cap r hr ps endpt
  have lp : 0 < Real.log U := by linarith
  apply (signedCost a b r t _ hr (by positivity) (bd t ht a b ua ab cap) ps endpt).trans
  calc
    _ ≤ 213^2 * (1/(213*(Real.log U)^K))^2 := by
      apply mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = _ := by rw [← mul_pow]; congr 1; ring

end AnalyticPass
#print axioms AnalyticPass.slotCost
#print axioms AnalyticPass.signedCost
#print axioms AnalyticPass.signed
#print axioms AnalyticPass.product
#print axioms AnalyticPass.moving
#print axioms AnalyticPass.partner
#print axioms AnalyticPass.absorb
#print axioms AnalyticPass.uniform
#print axioms AnalyticPass.six
#print axioms AnalyticPass.source
#print axioms AnalyticPass.cost
