import OddBound
import JordanCut
noncomputable section
namespace SignedCut.Scales.Sieve
open RHConnections.ArithmeticFourierShortBlocks ArithmeticFunction RHConnections.ArithmeticFourierInversion RHConnections.CoherentEnergyBounds

def cut (P : Set ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ := by
  classical
  exact ⟨fun n => if ↑n.primeFactors ⊆ P then f n else 0, by simp⟩

theorem cm (P : Set ℕ) {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (cut P f).IsMultiplicative := by
  classical
  refine ⟨by simp [cut,hf.map_one],?_⟩
  intro a b h
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp only [cut,coe_mk,Nat.primeFactors_mul ha hb,Finset.coe_union,Set.union_subset_iff,
    hf.map_mul_of_coprime h]
  split_ifs <;> simp_all

theorem wm : (w 1).IsMultiplicative := by
  unfold w
  apply isMultiplicative_zeta.natCast.mul
  have u : muR.IsMultiplicative := isMultiplicative_moebius.intCast
  refine ⟨by simp [h,pmul_apply,u.map_one,(gm 1).map_one],?_⟩
  intro a b hab
  simp only [h,pmul_apply,u.map_mul_of_coprime hab,(gm 1).map_mul_of_coprime hab]
  ring

theorem smooth (P : Set ℕ) :
    cut P (w 1) * coeff 1 = cut Pᶜ (coeff 1) := by
  classical
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((cm P wm).mul (scalar_coeff_multiplicative 1)) _
    (cm Pᶜ (scalar_coeff_multiplicative 1))).mpr
  intro p i hp
  by_cases hi : i = 0
  · rw [hi,pow_zero,((cm P wm).mul (scalar_coeff_multiplicative 1)).map_one,
      (cm Pᶜ (scalar_coeff_multiplicative 1)).map_one]
  have eq (f : ArithmeticFunction ℝ)
      (e : ∀ d : ℕ, d ∣ p^i → cut P (w 1) d = f d) :
      (cut P (w 1) * coeff 1) (p^i) = (f * coeff 1) (p^i) := by
    rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [e d.1 ⟨d.2,(Nat.mem_divisorsAntidiagonal.mp hd).1.symm⟩]
  by_cases mem : p ∈ P
  · rw [eq (w 1) (by
      intro d hd
      obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
      by_cases hk : k = 0
      · simp [hk,cut]
      simp [cut,Nat.primeFactors_prime_pow hk hp,mem])]
    rw [show w 1 * coeff 1 = 1 from inverse 1]

    simp [cut,Nat.primeFactors_prime_pow hi hp,mem,hp.ne_one,hi]
  · rw [eq 1 (by
      intro d hd
      obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
      by_cases hk : k = 0
      · simp [hk,cut,w_one]

      simp [cut,Nat.primeFactors_prime_pow hk hp,mem,hp.ne_one,hk]),one_mul]
    simp [cut,Nat.primeFactors_prime_pow hi hp,mem]

def ratio (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, (p:ℝ)/(p+1)

theorem ratio_weight (d : ℕ) (hd : 0 < d) : ratio d * j d = w 1 d := by
  rw [w_prod 1 d hd,ratio,j,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have pos : (0:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  simp [g_apply]
  field_simp
  ring

open scoped Classical in
theorem torus_sum (P : Set ℕ) (X : ℕ) :
    (∑ d ∈ Finset.Ioc 0 X, if ↑d.primeFactors ⊆ P then
      ratio d * (j d * S 1 (X/d)) else 0) =
    ∑ n ∈ Finset.Ioc 0 X, cut Pᶜ (coeff 1) n := by
  rw [← smooth P, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← mul_assoc,ratio_weight d (Finset.mem_Ioc.mp hd).1]
  simp only [cut,coe_mk,S,coeff]
  split <;> simp

open scoped Classical in
def readout (P : Set ℕ) (X : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 X, if ↑d.primeFactors ⊆ P then ratio d * (j d * S 1 (X/d)) else 0

theorem interval (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (x h : ℕ) :
    inc (readout {p | p ∈ ps}) x h = mass (rest ps (Finset.Ioc x (x+h))) := by
  classical
  unfold inc readout mass
  rw [torus_sum,torus_sum,← Finset.sum_Ioc_consecutive
    (f := cut {p | p ∈ ps}ᶜ (coeff 1)) (Nat.zero_le x) (Nat.le_add_right x h),
    add_sub_cancel_left]
  have seteq : rest ps (Finset.Ioc x (x+h)) =
      (Finset.Ioc x (x+h)).filter (fun n => ↑n.primeFactors ⊆ {p | p ∈ ps}ᶜ) := by
    ext n
    rw [survives,Finset.mem_filter]
    refine and_congr_right fun hn => ⟨?_,?_⟩
    · intro avoid p mem inps
      exact avoid p inps (Nat.dvd_of_mem_primeFactors mem)
    · intro sub p mem dvd
      exact sub (Nat.mem_primeFactors.mpr ⟨hp p mem,dvd,
        (lt_of_le_of_lt (Nat.zero_le x) (Finset.mem_Ioc.mp hn).1).ne'⟩) mem
  rw [seteq, Finset.sum_filter]
  rfl

theorem mixed (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (x h : ℕ) :
    lower ps (oddSet x h) = inc (readout {2}) x h -
      inc (readout {p | p ∈ (2::ps)}) x h := by
  have a := interval [2] (by simp [Nat.prime_two]) x h
  have b := interval (2::ps) (by simpa [Nat.prime_two] using hp) x h
  rw [show {p | p ∈ [2]} = ({2} : Set ℕ) by ext; simp] at a
  rw [a,b]
  exact eq_sub_of_add_eq (decomposition ps hp (oddSet x h)).symm

end SignedCut.Scales.Sieve
