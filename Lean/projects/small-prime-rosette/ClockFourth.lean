import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

open scoped BigOperators ComplexConjugate
open Finset

noncomputable section
namespace RosetteSmallPrime.ClockFourth

variable {Q : ℕ} [NeZero Q]

def clock (s : Finset ℕ) (e : ℕ → ZMod Q) (b : ℕ → ℝ) (t : ZMod Q) : ℂ :=
  ∑ d ∈ s, (b d : ℂ) * ZMod.stdAddChar (t * e d)

private theorem orth (u v : ZMod Q) :
    ∑ t : ZMod Q, ZMod.stdAddChar (t*u) * conj (ZMod.stdAddChar (t*v)) =
      if u = v then (Q : ℂ) else 0 := by
  have hc (x : ZMod Q) : conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    have hpos : 0 < ringChar (ZMod Q) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos Q
    exact AddChar.starComp_apply hpos x
  simp_rw [hc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q), ZMod.card]
  simp [sub_eq_zero]

theorem second_moment (s : Finset ℕ) (e : ℕ → ZMod Q) (b : ℕ → ℝ)
    (hinj : Set.InjOn e (↑s : Set ℕ)) :
    ∑ t : ZMod Q, ‖clock s e b t‖^2 = (Q : ℝ) * ∑ d ∈ s, b d^2 := by
  have hs (t : ZMod Q) : clock s e b t * conj (clock s e b t) =
      ∑ d ∈ s, ∑ f ∈ s, (b d * b f : ℂ) *
        (ZMod.stdAddChar (t*e d) * conj (ZMod.stdAddChar (t*e f))) := by
    simp only [clock, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro f hf
    ring
  have h : ∑ t : ZMod Q, clock s e b t * conj (clock s e b t) =
      (Q : ℂ) * ∑ d ∈ s, (b d : ℂ)^2 := by
    simp_rw [hs]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, orth]
    have he (f : ℕ) (hf : f ∈ s) : e d = e f ↔ d = f :=
      ⟨fun h => hinj hd hf h, congrArg e⟩
    calc
      _ = ∑ f ∈ s, if d = f then (b d * b f : ℂ) * Q else 0 := by
        apply Finset.sum_congr rfl
        intro f hf
        by_cases hh : d = f <;> simp [he f hf, hh]
      _ = _ := by simp [hd]; ring
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h

def products (s : Finset ℕ) : Finset ℕ :=
  (s ×ˢ s).image fun a => a.1*a.2

def coefficient (s : Finset ℕ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ s ×ˢ s, if a.1*a.2 = n then b a.1*b a.2 else 0

theorem clock_squared (s : Finset ℕ) (e : ℕ → ZMod Q) (b : ℕ → ℝ)
    (hadd : ∀ d ∈ s, ∀ f ∈ s, e (d*f) = e d + e f) (t : ZMod Q) :
    clock (products s) e (coefficient s b) t = clock s e b t ^ 2 := by
  classical
  unfold clock coefficient
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [sq, Finset.sum_mul_sum]
  conv_rhs => rw [← Finset.sum_product']
  apply Finset.sum_congr rfl
  rintro ⟨d,f⟩ h
  obtain ⟨hd,hf⟩ := Finset.mem_product.mp h
  have hp : d*f ∈ products s := Finset.mem_image_of_mem _ h
  simp only [apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.ofReal_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, hp, ite_true, hadd d hd f hf, mul_add, AddChar.map_add_eq_mul]
  ring

theorem fourth_moment (s : Finset ℕ) (e : ℕ → ZMod Q) (b : ℕ → ℝ)
    (hadd : ∀ d ∈ s, ∀ f ∈ s, e (d*f) = e d + e f)
    (hinj : Set.InjOn e (↑(products s) : Set ℕ)) :
    ∑ t : ZMod Q, ‖clock s e b t‖^4 =
      (Q : ℝ) * ∑ n ∈ products s, (coefficient s b n)^2 := by
  have h := second_moment (products s) e (coefficient s b) hinj
  simp_rw [clock_squared s e b hadd, norm_pow, ← pow_mul] at h
  exact h

/-- The physical wheels, in the original normalization Q/q_p turns per clock step. -/
def primes (X : ℕ) := (range (X+1)).filter fun p => p.Prime ∧ p*p ≤ X
def wheel (X p : ℕ) := p ^ Nat.log p X
def period (X : ℕ) := ∏ p ∈ primes X, wheel X p
def stride (X p : ℕ) := ∏ r ∈ (primes X).erase p, wheel X r
def index (X d : ℕ) := ∑ p ∈ primes X, d.factorization p * stride X p
def frequency (X d : ℕ) : ZMod (period X) := index X d
def support (X : ℕ) :=
  (Icc 1 X).filter fun d => d.primeFactors ⊆ primes X

private theorem prime_of_mem {X p : ℕ} (hp : p ∈ primes X) : p.Prime :=
  (mem_filter.mp hp).2.1

instance (X : ℕ) : NeZero (period X) :=
  ⟨(Finset.prod_pos (fun _ hp => pow_pos (prime_of_mem hp).pos _)).ne'⟩

theorem stride_eq_div {X p : ℕ} (hp : p ∈ primes X) : stride X p = period X / wheel X p := by
  have hpos : 0 < wheel X p := pow_pos (prime_of_mem hp).pos _
  unfold period
  rw [← Finset.prod_erase_mul _ _ hp, Nat.mul_div_cancel _ hpos]
  rfl

private theorem index_add {X d f : ℕ} (hd : d ≠ 0) (hf : f ≠ 0) :
    index X (d*f) = index X d + index X f := by
  simp [index, Nat.factorization_mul hd hf, add_mul, Finset.sum_add_distrib]

private theorem coordinate {X p : ℕ} (hp : p ∈ primes X) (d : ℕ) :
    index X d ≡ d.factorization p * stride X p [MOD wheel X p] := by
  unfold index
  rw [← Finset.sum_erase_add _ _ hp]
  suffices hz : wheel X p ∣ ∑ r ∈ (primes X).erase p, d.factorization r * stride X r by
    simpa using hz.modEq_zero_nat.add_right (d.factorization p * stride X p)
  refine Finset.dvd_sum fun r hr => dvd_mul_of_dvd_right ?_ _
  apply Finset.dvd_prod_of_mem
  exact Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hr).symm, hp⟩

private theorem coprime_stride {X p : ℕ} (hp : p ∈ primes X) :
    (wheel X p).Coprime (stride X p) := by
  apply Nat.Coprime.prod_right
  intro r hr
  exact Nat.coprime_pow_primes _ _ (prime_of_mem hp)
    (prime_of_mem (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr).symm

private theorem two_pow_bound (k : ℕ) : 2*(k+3) < 2^(k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+3 = (k+3)+1 by omega, pow_succ]
    omega

private theorem three_pow_bound (k : ℕ) : 2*(k+1) < 3^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem double_log_lt {X p : ℕ} (hX : 8 ≤ X) (hp : p ∈ primes X) :
    2*Nat.log p X < wheel X p := by
  have hpp := prime_of_mem hp
  have hs := (Finset.mem_filter.mp hp).2.2
  unfold wheel
  by_cases he : p = 2
  · subst p
    have h : 3 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hX
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, Nat.add_comm 3 k]
    exact two_pow_bound k
  · have h3 : 3 ≤ p := by have := hpp.two_le; omega
    have h : 1 ≤ Nat.log p X := Nat.le_log_of_pow_le hpp.one_lt (by
      rw [pow_one]; exact le_trans (Nat.le_mul_self _) hs)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, Nat.add_comm 1 k]
    exact (three_pow_bound k).trans_le (Nat.pow_le_pow_left h3 _)

private theorem support_pos {X d : ℕ} (h : d ∈ support X) : 0 < d :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1

private theorem prod_digit_lt {X n p : ℕ} (hX : 8 ≤ X) (hp : p ∈ primes X)
    (hn : n ∈ products (support X)) : n.factorization p < wheel X p := by
  obtain ⟨⟨d,f⟩,hd, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hd,hf⟩ := Finset.mem_product.mp hd
  have hb {v : ℕ} (hv : v ∈ support X) : v.factorization p ≤ Nat.log p X := by
    apply Nat.le_log_of_pow_le (prime_of_mem hp).one_lt
    exact (Nat.le_of_dvd (support_pos hv) (Nat.ordProj_dvd _ _)).trans
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
  simpa [Nat.factorization_mul (support_pos hd).ne' (support_pos hf).ne'] using
    lt_of_le_of_lt (Nat.add_le_add (hb hd) (hb hf))
      (show Nat.log p X + Nat.log p X < wheel X p by
        simpa [two_mul] using double_log_lt hX hp)

private theorem prod_nonzero {X n : ℕ} (hn : n ∈ products (support X)) : n ≠ 0 := by
  obtain ⟨⟨d,f⟩,hd,rfl⟩ := Finset.mem_image.mp hn
  exact Nat.mul_ne_zero (support_pos (Finset.mem_product.mp hd).1).ne'
    (support_pos (Finset.mem_product.mp hd).2).ne'

private theorem prod_outside {X n p : ℕ} (hn : n ∈ products (support X))
    (hp : p ∉ primes X) : n.factorization p = 0 := by
  obtain ⟨⟨d,f⟩,hd,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hd,hf⟩ := Finset.mem_product.mp hd
  have hz {v : ℕ} (hv : v ∈ support X) : v.factorization p = 0 := by
    have hnot : p ∉ v.primeFactors := fun h => hp ((Finset.mem_filter.mp hv).2 h)
    simpa [← Nat.support_factorization] using (Finsupp.notMem_support_iff.mp hnot)
  simp [Nat.factorization_mul (support_pos hd).ne' (support_pos hf).ne', hz hd, hz hf]

theorem injective_on_products {X : ℕ} (hX : 8 ≤ X) :
    Set.InjOn (frequency X) (↑(products (support X)) : Set ℕ) := by
  intro n hn m hm h
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  apply Nat.factorization_inj (prod_nonzero hn) (prod_nonzero hm)
  ext p
  by_cases hp : p ∈ primes X
  · have he' := he.of_dvd (Finset.dvd_prod_of_mem (wheel X) hp)
    have hg := ((coordinate hp n).symm.trans he').trans (coordinate hp m)
    exact (Nat.ModEq.cancel_right_of_coprime (coprime_stride hp) hg).eq_of_lt_of_lt
      (prod_digit_lt hX hp hn) (prod_digit_lt hX hp hm)
  · simp [prod_outside hn hp, prod_outside hm hp]

/-- The exact fourth moment on the actual small prime-power fair clock,
    valid for arbitrary real coefficients. No alias hypothesis is an input. -/
theorem small_prime_fourth {X : ℕ} (hX : 8 ≤ X) (b : ℕ → ℝ) :
    ∑ t : ZMod (period X), ‖clock (support X) (frequency X) b t‖^4 =
      (period X : ℝ) * ∑ n ∈ products (support X), (coefficient (support X) b n)^2 := by
  refine fourth_moment _ _ _ ?_ (injective_on_products hX)
  intro d hd f hf
  simp [frequency, index_add (support_pos hd).ne' (support_pos hf).ne']

/-- The actual Mertens coefficient uses integer division at the cutoff. -/
def mertensCoefficient (X d : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 (X/d), ((ArithmeticFunction.moebius j : ℤ) : ℝ)

theorem small_prime_second {X : ℕ} (hX : 8 ≤ X) (b : ℕ → ℝ) :
    ∑ t : ZMod (period X), ‖clock (support X) (frequency X) b t‖^2 =
      (period X : ℝ) * ∑ d ∈ support X, (b d)^2 := by
  apply second_moment
  apply (injective_on_products hX).mono
  intro d hd
  have h1 : 1 ∈ support X := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩
  exact Finset.mem_image.mpr ⟨(d,1),Finset.mem_product.mpr ⟨hd,h1⟩, by simp⟩

theorem fair_fourth {X : ℕ} (hX : 8 ≤ X) :
    (∑ t : ZMod (period X), ‖clock (support X) (frequency X) (mertensCoefficient X) t‖^4) /
      period X = ∑ n ∈ products (support X), (coefficient (support X) (mertensCoefficient X) n)^2 := by
  rw [small_prime_fourth hX]
  have h : (period X : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (period X)
  field_simp

/-- Summing the grouped squared weights recovers the squared total weight. -/
theorem sum_coeff_squares (s : Finset ℕ) (b : ℕ → ℝ) :
    ∑ n ∈ products s, coefficient s (fun d => b d ^ 2) n = (∑ d ∈ s, b d ^ 2)^2 := by
  have h := clock_squared (Q := 1) s (fun _ => 0) (fun d => b d^2)
    (by intros; simp) 0
  simp only [clock, zero_mul, AddChar.map_zero_eq_one, mul_one] at h
  exact_mod_cast h

theorem coefficient_sq_le {n : ℕ} (hn : n ≠ 0) (s : Finset ℕ) (b : ℕ → ℝ) :
    coefficient s b n ^ 2 ≤ (n.divisors.card : ℝ) * coefficient s (fun d => b d^2) n := by
  let S := (s ×ˢ s).filter fun a => a.1*a.2 = n
  have hm {a : ℕ × ℕ} (h : a ∈ S) : a.1*a.2 = n := (Finset.mem_filter.mp h).2
  have hsize : S.card ≤ n.divisors.card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro a h
      exact Nat.mem_divisors.mpr ⟨⟨a.2,(hm h).symm⟩,hn⟩
    · intro a ha d hd he
      have hp : 0 < a.1 := Nat.pos_of_ne_zero (by
        intro hz
        apply hn
        simpa [hz] using (hm ha).symm)
      apply Prod.ext he
      exact Nat.eq_of_mul_eq_mul_left hp (by simpa only [he] using (hm ha).trans (hm hd).symm)
  have hcoef (f : ℕ → ℝ) : coefficient s f n = ∑ a ∈ S, f a.1*f a.2 := by
    simp [S, coefficient, Finset.sum_filter]
  rw [hcoef, hcoef]
  calc
    _ ≤ (S.card : ℝ) * ∑ a ∈ S, (b a.1 * b a.2)^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      simp_rw [mul_pow]
      gcongr

/-- Any divisor envelope bounding the occupied products controls the fourth moment. -/
theorem fair_fourth_le {X : ℕ} (hX : 8 ≤ X) (b : ℕ → ℝ) (K : ℝ)
    (hK : ∀ n ∈ products (support X), (n.divisors.card : ℝ) ≤ K) :
    (∑ t : ZMod (period X), ‖clock (support X) (frequency X) b t‖^4) / period X ≤
      K * (∑ d ∈ support X, b d^2)^2 := by
  have hpos : (period X : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (period X)
  rw [small_prime_fourth hX, mul_div_cancel_left₀ _ hpos, ← sum_coeff_squares, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => (coefficient_sq_le (prod_nonzero hn) _ _).trans ?_
  apply mul_le_mul_of_nonneg_right (hK n hn)
  unfold coefficient
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> positivity

end RosetteSmallPrime.ClockFourth
