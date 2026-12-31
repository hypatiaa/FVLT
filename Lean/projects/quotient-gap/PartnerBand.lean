import TypeTwo
open ArithmeticFunction TypeTwo
noncomputable section
namespace PartnerBand

def wave (odd : Bool) (t : ℝ) (d : ℕ) : ℂ :=
  (chi odd d : ℂ) * Complex.exp (↑(-t * Real.log d) * Complex.I) / d

theorem mult (odd : Bool) (t : ℝ) (d q : ℕ) (hd : 0 < d) (hq : 0 < q) :
    wave odd t (d*q) = wave odd t d * wave odd t q := by
  unfold wave
  rw [multiplicative,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    mul_add,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_mul,Nat.cast_mul]
  ring

theorem decay (odd : Bool) (t : ℝ) (q : ℕ) :
    ‖wave odd t q‖ ≤ (q:ℝ)⁻¹ := by
  have a : |chi odd q| ≤ 1 := by
    unfold chi mark
    have h := Nat.mod_lt q (by decide : 0 < 6)
    generalize q%6 = u at *
    interval_cases u <;> cases odd <;> norm_num
  unfold wave
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast,
    Complex.norm_exp_ofReal_mul_I,mul_one,← one_div]
  exact div_le_div_of_nonneg_right a (by positivity)

def poly (f : ArithmeticFunction ℤ) (odd : Bool) (t : ℝ) (A B : ℕ) :=
  ∑ d ∈ Finset.Ioc A B, (f d : ℂ) * wave odd t d

def rect (U B : ℕ) := Finset.Ioc U B ×ˢ Finset.Icc 1 (B/(U+1))

theorem support (U B k : ℕ) (hk : k ≤ B) :
    (rect U B).filter (fun p => p.1*p.2 = k) =
      k.divisorsAntidiagonal.filter (fun p => U < p.1) := by
  ext p
  simp only [rect,Finset.mem_filter,Finset.mem_product,Finset.mem_Ioc,Finset.mem_Icc,
    Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨⟨⟨u,_⟩,q,_⟩,e⟩
    exact ⟨⟨e,by rw [← e]; exact mul_ne_zero (by omega) (by omega)⟩,u⟩
  · rintro ⟨⟨e,ne⟩,u⟩
    have q : 1 ≤ p.2 := by
      by_contra! z
      rw [show p.2 = 0 by omega,mul_zero] at e
      omega
    have l := Nat.mul_le_mul_left p.1 q
    rw [mul_one] at l
    refine ⟨⟨⟨u,by omega⟩,q,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩,e⟩
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ u).trans (e.le.trans hk)

theorem fiberSum (U B k : ℕ) (hk : k ≤ B) :
    (partner U k : ℂ) = ∑ p ∈ rect U B, if p.1*p.2 = k then
      (moebius p.1 : ℂ) else 0 := by
  rw [← Finset.sum_filter,support U B k hk,partnerTail,ArithmeticFunction.mul_apply,
    Int.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have v := (Nat.mem_divisorsAntidiagonal.mp hp).2
  have z : p.2 ≠ 0 := fun h => v (by rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1,h,mul_zero])
  rw [natCoe_apply,zeta_apply_ne z,Nat.cast_one,mul_one]
  change ((moebius p.1 - (if p.1 ≤ U then moebius p.1 else 0) : ℤ) : ℂ) = _
  by_cases u : U < p.1
  · simp [u,not_le.mpr u]
  · simp [u,le_of_not_gt u]

theorem regroup (U A B : ℕ) (odd : Bool) (t : ℝ) :
    poly (partner U) odd t A B =
    ∑ p ∈ rect U B, if p.1*p.2 ∈ Finset.Ioc A B then
      (moebius p.1 : ℂ) * wave odd t (p.1*p.2) else 0 := by
  unfold poly
  have e (k : ℕ) (hk : k ∈ Finset.Ioc A B) :
      (partner U k : ℂ) * wave odd t k =
      ∑ p ∈ rect U B, if p.1*p.2 = k then (moebius p.1 : ℂ)*wave odd t (p.1*p.2) else 0 := by
    rw [fiberSum U B k (Finset.mem_Ioc.mp hk).2,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    by_cases a : p.1*p.2 = k <;> simp [a]
  rw [Finset.sum_congr rfl e,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp

theorem slice (U A B q : ℕ) (hq : 0 < q) :
    (Finset.Ioc U B).filter (fun d => d*q ∈ Finset.Ioc A B) =
      Finset.Ioc (max U (A/q)) (B/q) := by
  ext d
  simp only [Finset.mem_filter,Finset.mem_Ioc,max_lt_iff,
    Nat.div_lt_iff_lt_mul hq,Nat.le_div_iff_mul_le hq]
  have e := Nat.mul_le_mul_left d (show 1 ≤ q from hq)
  rw [mul_one] at e
  omega

theorem transpose (U A B : ℕ) (odd : Bool) (t : ℝ) :
    poly (partner U) odd t A B =
      ∑ q ∈ Finset.Icc 1 (B/(U+1)), wave odd t q *
        poly moebius odd t (max U (A/q)) (B/q) := by
  rw [regroup,rect,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  have pos : 0 < q := (Finset.mem_Icc.mp hq).1
  simp only [← Finset.sum_filter]
  rw [slice U A B q pos,poly,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have a := (Finset.mem_Ioc.mp hd).1
  rw [mult odd t d q (by omega) pos]
  ring

theorem transfer (U A B : ℕ) (odd : Bool) (t V : ℝ) (hv : 0 ≤ V)
    (src : ∀ l r : ℕ, U ≤ l → r ≤ B → l < r → ‖poly moebius odd t l r‖ ≤ V) :
    ‖poly (partner U) odd t A B‖ ≤ V*(1+Real.log (B/(U+1) : ℕ)) := by
  rw [transpose]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 (B/(U+1)), V*(q:ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro q _
      have a : ‖poly moebius odd t (max U (A/q)) (B/q)‖ ≤ V := by
        by_cases p : max U (A/q) < B/q
        · exact src _ _ (le_max_left _ _) (Nat.div_le_self _ _) p
        · simpa [poly, Finset.Ioc_eq_empty_of_le (le_of_not_gt p)] using hv
      rw [norm_mul,mul_comm V]
      exact mul_le_mul (decay odd t q) a (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hv
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
        using harmonic_le_one_add_log (B/(U+1))

def lane (r : ℕ) (t : ℝ) (a b : ℕ) :=
  ∑ d ∈ Finset.Ioc a b, (moebius d : ℂ) * (mark r d : ℂ) *
    Complex.exp (↑(-t * Real.log d) * Complex.I) / d

theorem residues (odd : Bool) (t : ℝ) (a b : ℕ) :
    poly moebius odd t a b = lane 1 t a b + (if odd then (-1:ℂ) else 1)*lane 5 t a b := by
  unfold poly lane
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold wave chi
  cases odd <;> norm_num <;> ring

def Source (U B : ℕ) (t V : ℝ) : Prop :=
  ∀ a b : ℕ, U ≤ a → b ≤ B → a < b → b ≤ 2*a →
    ∀ r : ℕ, r = 1 ∨ r = 5 → ‖lane r t a b‖ ≤ V

theorem block (U B a b : ℕ) (odd : Bool) (t V : ℝ) (src : Source U B t V)
    (ha : U ≤ a) (hb : b ≤ B) (lt : a < b) (cap : b ≤ 2*a) :
    ‖poly moebius odd t a b‖ ≤ 2*V := by
  rw [residues]
  apply (norm_add_le _ _).trans
  rw [norm_mul,show ‖(if odd then (-1:ℂ) else 1)‖ = 1 by cases odd <;> simp,one_mul,two_mul]
  exact add_le_add (src a b ha hb lt cap 1 (Or.inl rfl)) (src a b ha hb lt cap 5 (Or.inr rfl))

theorem cover (U B a b J : ℕ) (odd : Bool) (t V : ℝ) (hv : 0 ≤ V) (src : Source U B t V)
    (ha : U ≤ a) (hb : b ≤ B) (lt : a < b) (cap : b ≤ 2^J*a) :
    ‖poly moebius odd t a b‖ ≤ J*(2*V) := by
  induction J generalizing a with
  | zero => simp at cap; omega
  | succ J ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    by_cases p : b ≤ 2*a
    · exact (block U B a b odd t V src ha hb lt p).trans (le_add_of_nonneg_left (by positivity))
    have q : a ≤ 2*a := by omega
    have e : poly moebius odd t a b =
        poly moebius odd t a (2*a) + poly moebius odd t (2*a) b := by
      unfold poly
      have dis : Disjoint (Finset.Ioc a (2*a)) (Finset.Ioc (2*a) b) := by
        apply Finset.disjoint_left.mpr
        intro d u v
        simp only [Finset.mem_Ioc] at u v
        omega
      rw [← Finset.sum_union dis]
      congr 1
      ext d
      simp only [Finset.mem_union,Finset.mem_Ioc]
      omega
    rw [e,add_comm ((J:ℝ)*(2*V))]
    rw [pow_succ,mul_assoc] at cap
    have z : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h] at cap; omega
    exact (norm_add_le _ _).trans (add_le_add
      (block U B a (2*a) odd t V src ha (by omega) (by omega) le_rfl)
      (ih (2*a) (by omega) (by omega) cap))

theorem both (U A B J : ℕ) (odd : Bool) (t V : ℝ) (hv : 0 ≤ V)
    (src : Source U B t V) (cap : B ≤ 2^J*U) :
    ‖poly (tailMu U) odd t A B‖ ≤ J*(2*V) ∧
    ‖poly (partner U) odd t A B‖ ≤ J*(2*V)*(1+Real.log (B/(U+1) : ℕ)) := by
  have s (a b : ℕ) (ha : U ≤ a) (hb : b ≤ B) (lt : a < b) :=
    cover U B a b J odd t V hv src ha hb lt
      (hb.trans (cap.trans (Nat.mul_le_mul_left _ ha)))
  refine ⟨?_,transfer U A B odd t _ (by positivity) s⟩
  have eq : poly (tailMu U) odd t A B = poly moebius odd t (max U A) B := by
    unfold poly
    have u : Finset.Ioc (max U A) B ⊆ Finset.Ioc A B := by
      intro d hd
      simp only [Finset.mem_Ioc,max_lt_iff] at *
      omega
    rw [← Finset.sum_subset u (f := fun d => (tailMu U d : ℂ) * wave odd t d) (by
      intro d hd ne
      simp only [Finset.mem_Ioc,max_lt_iff] at hd ne
      rw [(lowVanish U d (by omega)).1,Int.cast_zero,zero_mul])]
    apply Finset.sum_congr rfl
    intro d hd
    have z := (max_lt_iff.mp (Finset.mem_Ioc.mp hd).1).1
    have e : tailMu U d = moebius d := by
      change moebius d - (if d ≤ U then moebius d else 0) = _
      simp [not_le.mpr z]
    rw [e]
  rw [eq]
  by_cases p : max U A < B
  · exact s _ _ (le_max_left _ _) le_rfl p
  · simp [poly,Finset.Ioc_eq_empty_of_le (le_of_not_gt p)]
    positivity
theorem budget (J : ℕ) (V L F : ℝ) (hv : 0 ≤ V) (hl : 1 ≤ L)
    (hj : (J:ℝ) ≤ L) (hf : F ≤ L) :
    J*(2*V) ≤ 2*L^2*V ∧ J*(2*V)*F ≤ 2*L^2*V := by
  have q : J*(2*V)*L ≤ 2*L^2*V := by
    have h := mul_le_mul_of_nonneg_right hj (show 0 ≤ 2*V*L by positivity)
    linarith
  exact ⟨(le_mul_of_one_le_right (by positivity) hl).trans q,
    (mul_le_mul_of_nonneg_left hf (by positivity)).trans q⟩

theorem band (U B J : ℕ) (L V T : ℝ) (hv : 0 ≤ V) (hl : 1 ≤ L)
    (hj : (J:ℝ) ≤ L) (hf : 1+Real.log (B/(U+1) : ℕ) ≤ L)
    (cap : B ≤ 2^J*U)
    (src : ∀ t : ℝ, |t| ≤ T → Source U B t V) :
    ∀ (odd : Bool) (t : ℝ), |t| ≤ T → ∀ a b : ℕ, b ≤ B →
      ‖poly (tailMu U) odd t a b‖ ≤ 2*L^2*V ∧
      ‖poly (partner U) odd t a b‖ ≤ 2*L^2*V := by
  intro odd t ht a b hb
  have sub : Source U b t V := by
    intro x y hx hy
    exact src t ht x y hx (hy.trans hb)
  have h : 1+Real.log (b/(U+1) : ℕ) ≤ L := by
    by_cases z : b/(U+1) = 0
    · simpa [z] using hl
    apply le_trans _ hf
    have p : 0 < b/(U+1) := Nat.pos_of_ne_zero z
    exact add_le_add le_rfl (Real.log_le_log (by exact_mod_cast p)
      (by exact_mod_cast Nat.div_le_div_right hb))
  obtain ⟨l,r⟩ := both U a b J odd t V hv sub (hb.trans cap)
  obtain ⟨p,q⟩ := budget J V L _ hv hl hj h
  exact ⟨l.trans p,r.trans q⟩

theorem saving (K : ℕ) (L V : ℝ) (hl : 1 ≤ L)
    (src : 2*L^(K+2)*V ≤ 1) : 2*L^2*V ≤ 1/L^K := by
  rw [le_div_iff₀ (by positivity),show 2*L^2*V*L^K = 2*L^(K+2)*V by ring]
  exact src
theorem semiprime (p q U : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (lo : p ≤ U) (hi : U < q) : partner U (p*q) = 0 := by
  have z : p*q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  have n : p*q ≠ 1 := by
    have e := Nat.mul_le_mul_left p hq.one_le
    rw [mul_one] at e
    exact ne_of_gt (hp.one_lt.trans_le e)
  have a : (p*q).divisors.filter (fun d => d ≤ U) = {1,p} := by
    ext d
    simp only [Finset.mem_filter,Nat.mem_divisors,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd,_⟩,u⟩
      have nd : ¬ q ∣ d := by
        intro v
        have pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp [z] at hd)
        exact (not_le_of_gt (lt_of_le_of_lt u hi)) (Nat.le_of_dvd pos v)
      exact (Nat.dvd_prime hp).mp ((hq.coprime_iff_not_dvd.mpr nd).symm.dvd_of_dvd_mul_right hd)
    · rintro (rfl|rfl)
      · exact ⟨⟨one_dvd _,z⟩,hp.one_le.trans lo⟩
      · exact ⟨⟨dvd_mul_right _ _,z⟩,lo⟩
  change (1 : ArithmeticFunction ℤ) (p*q) -
    (truncMu U * (zeta : ArithmeticFunction ℤ)) (p*q) = 0
  rw [coe_mul_zeta_apply]
  change (1 : ArithmeticFunction ℤ) (p*q) -
    (∑ d ∈ (p*q).divisors, if d ≤ U then moebius d else 0) = 0
  rw [← Finset.sum_filter,a,Finset.sum_insert (by simp [Ne.symm hp.ne_one]),
    Finset.sum_singleton,moebius_apply_prime hp,moebius_apply_one]
  simp [n]

theorem neighbors :
    partner 30 899 = 0 ∧ partner 30 901 = 0 := by
  exact ⟨semiprime 29 31 30 (by decide) (by decide) (by decide) (by decide),
    semiprime 17 53 30 (by decide) (by decide) (by decide) (by decide)⟩
end PartnerBand

#print axioms PartnerBand.mult
#print axioms PartnerBand.decay
#print axioms PartnerBand.support
#print axioms PartnerBand.fiberSum
#print axioms PartnerBand.regroup
#print axioms PartnerBand.slice
#print axioms PartnerBand.transpose
#print axioms PartnerBand.transfer
#print axioms PartnerBand.residues
#print axioms PartnerBand.block
#print axioms PartnerBand.cover
#print axioms PartnerBand.both
#print axioms PartnerBand.budget
#print axioms PartnerBand.band
#print axioms PartnerBand.saving
#print axioms PartnerBand.semiprime
#print axioms PartnerBand.neighbors
