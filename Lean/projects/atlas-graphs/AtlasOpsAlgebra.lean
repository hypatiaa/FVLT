import PolyParity

open PrimePairSwap LayerBalance PolyParity Polynomial

namespace AtlasOpsAlgebra

section NatOperations

/-- Totalized single-pair prime swap on ℕ (equals invFun [ab] on the unbounded domain). -/
def totalSwap (ab : ℕ × ℕ) (n : ℕ) : ℕ :=
  if (ab.1 ∣ n) ≠ (ab.2 ∣ n) then swapPair ab n else n

/-- Multiplying by a fixed prime q (climbs the layerOf axis by +1 per step). -/
def mulPrime (q n : ℕ) : ℕ := q * n

lemma totalSwap_of_pos {p q n : ℕ} (h : (p ∣ n) ≠ (q ∣ n)) :
    totalSwap (p, q) n = swapPair (p, q) n := by
  unfold totalSwap; rw [ite_eq_left h]

lemma totalSwap_of_neg {p q n : ℕ} (h : ¬ ((p ∣ n) ≠ (q ∣ n))) :
    totalSwap (p, q) n = n := by
  unfold totalSwap; rw [ite_eq_right h]

lemma swapPair_apply_left {p q n : ℕ} (hp : p ∣ n) : swapPair (p, q) n = (n / p) * q := by
  unfold swapPair; rw [ite_eq_left hp]

lemma swapPair_apply_right {p q n : ℕ} (hnp : ¬ p ∣ n) : swapPair (p, q) n = (n / q) * p := by
  unfold swapPair; rw [ite_eq_right hnp]

lemma prime_swap_cancel {p q n : ℕ} (hq : Nat.Prime q) (hd : p ∣ n) :
    ((n / p) * q) / q * p = n := by
  rw [Nat.mul_div_cancel _ hq.pos, Nat.div_mul_cancel hd]

lemma not_dvd_swap_self {p q n : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hsq : Squarefree n) (hpn : p ∣ n) : ¬ p ∣ (n / p) * q := by
  intro hd
  rcases hp.dvd_mul.mp hd with h1 | h2
  · have hpp : p * p ∣ n := by
      rcases h1 with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hm := Nat.div_mul_cancel hpn
      rw [hk] at hm
      linarith
    exact hp.not_isUnit (hsq p hpp)
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h2)

/-- 1A. Involution property of totalSwap (p, q) on squarefree integers. -/
theorem totalSwap_involutive {p q n : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hsq : Squarefree n) :
    totalSwap (p, q) (totalSwap (p, q) n) = n := by
  by_cases hxor : (p ∣ n) ≠ (q ∣ n)
  · rw [totalSwap_of_pos hxor]
    by_cases hpn : p ∣ n
    · rw [swapPair_apply_left hpn]
      have hnp' : ¬ p ∣ (n / p) * q := not_dvd_swap_self hp hq hpq hsq hpn
      have hq' : q ∣ (n / p) * q := dvd_mul_left q (n / p)
      have hxor' : (p ∣ (n / p) * q) ≠ (q ∣ (n / p) * q) := fun h => hnp' (h.symm ▸ hq')
      rw [totalSwap_of_pos hxor', swapPair_apply_right hnp']
      exact prime_swap_cancel hq hpn
    · have hqn : q ∣ n := by
        by_contra hnq; exact hxor (propext ⟨fun h => absurd h hpn, fun h => absurd h hnq⟩)
      rw [swapPair_apply_right hpn]
      have hnq' : ¬ q ∣ (n / q) * p := not_dvd_swap_self hq hp hpq.symm hsq hqn
      have hp' : p ∣ (n / q) * p := dvd_mul_left p (n / q)
      have hxor' : (p ∣ (n / q) * p) ≠ (q ∣ (n / q) * p) := fun h => hnq' (h ▸ hp')
      rw [totalSwap_of_pos hxor', swapPair_apply_left hp']
      exact prime_swap_cancel hp hqn
  · rw [totalSwap_of_neg hxor, totalSwap_of_neg hxor]

lemma totalSwap_preserves_squarefree {p q n : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hsq : Squarefree n) : Squarefree (totalSwap (p, q) n) := by
  by_cases hxor : (p ∣ n) ≠ (q ∣ n)
  · rw [totalSwap_of_pos hxor]
    by_cases hpn : p ∣ n
    · have hqn : ¬ q ∣ n := fun h => hxor (propext ⟨fun _ => h, fun _ => hpn⟩)
      rw [swapPair_apply_left hpn]
      exact prime_swap_squarefree hq hsq hpn hqn
    · have hqn : q ∣ n := by
        by_contra hnq; exact hxor (propext ⟨fun h => absurd h hpn, fun h => absurd h hnq⟩)
      rw [swapPair_apply_right hpn]
      exact prime_swap_squarefree hp hsq hqn hpn
  · rw [totalSwap_of_neg hxor]; exact hsq

lemma totalSwap_preserves_layerOf {p q n : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hsq : Squarefree n) : layerOf (totalSwap (p, q) n) = layerOf n := by
  by_cases hxor : (p ∣ n) ≠ (q ∣ n)
  · rw [totalSwap_of_pos hxor]
    by_cases hpn : p ∣ n
    · rw [swapPair_apply_left hpn]
      exact prime_swap_preserves_layer hp hq hpn hsq.ne_zero
    · have hqn : q ∣ n := by
        by_contra hnq; exact hxor (propext ⟨fun h => absurd h hpn, fun h => absurd h hnq⟩)
      rw [swapPair_apply_right hpn]
      exact prime_swap_preserves_layer hq hp hqn hsq.ne_zero
  · rw [totalSwap_of_neg hxor]

lemma totalSwap_dvd_other {p q r n : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpr : r ≠ p) (hqr : r ≠ q) :
    r ∣ totalSwap (p, q) n ↔ r ∣ n := by
  by_cases hxor : (p ∣ n) ≠ (q ∣ n)
  · rw [totalSwap_of_pos hxor]
    by_cases hpn : p ∣ n
    · rw [swapPair_apply_left hpn]
      exact prime_swap_div_iff hp hq hr hpr hqr hpn
    · have hqn : q ∣ n := by
        by_contra hnq; exact hxor (propext ⟨fun h => absurd h hpn, fun h => absurd h hnq⟩)
      rw [swapPair_apply_right hpn]
      exact prime_swap_div_iff hq hp hr hqr hpr hqn
  · rw [totalSwap_of_neg hxor]

/-- Helper: dividing and multiplying by coprime primes commutes on ℕ. -/
lemma swap_arith_comm {a b c d n : ℕ} (ha : Nat.Prime a) (hc : Nat.Prime c) (hac : a ≠ c)
    (han : a ∣ n) (hcn : c ∣ n) :
    (((n / a) * b) / c) * d = (((n / c) * d) / a) * b := by
  have hcop : Nat.Coprime a c := (Nat.coprime_primes ha hc).mpr hac
  have hac_dvd : a * c ∣ n := hcop.mul_dvd_of_dvd_of_dvd han hcn
  rcases hac_dvd with ⟨k, rfl⟩
  have h1 : a * c * k / a = c * k := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ ha.pos]
  have h2 : c * k * b / c = k * b := by
    rw [show c * k * b = c * (k * b) by ring, Nat.mul_div_cancel_left _ hc.pos]
  have h3 : a * c * k / c = a * k := by
    rw [show a * c * k = c * (a * k) by ring, Nat.mul_div_cancel_left _ hc.pos]
  have h4 : a * k * d / a = k * d := by
    rw [show a * k * d = a * (k * d) by ring, Nat.mul_div_cancel_left _ ha.pos]
  rw [h1, h2, h3, h4]; ring

/-- 1B. Exact commutation of disjoint prime-pair swaps on ALL integers n : ℕ! -/
theorem totalSwap_comm {p₁ q₁ p₂ q₂ n : ℕ}
    (hp₁ : Nat.Prime p₁) (hq₁ : Nat.Prime q₁) (hp₂ : Nat.Prime p₂) (hq₂ : Nat.Prime q₂)
    (hd1 : p₁ ≠ p₂) (hd2 : p₁ ≠ q₂) (hd3 : q₁ ≠ p₂) (hd4 : q₁ ≠ q₂) :
    totalSwap (p₁, q₁) (totalSwap (p₂, q₂) n) = totalSwap (p₂, q₂) (totalSwap (p₁, q₁) n) := by
  have hdiv1 : p₁ ∣ totalSwap (p₂, q₂) n ↔ p₁ ∣ n := totalSwap_dvd_other hp₂ hq₂ hp₁ hd1 hd2
  have hdiv2 : q₁ ∣ totalSwap (p₂, q₂) n ↔ q₁ ∣ n := totalSwap_dvd_other hp₂ hq₂ hq₁ hd3 hd4
  have hdiv3 : p₂ ∣ totalSwap (p₁, q₁) n ↔ p₂ ∣ n := totalSwap_dvd_other hp₁ hq₁ hp₂ hd1.symm hd3.symm
  have hdiv4 : q₂ ∣ totalSwap (p₁, q₁) n ↔ q₂ ∣ n := totalSwap_dvd_other hp₁ hq₁ hq₂ hd2.symm hd4.symm
  have hxor1 : ((p₁ ∣ totalSwap (p₂, q₂) n) ≠ (q₁ ∣ totalSwap (p₂, q₂) n)) ↔ ((p₁ ∣ n) ≠ (q₁ ∣ n)) := by
    rw [hdiv1, hdiv2]
  have hxor2 : ((p₂ ∣ totalSwap (p₁, q₁) n) ≠ (q₂ ∣ totalSwap (p₁, q₁) n)) ↔ ((p₂ ∣ n) ≠ (q₂ ∣ n)) := by
    rw [hdiv3, hdiv4]
  by_cases hx1 : (p₁ ∣ n) ≠ (q₁ ∣ n)
  · by_cases hx2 : (p₂ ∣ n) ≠ (q₂ ∣ n)
    · rw [totalSwap_of_pos (hxor1.mpr hx1), totalSwap_of_pos (hxor2.mpr hx2),
          totalSwap_of_pos hx2, totalSwap_of_pos hx1]
      have hsp1 : p₁ ∣ swapPair (p₂, q₂) n ↔ p₁ ∣ n := by
        simpa [totalSwap_of_pos hx2] using hdiv1
      have hsp3 : p₂ ∣ swapPair (p₁, q₁) n ↔ p₂ ∣ n := by
        simpa [totalSwap_of_pos hx1] using hdiv3
      by_cases hp1n : p₁ ∣ n <;> by_cases hp2n : p₂ ∣ n
      · rw [swapPair_apply_left (hsp1.mpr hp1n), swapPair_apply_left hp2n,
            swapPair_apply_left (hsp3.mpr hp2n), swapPair_apply_left hp1n]
        exact (swap_arith_comm hp₁ hp₂ hd1 hp1n hp2n).symm
      · have hq2n : q₂ ∣ n := by by_contra h; exact hx2 (propext ⟨fun a => absurd a hp2n, fun a => absurd a h⟩)
        rw [swapPair_apply_left (hsp1.mpr hp1n), swapPair_apply_right hp2n,
            swapPair_apply_right (mt hsp3.mp hp2n), swapPair_apply_left hp1n]
        exact (swap_arith_comm hp₁ hq₂ hd2 hp1n hq2n).symm
      · have hq1n : q₁ ∣ n := by by_contra h; exact hx1 (propext ⟨fun a => absurd a hp1n, fun a => absurd a h⟩)
        rw [swapPair_apply_right (mt hsp1.mp hp1n), swapPair_apply_left hp2n,
            swapPair_apply_left (hsp3.mpr hp2n), swapPair_apply_right hp1n]
        exact (swap_arith_comm hq₁ hp₂ hd3 hq1n hp2n).symm
      · have hq1n : q₁ ∣ n := by by_contra h; exact hx1 (propext ⟨fun a => absurd a hp1n, fun a => absurd a h⟩)
        have hq2n : q₂ ∣ n := by by_contra h; exact hx2 (propext ⟨fun a => absurd a hp2n, fun a => absurd a h⟩)
        rw [swapPair_apply_right (mt hsp1.mp hp1n), swapPair_apply_right hp2n,
            swapPair_apply_right (mt hsp3.mp hp2n), swapPair_apply_right hp1n]
        exact (swap_arith_comm hq₁ hq₂ hd4 hq1n hq2n).symm
    · rw [totalSwap_of_neg hx2, totalSwap_of_neg (mt hxor2.mp hx2)]
  · rw [totalSwap_of_neg hx1, totalSwap_of_neg (mt hxor1.mp hx1)]

/-- 1C. Faithful 1001-like Boolean 3-cube (Z_2^3) action from 3 disjoint PrimePairSwap ops! -/
def cube1001Act (b : Bool × Bool × Bool) (n : ℕ) : ℕ :=
  let n1 := if b.1 then totalSwap (7, 11) n else n
  let n2 := if b.2.1 then totalSwap (13, 19) n1 else n1
  if b.2.2 then totalSwap (17, 29) n2 else n2

theorem boolCube_1001_faithful :
    (∀ n, totalSwap (7, 11) (totalSwap (13, 19) n) = totalSwap (13, 19) (totalSwap (7, 11) n)) ∧
    (∀ n, totalSwap (7, 11) (totalSwap (17, 29) n) = totalSwap (17, 29) (totalSwap (7, 11) n)) ∧
    (∀ n, totalSwap (13, 19) (totalSwap (17, 29) n) = totalSwap (17, 29) (totalSwap (13, 19) n)) ∧
    Function.Injective (fun b : Bool × Bool × Bool => cube1001Act b 1547) := by
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  have p29 : Nat.Prime 29 := by norm_num
  refine ⟨fun _ => totalSwap_comm p7 p11 p13 p19 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun _ => totalSwap_comm p7 p11 p17 p29 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    fun _ => totalSwap_comm p13 p19 p17 p29 (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [cube1001Act, totalSwap, swapPair] at h ⊢

/-- 2A. Repeated-axis × binary (24-like P_4 □ P_2) on ℕ: mulPrime q commutes with disjoint totalSwap (p, r)
    and strictly climbs layerOf by +1 per iteration! -/
theorem mulPrime_comm_totalSwap {q p r n : ℕ}
    (hq : Nat.Prime q) (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hqp : q ≠ p) (hqr : q ≠ r) :
    mulPrime q (totalSwap (p, r) n) = totalSwap (p, r) (mulPrime q n) := by
  have hdp : p ∣ q * n ↔ p ∣ n := by
    rw [hp.dvd_mul]; simp [(Nat.prime_dvd_prime_iff_eq hp hq).not.mpr hqp.symm]
  have hdr : r ∣ q * n ↔ r ∣ n := by
    rw [hr.dvd_mul]; simp [(Nat.prime_dvd_prime_iff_eq hr hq).not.mpr hqr.symm]
  unfold mulPrime totalSwap
  have hxor : ((p ∣ q * n) ≠ (r ∣ q * n)) ↔ ((p ∣ n) ≠ (r ∣ n)) := by rw [hdp, hdr]
  by_cases hx : (p ∣ n) ≠ (r ∣ n)
  · rw [ite_eq_left hx, ite_eq_left (hxor.mpr hx)]
    by_cases hpn : p ∣ n
    · rw [swapPair_apply_left hpn, swapPair_apply_left (hdp.mpr hpn)]
      rcases hpn with ⟨k, rfl⟩
      rw [show q * (p * k) = p * (q * k) by ring,
          Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel_left _ hp.pos]; ring
    · have hrn : r ∣ n := by by_contra h; exact hx (propext ⟨fun a => absurd a hpn, fun a => absurd a h⟩)
      rw [swapPair_apply_right hpn, swapPair_apply_right (mt hdp.mp hpn)]
      rcases hrn with ⟨k, rfl⟩
      rw [show q * (r * k) = r * (q * k) by ring,
          Nat.mul_div_cancel_left _ hr.pos, Nat.mul_div_cancel_left _ hr.pos]; ring
  · rw [ite_eq_right hx, ite_eq_right (mt hxor.mp hx)]

theorem layerOf_mulPrime_iter {q : ℕ} (hq : Nat.Prime q) {n : ℕ} (hn : n ≠ 0) (i : ℕ) :
    layerOf ((mulPrime q)^[i] n) = layerOf n + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hne : (mulPrime q)^[i] n ≠ 0 := by
      clear ih
      induction i with
      | zero => exact hn
      | succ j ihj => rw [Function.iterate_succ_apply']; exact Nat.mul_ne_zero hq.ne_zero ihj
    have hstep : mulPrime q ((mulPrime q)^[i] n) = q * (mulPrime q)^[i] n := rfl
    rw [hstep]
    unfold layerOf
    rw [ArithmeticFunction.cardFactors_mul hq.ne_zero hne,
        ArithmeticFunction.cardFactors_apply_prime hq]
    unfold layerOf at ih
    omega

def axis24NatAct (ij : Fin 4 × Bool) (n : ℕ) : ℕ :=
  (mulPrime 5)^[ij.1.1] (if ij.2 then totalSwap (7, 11) n else n)

theorem axis24_nat_faithful :
    (∀ n, mulPrime 5 (totalSwap (7, 11) n) = totalSwap (7, 11) (mulPrime 5 n)) ∧
    Function.Injective (fun ij : Fin 4 × Bool => axis24NatAct ij 7) := by
  refine ⟨fun n => mulPrime_comm_totalSwap (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    simp [axis24NatAct, mulPrime, totalSwap, swapPair] at h ⊢

end NatOperations

section PolynomialOperations

noncomputable section

/-- 2B. Polynomial-space 24-like action (PolyParity): double-layer shift S₂(P) = X²·P
    commutes with parity flip J(P)(z) = P(-z), yielding 8 distinct polynomials on any P with J(P) ≠ P! -/
def parityFlip (P : Polynomial ℝ) : Polynomial ℝ := P.comp (-Polynomial.X)
def shift1 (P : Polynomial ℝ) : Polynomial ℝ := Polynomial.X * P
def shift2 (P : Polynomial ℝ) : Polynomial ℝ := Polynomial.X ^ 2 * P
def evenProj (P : Polynomial ℝ) : Polynomial ℝ := ((1 / 2 : ℝ) • (P + parityFlip P))

theorem parityFlip_involutive (P : Polynomial ℝ) : parityFlip (parityFlip P) = P := by
  unfold parityFlip
  rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]

theorem shift2_comm_parityFlip (P : Polynomial ℝ) :
    shift2 (parityFlip P) = parityFlip (shift2 P) := by
  unfold shift2 parityFlip
  rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, neg_sq]

theorem shift2_iter (i : ℕ) (P : Polynomial ℝ) :
    shift2^[i] P = Polynomial.X ^ (2 * i) * P := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold shift2
    rw [← mul_assoc, ← pow_add]
    ring_nf

def axis24PolyAct (ij : Fin 4 × Bool) (P : Polynomial ℝ) : Polynomial ℝ :=
  shift2^[ij.1.1] (if ij.2 then parityFlip P else P)

lemma natDegree_parityFlip_eq (P : Polynomial ℝ) : (parityFlip P).natDegree = P.natDegree := by
  unfold parityFlip
  rw [Polynomial.natDegree_comp]
  simp

theorem axis24_poly_faithful {P : Polynomial ℝ} (hodd : parityFlip P ≠ P) :
    Function.Injective (fun ij : Fin 4 × Bool => axis24PolyAct ij P) := by
  have hP0 : P ≠ 0 := fun h => hodd (by subst h; simp [parityFlip])
  have hJP0 : parityFlip P ≠ 0 := fun h => by
    have := congrArg parityFlip h
    rw [parityFlip_involutive] at this
    simp [parityFlip] at this
    exact hP0 this
  rintro ⟨i, a⟩ ⟨j, b⟩ heq
  dsimp only [axis24PolyAct] at heq
  rw [shift2_iter, shift2_iter] at heq
  have hdeg : (Polynomial.X ^ (2 * i.1) * (if a then parityFlip P else P)).natDegree =
      (Polynomial.X ^ (2 * j.1) * (if b then parityFlip P else P)).natDegree := congrArg Polynomial.natDegree heq
  have hnz_a : (if a then parityFlip P else P) ≠ 0 := by cases a <;> simpa
  have hnz_b : (if b then parityFlip P else P) ≠ 0 := by cases b <;> simpa
  have hdeg_a : (if a then parityFlip P else P).natDegree = P.natDegree := by
    cases a <;> simp [natDegree_parityFlip_eq]
  have hdeg_b : (if b then parityFlip P else P).natDegree = P.natDegree := by
    cases b <;> simp [natDegree_parityFlip_eq]
  rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hnz_a, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hnz_b, Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow, hdeg_a, hdeg_b] at hdeg
  have hij : i = j := Fin.ext (by omega)
  subst hij
  have hXne : (Polynomial.X : Polynomial ℝ) ^ (2 * i.1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hmul := mul_left_cancel₀ hXne heq
  cases a <;> cases b
  · rfl
  · exfalso; exact hodd hmul.symm
  · exfalso; exact hodd hmul
  · rfl

end

end PolynomialOperations

section NegativeControls

/-- Negative Control 1: Windowing disjoint swaps to (X/2, X] via invFun BREAKS commutation!
    Witness: X = 10000, n = 5369 = 7*13*59 gives 7847 ≠ 8437. -/
theorem windowed_invFun_not_comm :
    invFun [(7, 11)] 10000 (invFun [(13, 19)] 10000 5369) ≠
    invFun [(13, 19)] 10000 (invFun [(7, 11)] 10000 5369) := by
  decide

/-- Negative Control 2: Overlapping prime pairs (7,11) and (11,13) FAIL commutation on n = 7 (11 ≠ 13)! -/
theorem overlapping_totalSwap_not_comm :
    totalSwap (7, 11) (totalSwap (11, 13) 7) ≠ totalSwap (11, 13) (totalSwap (7, 11) 7) := by
  decide

/-- Negative Control 3: Single shift S₁(P) = X·P ANTI-COMMUTES with parityFlip J(P) = P(-z)! -/
theorem shift1_anticomm_parityFlip (P : Polynomial ℝ) :
    shift1 (parityFlip P) = -(parityFlip (shift1 P)) := by
  unfold shift1 parityFlip
  rw [Polynomial.mul_comp, Polynomial.X_comp]; ring

theorem shift1_not_comm_parityFlip {P : Polynomial ℝ} (hP : P ≠ 0) :
    shift1 (parityFlip P) ≠ parityFlip (shift1 P) := by
  rw [shift1_anticomm_parityFlip]
  intro h
  have h0 : parityFlip (shift1 P) = 0 := by
    have h2 : (2 : ℝ) • parityFlip (shift1 P) = 0 := by
      rw [two_smul]; exact neg_eq_self.mp h |> fun hz => by simp [hz]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h1 := congrArg parityFlip h0
  rw [parityFlip_involutive] at h1
  simp [parityFlip, shift1] at h1
  exact hP h1

/-- Negative Control 4: Idempotent projection evenProj collapses repeated powers (E² = E),
    so it CANNOT generate a 24-like 4-state axis! -/
theorem evenProj_idempotent_collapse (P : Polynomial ℝ) :
    evenProj (evenProj P) = evenProj P := by
  unfold evenProj
  have hpf : parityFlip ((1 / 2 : ℝ) • (P + parityFlip P)) = (1 / 2 : ℝ) • (P + parityFlip P) := by
    unfold parityFlip
    rw [Polynomial.smul_comp, Polynomial.add_comp]
    have hinv : (P.comp (-Polynomial.X)).comp (-Polynomial.X) = P := parityFlip_involutive P
    rw [hinv, add_comm]
  rw [hpf, ← two_smul ℝ, smul_smul]
  norm_num

end NegativeControls

#print axioms totalSwap_involutive
#print axioms totalSwap_comm
#print axioms boolCube_1001_faithful
#print axioms mulPrime_comm_totalSwap
#print axioms layerOf_mulPrime_iter
#print axioms axis24_nat_faithful
#print axioms shift2_comm_parityFlip
#print axioms axis24_poly_faithful
#print axioms windowed_invFun_not_comm
#print axioms overlapping_totalSwap_not_comm
#print axioms shift1_anticomm_parityFlip
#print axioms shift1_not_comm_parityFlip
#print axioms evenProj_idempotent_collapse

end AtlasOpsAlgebra
