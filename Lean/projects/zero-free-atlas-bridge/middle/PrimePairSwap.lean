import Mathlib

open Finset

namespace PrimePairSwap

noncomputable section

/-- A completely multiplicative real-valued character χ : ℕ → ℤ with χ(1) = 1 and values in {-1, 0, 1}. -/
structure QuadChar where
  val : ℕ → ℤ
  map_one : val 1 = 1
  map_mul : ∀ m n, val (m * n) = val m * val n
  val_cases : ∀ n, val n = 0 ∨ val n = 1 ∨ val n = -1

/-- Live squarefree coprime-to-6, χ-nonzero integers in the dyadic band (X/2, X]. -/
def isLive (χ : QuadChar) (n : ℕ) : Prop :=
  Squarefree n ∧ Nat.Coprime n 6 ∧ χ.val n ≠ 0

instance (χ : QuadChar) (n : ℕ) : Decidable (isLive χ n) := by
  unfold isLive; infer_instance

def liveSet (χ : QuadChar) (X : ℕ) : Finset ℕ :=
  (Finset.Ioc (X / 2) X).filter (isLive χ)

/-- Signed term μ(n) χ(n) restricted to coprime-to-6 integers. -/
def term (χ : QuadChar) (n : ℕ) : ℝ :=
  if Nat.Coprime n 6 then (ArithmeticFunction.moebius n : ℝ) * (χ.val n : ℝ) else 0

def Vchi (χ : QuadChar) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc (X / 2) X, term χ n

def Mchi (χ : QuadChar) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, term χ n

/-- Pairwise disjoint prime-pair list with opposite nonzero χ values and all primes coprime to 6. -/
def allPrimes (P : List (ℕ × ℕ)) : List ℕ :=
  P.flatMap fun p => [p.1, p.2]

structure ValidPairs (χ : QuadChar) (P : List (ℕ × ℕ)) : Prop where
  nodup : (allPrimes P).Nodup
  primes : ∀ p ∈ allPrimes P, Nat.Prime p ∧ Nat.Coprime p 6
  opp : ∀ ab ∈ P, χ.val ab.1 ≠ 0 ∧ χ.val ab.2 = -χ.val ab.1

/-- First pair (a, b) in P with exactly one of a, b dividing n. -/
def firstHit : List (ℕ × ℕ) → ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | (a, b) :: rest, n =>
      if (a ∣ n) ≠ (b ∣ n) then some (a, b) else firstHit rest n

/-- Swap the active member of pair (a, b) inside n. -/
def swapPair (ab : ℕ × ℕ) (n : ℕ) : ℕ :=
  if ab.1 ∣ n then (n / ab.1) * ab.2 else (n / ab.2) * ab.1

/-- Full first-hit swap: returns `some n'` iff `n` hits a pair and the swapped integer stays in (X/2, X]. -/
def swapMap (P : List (ℕ × ℕ)) (X n : ℕ) : Option ℕ :=
  match firstHit P n with
  | none => none
  | some ab =>
      let n' := swapPair ab n
      if X / 2 < n' ∧ n' ≤ X then some n' else none

def unhitSet (χ : QuadChar) (P : List (ℕ × ℕ)) (X : ℕ) : Finset ℕ :=
  (liveSet χ X).filter fun n => (firstHit P n).isNone

def exitSet (χ : QuadChar) (P : List (ℕ × ℕ)) (X : ℕ) : Finset ℕ :=
  (liveSet χ X).filter fun n => (firstHit P n).isSome ∧ (swapMap P X n).isNone

def matchedSet (χ : QuadChar) (P : List (ℕ × ℕ)) (X : ℕ) : Finset ℕ :=
  (liveSet χ X).filter fun n => (swapMap P X n).isSome

lemma firstHit_mem {P : List (ℕ × ℕ)} {n : ℕ} {ab : ℕ × ℕ}
    (h : firstHit P n = some ab) : ab ∈ P ∧ (ab.1 ∣ n) ≠ (ab.2 ∣ n) := by
  induction P with
  | nil => simp [firstHit] at h
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩
    simp only [firstHit] at h
    split_ifs at h with hxy
    · injection h with heq; subst heq; exact ⟨List.mem_cons_self, hxy⟩
    · obtain ⟨hm, hd⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hd⟩

/-- Elementary helper: firstHit on P₁ ++ P₂ preserves any hit in P₁. -/
lemma firstHit_append_of_isSome {P₁ P₂ : List (ℕ × ℕ)} {n : ℕ}
    (h : (firstHit P₁ n).isSome) : firstHit (P₁ ++ P₂) n = firstHit P₁ n := by
  induction P₁ with
  | nil => simp [firstHit] at h
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    simp only [List.cons_append, firstHit] at h ⊢
    split_ifs at h ⊢ with hd
    · rfl
    · exact ih h

lemma firstHit_append_eq_none {P₁ P₂ : List (ℕ × ℕ)} {n : ℕ}
    (h : firstHit (P₁ ++ P₂) n = none) : firstHit P₁ n = none := by
  by_contra hne
  have hs : (firstHit P₁ n).isSome := Option.isSome_iff_ne_none.mpr hne
  rw [firstHit_append_of_isSome hs] at h
  exact hne h

/-- 2. Monotonicity of boundary exits under growing prefixes:
    Appending more pairs NEVER removes any exit from the prefix! -/
theorem exitSet_monotone_append (χ : QuadChar) (P₁ P₂ : List (ℕ × ℕ)) (X : ℕ) :
    exitSet χ P₁ X ⊆ exitSet χ (P₁ ++ P₂) X := by
  intro n hn
  simp only [exitSet, Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, ?_, ?_⟩
  · rw [firstHit_append_of_isSome hn.2.1]; exact hn.2.1
  · unfold swapMap at hn ⊢
    rw [firstHit_append_of_isSome hn.2.1]
    exact hn.2.2

theorem card_exitSet_monotone_append (χ : QuadChar) (P₁ P₂ : List (ℕ × ℕ)) (X : ℕ) :
    (exitSet χ P₁ X).card ≤ (exitSet χ (P₁ ++ P₂) X).card :=
  Finset.card_le_card (exitSet_monotone_append χ P₁ P₂ X)

/-- 3. Antitonicity of unhit sets under growing prefixes. -/
theorem unhitSet_antitone_append (χ : QuadChar) (P₁ P₂ : List (ℕ × ℕ)) (X : ℕ) :
    unhitSet χ (P₁ ++ P₂) X ⊆ unhitSet χ P₁ X := by
  intro n hn
  simp only [unhitSet, Finset.mem_filter, Option.isNone_iff_eq_none] at hn ⊢
  exact ⟨hn.1, firstHit_append_eq_none hn.2⟩

/-- Helper lemmas on prime replacement in squarefree integers. -/
lemma prime_swap_div_iff {p q r n : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hpr : r ≠ p) (hqr : r ≠ q) (hd : p ∣ n) :
    r ∣ (n / p) * q ↔ r ∣ n := by
  constructor
  · intro h
    rcases hr.dvd_mul.mp h with h1 | h2
    · exact dvd_trans h1 (Nat.div_dvd_of_dvd hd)
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp h2) hqr
  · intro h
    have hcop : Nat.Coprime r p := (hr.coprime_iff_not_dvd).mpr fun hdp =>
      hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp hdp)
    have hmul : r ∣ (n / p) * p := by rwa [Nat.div_mul_cancel hd]
    have hdiv : r ∣ n / p := hcop.dvd_of_dvd_mul_right hmul
    exact dvd_mul_of_dvd_left hdiv q

lemma prime_swap_squarefree {q n : ℕ} (hq : Nat.Prime q)
    (hsq : Squarefree n) {p : ℕ} (hd : p ∣ n) (hnd : ¬ q ∣ n) :
    Squarefree ((n / p) * q) := by
  have hsq_div : Squarefree (n / p) := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)
  have hnd_div : ¬ q ∣ n / p := fun h => hnd (dvd_trans h (Nat.div_dvd_of_dvd hd))
  have hcop : Nat.Coprime (n / p) q := (hq.coprime_iff_not_dvd.mpr hnd_div).symm
  exact (Nat.squarefree_mul hcop).mpr ⟨hsq_div, hq.squarefree⟩

lemma prime_swap_moebius {p q n : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hsq : Squarefree n) (hd : p ∣ n) (hnd : ¬ q ∣ n) :
    ArithmeticFunction.moebius ((n / p) * q) = ArithmeticFunction.moebius n := by
  have hnd_p : ¬ p ∣ n / p := by
    intro h
    have h2 : p * p ∣ n := by
      rcases h with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hmul := Nat.div_mul_cancel hd
      rw [hk] at hmul
      linarith
    exact hp.not_isUnit (hsq p h2)
  have hcop_p : Nat.Coprime (n / p) p := (hp.coprime_iff_not_dvd.mpr hnd_p).symm
  have hnd_q : ¬ q ∣ n / p := fun h => hnd (dvd_trans h (Nat.div_dvd_of_dvd hd))
  have hcop_q : Nat.Coprime (n / p) q := (hq.coprime_iff_not_dvd.mpr hnd_q).symm
  have hm1 : ArithmeticFunction.moebius ((n / p) * q) =
      ArithmeticFunction.moebius (n / p) * ArithmeticFunction.moebius q :=
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_q
  have hm2 : ArithmeticFunction.moebius n =
      ArithmeticFunction.moebius (n / p) * ArithmeticFunction.moebius p := by
    conv_lhs => rw [← Nat.div_mul_cancel hd]
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_p
  rw [hm1, hm2, ArithmeticFunction.moebius_apply_prime hq, ArithmeticFunction.moebius_apply_prime hp]

lemma prime_swap_cop6 {p q n : ℕ} (hcop_n : Nat.Coprime n 6) (hcop_q : Nat.Coprime q 6)
    (hd : p ∣ n) : Nat.Coprime ((n / p) * q) 6 :=
  (hcop_n.coprime_dvd_left (Nat.div_dvd_of_dvd hd)).mul_left hcop_q

lemma prime_swap_chi {χ : QuadChar} {p q n : ℕ}
    (hopp : χ.val q = -χ.val p) (hd : p ∣ n) :
    χ.val ((n / p) * q) = -χ.val n := by
  rw [χ.map_mul, hopp]
  have h1 : χ.val n = χ.val (n / p) * χ.val p := by
    conv_lhs => rw [← Nat.div_mul_cancel hd]
    exact χ.map_mul (n / p) p
  rw [h1]; ring

lemma valid_cons_inv {χ : QuadChar} {a b : ℕ} {rest : List (ℕ × ℕ)}
    (hv : ValidPairs χ ((a, b) :: rest)) :
    a ≠ b ∧ Nat.Prime a ∧ Nat.Prime b ∧ Nat.Coprime a 6 ∧ Nat.Coprime b 6 ∧
    χ.val a ≠ 0 ∧ χ.val b = -χ.val a ∧
    (∀ r ∈ allPrimes rest, r ≠ a ∧ r ≠ b) ∧ ValidPairs χ rest := by
  have hnd := hv.nodup
  simp only [allPrimes, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
  obtain ⟨ha_not, hb_not, hrest_nd⟩ := hnd
  have hab : a ≠ b := fun h => ha_not (by simp [h])
  have hpa : Nat.Prime a ∧ Nat.Coprime a 6 := hv.primes a (by simp [allPrimes])
  have hpb : Nat.Prime b ∧ Nat.Coprime b 6 := hv.primes b (by simp [allPrimes])
  have hopp : χ.val a ≠ 0 ∧ χ.val b = -χ.val a := hv.opp (a, b) (by simp)
  have hdisj : ∀ r ∈ allPrimes rest, r ≠ a ∧ r ≠ b := by
    intro r hr
    constructor
    · intro h; subst h; exact ha_not (List.mem_cons_of_mem b hr)
    · intro h; subst h; exact hb_not hr
  have hv_rest : ValidPairs χ rest := {
    nodup := hrest_nd
    primes := fun r hr => hv.primes r (by
      change r ∈ a :: b :: allPrimes rest
      exact List.mem_cons_of_mem a (List.mem_cons_of_mem b hr))
    opp := fun cd hcd => hv.opp cd (List.mem_cons_of_mem _ hcd)
  }
  exact ⟨hab, hpa.1, hpb.1, hpa.2, hpb.2, hopp.1, hopp.2, hdisj, hv_rest⟩

lemma firstHit_swap_props {χ : QuadChar} {P : List (ℕ × ℕ)} (hv : ValidPairs χ P)
    {n : ℕ} (hl : isLive χ n) {ab : ℕ × ℕ} (hh : firstHit P n = some ab) :
    let n' := swapPair ab n
    isLive χ n' ∧ n' ≠ n ∧ firstHit P n' = some ab ∧ swapPair ab n' = n ∧
    term χ n' = -term χ n := by
  induction P with
  | nil => simp [firstHit] at hh
  | cons cd rest ih =>
    rcases cd with ⟨a, b⟩
    obtain ⟨hab, hpa, hpb, hca, hcb, _hxa, hxb, hdisj, hv_rest⟩ := valid_cons_inv hv
    simp only [firstHit] at hh
    split_ifs at hh with hhit
    · injection hh with hab_eq
      subst hab_eq
      by_cases ha : a ∣ n
      · have hb : ¬ b ∣ n := by intro hb; exact hhit (propext ⟨fun _ => hb, fun _ => ha⟩)
        have hn'_def : swapPair (a, b) n = (n / a) * b := by simp [swapPair, ha]
        rw [hn'_def]
        have hnd_a : ¬ a ∣ n / a := by
          intro h
          have h2 : a * a ∣ n := by
            rcases h with ⟨k, hk⟩; refine ⟨k, ?_⟩
            have hm := Nat.div_mul_cancel ha; rw [hk] at hm; linarith
          exact hpa.not_isUnit (hl.1 a h2)
        have ha' : ¬ a ∣ (n / a) * b := by
          intro h
          rcases hpa.dvd_mul.mp h with h1 | h2
          · exact hnd_a h1
          · exact hab ((Nat.prime_dvd_prime_iff_eq hpa hpb).mp h2)
        have hb' : b ∣ (n / a) * b := dvd_mul_left b (n / a)
        have hlive' : isLive χ ((n / a) * b) := by
          refine ⟨prime_swap_squarefree hpb hl.1 ha hb, prime_swap_cop6 hl.2.1 hcb ha, ?_⟩
          rw [prime_swap_chi hxb ha]; exact neg_ne_zero.mpr hl.2.2
        have hne : (n / a) * b ≠ n := by intro heq; rw [heq] at ha'; exact ha' ha
        have hfh' : firstHit ((a, b) :: rest) ((n / a) * b) = some (a, b) := by
          simp only [firstHit]
          exact ite_eq_left (by intro h; exact ha' (h.mpr hb'))
        have hback : swapPair (a, b) ((n / a) * b) = n := by
          simp only [swapPair, ite_eq_right ha', Nat.mul_div_cancel _ hpb.pos, Nat.div_mul_cancel ha]
        have hterm : term χ ((n / a) * b) = -term χ n := by
          simp only [term, ite_eq_left hlive'.2.1, ite_eq_left hl.2.1,
            prime_swap_moebius hpa hpb hl.1 ha hb, prime_swap_chi hxb ha]
          push_cast; ring
        exact ⟨hlive', hne, hfh', hback, hterm⟩
      · have hb : b ∣ n := by
          by_contra hnb
          exact hhit (propext ⟨fun h => absurd h ha, fun h => absurd h hnb⟩)
        have hn'_def : swapPair (a, b) n = (n / b) * a := by simp [swapPair, ha]
        rw [hn'_def]
        have hnd_b : ¬ b ∣ n / b := by
          intro h
          have h2 : b * b ∣ n := by
            rcases h with ⟨k, hk⟩; refine ⟨k, ?_⟩
            have hm := Nat.div_mul_cancel hb; rw [hk] at hm; linarith
          exact hpb.not_isUnit (hl.1 b h2)
        have hb' : ¬ b ∣ (n / b) * a := by
          intro h
          rcases hpb.dvd_mul.mp h with h1 | h2
          · exact hnd_b h1
          · exact hab.symm ((Nat.prime_dvd_prime_iff_eq hpb hpa).mp h2)
        have ha' : a ∣ (n / b) * a := dvd_mul_left a (n / b)
        have hxa_eq : χ.val a = -χ.val b := by rw [hxb, neg_neg]
        have hlive' : isLive χ ((n / b) * a) := by
          refine ⟨prime_swap_squarefree hpa hl.1 hb ha, prime_swap_cop6 hl.2.1 hca hb, ?_⟩
          rw [prime_swap_chi hxa_eq hb]; exact neg_ne_zero.mpr hl.2.2
        have hne : (n / b) * a ≠ n := by intro heq; rw [heq] at hb'; exact hb' hb
        have hfh' : firstHit ((a, b) :: rest) ((n / b) * a) = some (a, b) := by
          simp only [firstHit]
          exact ite_eq_left (by intro h; exact hb' (h.mp ha'))
        have hback : swapPair (a, b) ((n / b) * a) = n := by
          simp only [swapPair, ite_eq_left ha', Nat.mul_div_cancel _ hpa.pos, Nat.div_mul_cancel hb]
        have hterm : term χ ((n / b) * a) = -term χ n := by
          simp only [term, ite_eq_left hlive'.2.1, ite_eq_left hl.2.1,
            prime_swap_moebius hpb hpa hl.1 hb ha, prime_swap_chi hxa_eq hb]
          push_cast; ring
        exact ⟨hlive', hne, hfh', hback, hterm⟩
    · obtain ⟨hab_mem, hab_xor⟩ := firstHit_mem hh
      have hab_p1 : ab.1 ∈ allPrimes rest := List.mem_flatMap.mpr ⟨ab, hab_mem, by simp⟩
      have hab_p2 : ab.2 ∈ allPrimes rest := List.mem_flatMap.mpr ⟨ab, hab_mem, by simp⟩
      have hpa1 := (hv_rest.primes ab.1 hab_p1).1
      have hpa2 := (hv_rest.primes ab.2 hab_p2).1
      have hdisj1 := hdisj ab.1 hab_p1
      have hdisj2 := hdisj ab.2 hab_p2
      obtain ⟨hlive', hne, hfh_rest, hback, hterm⟩ := ih hv_rest hh
      refine ⟨hlive', hne, ?_, hback, hterm⟩
      simp only [firstHit]
      have h_ab_div : (a ∣ swapPair ab n) ↔ (a ∣ n) := by
        unfold swapPair
        split_ifs with h1
        · exact prime_swap_div_iff hpa1 hpa2 hpa hdisj1.1.symm hdisj2.1.symm h1
        · have h2 : ab.2 ∣ n := by
            by_contra hnb
            exact hab_xor (propext ⟨fun h => absurd h h1, fun h => absurd h hnb⟩)
          exact prime_swap_div_iff hpa2 hpa1 hpa hdisj2.1.symm hdisj1.1.symm h2
      have h_bb_div : (b ∣ swapPair ab n) ↔ (b ∣ n) := by
        unfold swapPair
        split_ifs with h1
        · exact prime_swap_div_iff hpa1 hpa2 hpb hdisj1.2.symm hdisj2.2.symm h1
        · have h2 : ab.2 ∣ n := by
            by_contra hnb
            exact hab_xor (propext ⟨fun h => absurd h h1, fun h => absurd h hnb⟩)
          exact prime_swap_div_iff hpa2 hpa1 hpb hdisj2.2.symm hdisj1.2.symm h2
      have heq_n : (a ∣ n) = (b ∣ n) := by by_contra h; exact hhit h
      have heq_n' : (a ∣ swapPair ab n) = (b ∣ swapPair ab n) :=
        propext (h_ab_div.trans (heq_n ▸ h_bb_div.symm))
      rw [ite_eq_right (not_not.mpr heq_n')]
      exact hfh_rest

/-- Total involution function on ℕ (equals swapMap on matchedSet, identity elsewhere). -/
def invFun (P : List (ℕ × ℕ)) (X n : ℕ) : ℕ :=
  (swapMap P X n).getD n

lemma sum_involution_neg {s : Finset ℕ} {f : ℕ → ℕ} {g : ℕ → ℝ}
    (hmem : ∀ n ∈ s, f n ∈ s)
    (hinv : ∀ n ∈ s, f (f n) = n)
    (hneg : ∀ n ∈ s, g (f n) = -g n) :
    ∑ n ∈ s, g n = 0 := by
  have hbij : ∑ n ∈ s, g (f n) = ∑ n ∈ s, g n := by
    refine Finset.sum_nbij f hmem ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      have := congrArg f hab
      rwa [hinv a ha, hinv b hb] at this
    · intro y hy
      exact ⟨f y, hmem y hy, hinv y hy⟩
  have hneg_sum : ∑ n ∈ s, g (f n) = -(∑ n ∈ s, g n) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n hn => hneg n hn
  linarith

/-- 1. Exact cancellation of the first-hit prime-pair swap involution and unmatched count bound. -/
theorem firstHitSwap_exact_cancel (χ : QuadChar) (P : List (ℕ × ℕ)) (hv : ValidPairs χ P) (X : ℕ) :
    (∑ n ∈ matchedSet χ P X, term χ n = 0) ∧
    Vchi χ X = (∑ n ∈ unhitSet χ P X, term χ n) + (∑ n ∈ exitSet χ P X, term χ n) ∧
    |Vchi χ X| ≤ ((unhitSet χ P X).card : ℝ) + ((exitSet χ P X).card : ℝ) := by
  have hmatch_zero : ∑ n ∈ matchedSet χ P X, term χ n = 0 := by
    apply sum_involution_neg (f := invFun P X)
    · intro n hn
      simp only [matchedSet, Finset.mem_filter] at hn ⊢
      rcases hn with ⟨hlive, hsome⟩
      simp only [liveSet, Finset.mem_filter, Finset.mem_Ioc] at hlive
      unfold swapMap at hsome
      cases hfh : firstHit P n with
      | none => simp [hfh] at hsome
      | some ab =>
        simp only [hfh] at hsome
        split_ifs at hsome with hbd
        · have hin : invFun P X n = swapPair ab n := by simp [invFun, swapMap, hfh, hbd]
          rw [hin]
          obtain ⟨hl', _, hfh', hback, _⟩ := firstHit_swap_props hv hlive.2 hfh
          refine ⟨?_, ?_⟩
          · simp only [liveSet, Finset.mem_filter, Finset.mem_Ioc]
            exact ⟨hbd, hl'⟩
          · simp [swapMap, hfh', hback, hlive.1.1, hlive.1.2]
        · simp at hsome
    · intro n hn
      simp only [matchedSet, Finset.mem_filter] at hn
      rcases hn with ⟨hlive, hsome⟩
      simp only [liveSet, Finset.mem_filter, Finset.mem_Ioc] at hlive
      unfold swapMap at hsome
      cases hfh : firstHit P n with
      | none => simp [hfh] at hsome
      | some ab =>
        simp only [hfh] at hsome
        split_ifs at hsome with hbd
        · have hin : invFun P X n = swapPair ab n := by simp [invFun, swapMap, hfh, hbd]
          rw [hin]
          obtain ⟨_, _, hfh', hback, _⟩ := firstHit_swap_props hv hlive.2 hfh
          simp [invFun, swapMap, hfh', hback, hlive.1.1, hlive.1.2]
        · simp at hsome
    · intro n hn
      simp only [matchedSet, Finset.mem_filter] at hn
      rcases hn with ⟨hlive, hsome⟩
      simp only [liveSet, Finset.mem_filter, Finset.mem_Ioc] at hlive
      unfold swapMap at hsome
      cases hfh : firstHit P n with
      | none => simp [hfh] at hsome
      | some ab =>
        simp only [hfh] at hsome
        split_ifs at hsome with hbd
        · have hin : invFun P X n = swapPair ab n := by simp [invFun, swapMap, hfh, hbd]
          rw [hin]
          exact (firstHit_swap_props hv hlive.2 hfh).2.2.2.2
        · simp at hsome
  have hV_live : Vchi χ X = ∑ n ∈ liveSet χ X, term χ n := by
    unfold Vchi liveSet
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs with hl
    · rfl
    · unfold term isLive at *
      by_cases hcop : Nat.Coprime n 6
      · rw [ite_eq_left hcop]
        by_cases hsq : Squarefree n
        · have hx0 : χ.val n = 0 := by by_contra hc; exact hl ⟨hsq, hcop, hc⟩
          simp [hx0]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      · simp [hcop]
  have hdisj_ue : Disjoint (unhitSet χ P X) (exitSet χ P X) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [unhitSet, exitSet, Finset.mem_filter] at h1 h2
    cases h : firstHit P n <;> simp [h] at h1 h2
  have hdisj_uem : Disjoint (unhitSet χ P X ∪ exitSet χ P X) (matchedSet χ P X) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_union, unhitSet, exitSet, matchedSet, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hnone⟩ | ⟨_, _, hnone⟩
    · simp only [swapMap, Option.isNone_iff_eq_none.mp hnone] at h2
      simp at h2
    · rw [Option.isNone_iff_eq_none.mp hnone] at h2
      simp at h2
  have hunion : (unhitSet χ P X ∪ exitSet χ P X) ∪ matchedSet χ P X = liveSet χ X := by
    ext n
    simp only [Finset.mem_union, unhitSet, exitSet, matchedSet, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hl
      cases hfh : firstHit P n with
      | none => exact Or.inl (Or.inl ⟨hl, by simp⟩)
      | some ab =>
        cases hsm : swapMap P X n with
        | none => exact Or.inl (Or.inr ⟨hl, by simp, by simp⟩)
        | some m => exact Or.inr ⟨hl, by simp⟩
  have hV_eq : Vchi χ X = (∑ n ∈ unhitSet χ P X, term χ n) + (∑ n ∈ exitSet χ P X, term χ n) := by
    rw [hV_live, ← hunion, Finset.sum_union hdisj_uem, Finset.sum_union hdisj_ue, hmatch_zero, add_zero]
  have hterm_le : ∀ n : ℕ, |term χ n| ≤ 1 := by
    intro n
    unfold term
    split_ifs with hcop
    · rw [abs_mul]
      have hm : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
        have hz : |ArithmeticFunction.moebius n| ≤ 1 := by
          by_cases hsq : Squarefree n
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
            rcases Nat.even_or_odd (ArithmeticFunction.cardFactors n) with ⟨k, hk⟩ | ⟨k, hk⟩
            · rw [hk]; simp
            · rw [hk]; simp [pow_succ]
          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
        exact_mod_cast hz
      have hx : |(χ.val n : ℝ)| ≤ 1 := by
        rcases χ.val_cases n with h | h | h <;> simp [h]
      nlinarith [abs_nonneg (ArithmeticFunction.moebius n : ℝ), abs_nonneg (χ.val n : ℝ)]
    · norm_num
  have habs_le : |Vchi χ X| ≤ ((unhitSet χ P X).card : ℝ) + ((exitSet χ P X).card : ℝ) := by
    rw [hV_eq]
    have h1 : |∑ n ∈ unhitSet χ P X, term χ n| ≤ ((unhitSet χ P X).card : ℝ) := by
      calc |∑ n ∈ unhitSet χ P X, term χ n|
          ≤ ∑ n ∈ unhitSet χ P X, |term χ n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ unhitSet χ P X, (1 : ℝ) := Finset.sum_le_sum fun n _ => hterm_le n
        _ = ((unhitSet χ P X).card : ℝ) := by simp
    have h2 : |∑ n ∈ exitSet χ P X, term χ n| ≤ ((exitSet χ P X).card : ℝ) := by
      calc |∑ n ∈ exitSet χ P X, term χ n|
          ≤ ∑ n ∈ exitSet χ P X, |term χ n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ exitSet χ P X, (1 : ℝ) := Finset.sum_le_sum fun n _ => hterm_le n
        _ = ((exitSet χ P X).card : ℝ) := by simp
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  exact ⟨hmatch_zero, hV_eq, habs_le⟩

lemma Vchi_eq_Mchi_sub (χ : QuadChar) (X : ℕ) : Vchi χ X = Mchi χ X - Mchi χ (X / 2) := by
  unfold Vchi Mchi
  have hdisj : Disjoint (Finset.Icc 1 (X / 2)) (Finset.Ioc (X / 2) X) := by
    rw [Finset.disjoint_left]
    intro n h1 h2; rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
  have hunion : Finset.Icc 1 (X / 2) ∪ Finset.Ioc (X / 2) X = Finset.Icc 1 X := by
    ext n; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [← hunion, Finset.sum_union hdisj]; ring

/-- 4. Power-saving -> quasi-GRH Mertens barrier for ANY height-dependent prime-pair family P(X):
    If |unhit(P(X), X)| + |exit(P(X), X)| ≤ C * X^θ for all X ≥ 1, then |M_χ,6(N)| ≤ K * N^θ for ALL N ≥ 1. -/
theorem dyadic_mertens_of_unmatched_power_saving
    (χ : QuadChar) (P : ℕ → List (ℕ × ℕ)) (hv : ∀ X, ValidPairs χ (P X))
    (C_const θ : ℝ) (_hC : 0 ≤ C_const) (hθ : 0 < θ)
    (hU : ∀ X : ℕ, 1 ≤ X →
      ((unhitSet χ (P X) X).card : ℝ) + ((exitSet χ (P X) X).card : ℝ) ≤
        C_const * (X : ℝ) ^ θ) :
    ∀ N : ℕ, 1 ≤ N →
      |Mchi χ N| ≤ max 1 (C_const / (1 - (2 : ℝ) ^ (-θ))) * (N : ℝ) ^ θ := by
  set K : ℝ := max 1 (C_const / (1 - (2 : ℝ) ^ (-θ)))
  have h2pow_lt : (2 : ℝ) ^ (-θ) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_iff₀.mpr (Or.inr (Real.one_lt_rpow (by norm_num) hθ))
  have hdenom : 0 < 1 - (2 : ℝ) ^ (-θ) := by linarith
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_step : K * (2 : ℝ) ^ (-θ) + C_const ≤ K := by
    have hmul : C_const ≤ K * (1 - (2 : ℝ) ^ (-θ)) :=
      (div_le_iff₀ hdenom).mp (le_max_right _ _)
    linarith
  have hK_nn : 0 ≤ K := by linarith
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases h1 : N = 1
    · subst h1
      have hM1 : Mchi χ 1 = 1 := by
        unfold Mchi term; simp [χ.map_one]
      rw [hM1]; simp [hK1]
    · have hhalf_ge1 : 1 ≤ N / 2 := by omega
      have hhalf_lt : N / 2 < N := Nat.div_lt_self (by omega) (by norm_num)
      have hIH := ih (N / 2) hhalf_lt hhalf_ge1
      have hVle : |Vchi χ N| ≤ C_const * (N : ℝ) ^ θ :=
        (firstHitSwap_exact_cancel χ (P N) (hv N) N).2.2.trans (hU N hN)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hhalf_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
        have : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 2
        linarith
      have hhalf_pow : ((N / 2 : ℕ) : ℝ) ^ θ ≤ (2 : ℝ) ^ (-θ) * (N : ℝ) ^ θ := by
        have hmono : ((N / 2 : ℕ) : ℝ) ^ θ ≤ ((N : ℝ) / 2) ^ θ :=
          Real.rpow_le_rpow (by positivity) hhalf_le hθ.le
        have hdiv : ((N : ℝ) / 2) ^ θ = (2 : ℝ) ^ (-θ) * (N : ℝ) ^ θ := by
          rw [div_eq_mul_inv, Real.mul_rpow hNpos.le (by positivity),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              mul_comm]
        linarith
      have htri : |Mchi χ N| ≤ |Mchi χ (N / 2)| + |Vchi χ N| := by
        have heq : Mchi χ N = Mchi χ (N / 2) + Vchi χ N := by linarith [Vchi_eq_Mchi_sub χ N]
        rw [heq]; exact abs_add_le _ _
      calc |Mchi χ N| ≤ |Mchi χ (N / 2)| + |Vchi χ N| := htri
        _ ≤ K * ((N / 2 : ℕ) : ℝ) ^ θ + C_const * (N : ℝ) ^ θ := add_le_add hIH hVle
        _ ≤ K * ((2 : ℝ) ^ (-θ) * (N : ℝ) ^ θ) + C_const * (N : ℝ) ^ θ := by gcongr
        _ = (K * (2 : ℝ) ^ (-θ) + C_const) * (N : ℝ) ^ θ := by ring
        _ ≤ K * (N : ℝ) ^ θ := by gcongr

#print axioms firstHitSwap_exact_cancel
#print axioms exitSet_monotone_append
#print axioms unhitSet_antitone_append
#print axioms dyadic_mertens_of_unmatched_power_saving

end
end PrimePairSwap
