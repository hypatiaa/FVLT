import FVLT.SecondOrderStage
import FVLT.PowerGraph
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Godel.GodelBetaFunction

/-! Computably coded surjective listing `decodeFormula : ℕ → Formula`,
arithmetic syntax and assignment relations, bounded truth tables in `Sω1`,
and coded truth for `decodeFormula` in `S2Formula`.

This file is isolated scratch work for FVLT #2594 and does not modify
shared source modules. -/

namespace FVLT.PrimeBoundary.Hierarchy.Constructible.Coding

open Set
open FVLT.PrimeBoundary
open FVLT.PrimeBoundary.Hierarchy
open FVLT.PrimeBoundary.Hierarchy.Arith
open FVLT.PrimeBoundary.Hierarchy.Arith.PowerGraph
open FVLT.PrimeBoundary.Hierarchy.Constructible
open Formula
open scoped Classical

set_option linter.style.haveILetI false

/-! ## 1. Computable Gödel coding `Formula ≃ ℕ` -/

/-- Explicit computable Gödel encoding of arithmetic formulas into `ℕ`. -/
def encodeFormula : Formula → ℕ
  | .numeral i n => 7 * Nat.pair i n + 0
  | .equal i j => 7 * Nat.pair i j + 1
  | .plus i j k => 7 * Nat.pair i (Nat.pair j k) + 2
  | .times i j k => 7 * Nat.pair i (Nat.pair j k) + 3
  | .neg a => 7 * encodeFormula a + 4
  | .disj a b => 7 * Nat.pair (encodeFormula a) (encodeFormula b) + 5
  | .someNat i a => 7 * Nat.pair i (encodeFormula a) + 6

/-- Constructor tag (`0..6`) of a formula code. -/
def formulaTag (c : ℕ) : ℕ := c % 7

/-- Constructor payload (`c / 7`) of a formula code. -/
def formulaPayload (c : ℕ) : ℕ := c / 7

/-- Explicit computable surjective listing `ℕ → Formula`, inverse to `encodeFormula`. -/
def decodeFormula (c : ℕ) : Formula :=
  if h0 : c % 7 = 0 then
    let q := Nat.unpair (c / 7)
    .numeral q.1 q.2
  else if h1 : c % 7 = 1 then
    let q := Nat.unpair (c / 7)
    .equal q.1 q.2
  else if h2 : c % 7 = 2 then
    let q := Nat.unpair (c / 7)
    let r := Nat.unpair q.2
    .plus q.1 r.1 r.2
  else if h3 : c % 7 = 3 then
    let q := Nat.unpair (c / 7)
    let r := Nat.unpair q.2
    .times q.1 r.1 r.2
  else if h4 : c % 7 = 4 then
    have : c / 7 < c := by omega
    .neg (decodeFormula (c / 7))
  else if h5 : c % 7 = 5 then
    let q := Nat.unpair (c / 7)
    have : q.1 < c := Nat.lt_of_le_of_lt (Nat.unpair_left_le (c / 7)) (by omega)
    have : q.2 < c := Nat.lt_of_le_of_lt (Nat.unpair_right_le (c / 7)) (by omega)
    .disj (decodeFormula q.1) (decodeFormula q.2)
  else
    let q := Nat.unpair (c / 7)
    have : q.2 < c := Nat.lt_of_le_of_lt (Nat.unpair_right_le (c / 7)) (by omega)
    .someNat q.1 (decodeFormula q.2)
termination_by c

/-- Constructor-code predicates for `decodeFormula`. -/
def IsNumeralCode (c i n : ℕ) : Prop := c = 7 * Nat.pair i n
def IsEqualCode (c i j : ℕ) : Prop := c = 7 * Nat.pair i j + 1
def IsPlusCode (c i j k : ℕ) : Prop := c = 7 * Nat.pair i (Nat.pair j k) + 2
def IsTimesCode (c i j k : ℕ) : Prop := c = 7 * Nat.pair i (Nat.pair j k) + 3
def IsNegCode (c a : ℕ) : Prop := c = 7 * a + 4
def IsDisjCode (c a b : ℕ) : Prop := c = 7 * Nat.pair a b + 5
def IsSomeNatCode (c i a : ℕ) : Prop := c = 7 * Nat.pair i a + 6

/-- Direct subformula relation on formula codes. -/
def DirectSubCode (sub parent : ℕ) : Prop :=
  IsNegCode parent sub ∨
  (∃ b, IsDisjCode parent sub b) ∨
  (∃ a, IsDisjCode parent a sub) ∨
  (∃ i, IsSomeNatCode parent i sub)

lemma decodeFormula_numeralCode {c i n : ℕ} (h : IsNumeralCode c i n) :
    decodeFormula c = .numeral i n := by
  subst h
  rw [decodeFormula]
  have hmod : (7 * Nat.pair i n) % 7 = 0 := by omega
  have hdiv : (7 * Nat.pair i n) / 7 = Nat.pair i n := by omega
  simp [hmod, hdiv]

lemma decodeFormula_equalCode {c i j : ℕ} (h : IsEqualCode c i j) :
    decodeFormula c = .equal i j := by
  subst h
  rw [decodeFormula]
  have hmod : (7 * Nat.pair i j + 1) % 7 = 1 := by omega
  have hdiv : (7 * Nat.pair i j + 1) / 7 = Nat.pair i j := by omega
  simp [hmod, hdiv]

lemma decodeFormula_plusCode {c i j k : ℕ} (h : IsPlusCode c i j k) :
    decodeFormula c = .plus i j k := by
  subst h
  rw [decodeFormula]
  have hmod : (7 * Nat.pair i (Nat.pair j k) + 2) % 7 = 2 := by omega
  have hdiv : (7 * Nat.pair i (Nat.pair j k) + 2) / 7 = Nat.pair i (Nat.pair j k) := by omega
  simp [hmod, hdiv]

lemma decodeFormula_timesCode {c i j k : ℕ} (h : IsTimesCode c i j k) :
    decodeFormula c = .times i j k := by
  subst h
  rw [decodeFormula]
  have hmod : (7 * Nat.pair i (Nat.pair j k) + 3) % 7 = 3 := by omega
  have hdiv : (7 * Nat.pair i (Nat.pair j k) + 3) / 7 = Nat.pair i (Nat.pair j k) := by omega
  simp [hmod, hdiv]

lemma decodeFormula_negCode {c a : ℕ} (h : IsNegCode c a) :
    decodeFormula c = .neg (decodeFormula a) := by
  subst h
  rw [decodeFormula]
  have hmod : (7 * a + 4) % 7 = 4 := by omega
  have hdiv : (7 * a + 4) / 7 = a := by omega
  simp [hmod, hdiv]

lemma decodeFormula_disjCode {c a b : ℕ} (h : IsDisjCode c a b) :
    decodeFormula c = .disj (decodeFormula a) (decodeFormula b) := by
  subst h
  rw [decodeFormula]
  have hmod : (7 * Nat.pair a b + 5) % 7 = 5 := by omega
  have hdiv : (7 * Nat.pair a b + 5) / 7 = Nat.pair a b := by omega
  simp [hmod, hdiv]

lemma decodeFormula_someNatCode {c i a : ℕ} (h : IsSomeNatCode c i a) :
    decodeFormula c = .someNat i (decodeFormula a) := by
  subst h
  rw [decodeFormula]
  have hmod : (7 * Nat.pair i a + 6) % 7 = 6 := by omega
  have hdiv : (7 * Nat.pair i a + 6) / 7 = Nat.pair i a := by omega
  simp [hmod, hdiv]

theorem decodeFormula_encodeFormula (a : Formula) :
    decodeFormula (encodeFormula a) = a := by
  induction a with
  | numeral i n => exact decodeFormula_numeralCode rfl
  | equal i j => exact decodeFormula_equalCode rfl
  | plus i j k => exact decodeFormula_plusCode rfl
  | times i j k => exact decodeFormula_timesCode rfl
  | neg a ih =>
      rw [encodeFormula, decodeFormula_negCode rfl, ih]
  | disj a b iha ihb =>
      rw [encodeFormula, decodeFormula_disjCode rfl, iha, ihb]
  | someNat i a ih =>
      rw [encodeFormula, decodeFormula_someNatCode rfl, ih]

theorem encodeFormula_decodeFormula (c : ℕ) :
    encodeFormula (decodeFormula c) = c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
      set t := c % 7
      set p := c / 7
      have hc : 7 * p + t = c := by omega
      have ht : t < 7 := by omega
      have hp_pair : Nat.pair (Nat.unpair p).1 (Nat.unpair p).2 = p :=
        Nat.pair_unpair p
      by_cases h0 : t = 0
      · have hcode : IsNumeralCode c (Nat.unpair p).1 (Nat.unpair p).2 := by
          unfold IsNumeralCode; rw [hp_pair]; omega
        rw [decodeFormula_numeralCode hcode, encodeFormula, hp_pair]; omega
      · by_cases h1 : t = 1
        · have hcode : IsEqualCode c (Nat.unpair p).1 (Nat.unpair p).2 := by
            unfold IsEqualCode; rw [hp_pair]; omega
          rw [decodeFormula_equalCode hcode, encodeFormula, hp_pair]; omega
        · by_cases h2 : t = 2
          · set q := Nat.unpair p
            set r := Nat.unpair q.2
            have hr : Nat.pair r.1 r.2 = q.2 := Nat.pair_unpair q.2
            have hcode : IsPlusCode c q.1 r.1 r.2 := by
              unfold IsPlusCode; rw [hr, hp_pair]; omega
            rw [decodeFormula_plusCode hcode, encodeFormula, hr, hp_pair]; omega
          · by_cases h3 : t = 3
            · set q := Nat.unpair p
              set r := Nat.unpair q.2
              have hr : Nat.pair r.1 r.2 = q.2 := Nat.pair_unpair q.2
              have hcode : IsTimesCode c q.1 r.1 r.2 := by
                unfold IsTimesCode; rw [hr, hp_pair]; omega
              rw [decodeFormula_timesCode hcode, encodeFormula, hr, hp_pair]; omega
            · by_cases h4 : t = 4
              · have hcode : IsNegCode c p := by unfold IsNegCode; omega
                have hlt : p < c := by omega
                rw [decodeFormula_negCode hcode, encodeFormula, ih p hlt]; omega
              · by_cases h5 : t = 5
                · set q := Nat.unpair p
                  have hcode : IsDisjCode c q.1 q.2 := by
                    unfold IsDisjCode; rw [hp_pair]; omega
                  have hlt1 : q.1 < c :=
                    Nat.lt_of_le_of_lt (Nat.unpair_left_le p) (by omega)
                  have hlt2 : q.2 < c :=
                    Nat.lt_of_le_of_lt (Nat.unpair_right_le p) (by omega)
                  rw [decodeFormula_disjCode hcode, encodeFormula, ih q.1 hlt1,
                    ih q.2 hlt2, hp_pair]
                  omega
                · have h6 : t = 6 := by omega
                  set q := Nat.unpair p
                  have hcode : IsSomeNatCode c q.1 q.2 := by
                    unfold IsSomeNatCode; rw [hp_pair]; omega
                  have hlt2 : q.2 < c :=
                    Nat.lt_of_le_of_lt (Nat.unpair_right_le p) (by omega)
                  rw [decodeFormula_someNatCode hcode, encodeFormula, ih q.2 hlt2,
                    hp_pair]
                  omega

/-- Explicit computable equivalence between `Formula` and `ℕ`. -/
def formulaEquivNat : Formula ≃ ℕ where
  toFun := encodeFormula
  invFun := decodeFormula
  left_inv := decodeFormula_encodeFormula
  right_inv := encodeFormula_decodeFormula

theorem decodeFormula_surjective : Function.Surjective decodeFormula :=
  formulaEquivNat.symm.surjective

theorem decodeFormula_injective : Function.Injective decodeFormula :=
  formulaEquivNat.symm.injective

theorem directSubCode_lt {sub parent : ℕ} (h : DirectSubCode sub parent) :
    sub < parent := by
  rcases h with h | ⟨b, h⟩ | ⟨a, h⟩ | ⟨i, h⟩
  · unfold IsNegCode at h; omega
  · unfold IsDisjCode at h
    have hle : sub ≤ Nat.pair sub b := Nat.left_le_pair sub b
    omega
  · unfold IsDisjCode at h
    have hle : sub ≤ Nat.pair a sub := Nat.right_le_pair a sub
    omega
  · unfold IsSomeNatCode at h
    have hle : sub ≤ Nat.pair i sub := Nat.right_le_pair i sub
    omega

lemma decodeFormula_eq_numeral_iff (c i n : ℕ) :
    decodeFormula c = .numeral i n ↔ IsNumeralCode c i n := by
  constructor
  · intro h
    have := congrArg encodeFormula h
    rw [encodeFormula_decodeFormula, encodeFormula] at this
    simpa [IsNumeralCode] using this
  · exact decodeFormula_numeralCode

lemma decodeFormula_eq_equal_iff (c i j : ℕ) :
    decodeFormula c = .equal i j ↔ IsEqualCode c i j := by
  constructor
  · intro h
    have := congrArg encodeFormula h
    rw [encodeFormula_decodeFormula, encodeFormula] at this
    simpa [IsEqualCode] using this
  · exact decodeFormula_equalCode

lemma decodeFormula_eq_plus_iff (c i j k : ℕ) :
    decodeFormula c = .plus i j k ↔ IsPlusCode c i j k := by
  constructor
  · intro h
    have := congrArg encodeFormula h
    rw [encodeFormula_decodeFormula, encodeFormula] at this
    simpa [IsPlusCode] using this
  · exact decodeFormula_plusCode

lemma decodeFormula_eq_times_iff (c i j k : ℕ) :
    decodeFormula c = .times i j k ↔ IsTimesCode c i j k := by
  constructor
  · intro h
    have := congrArg encodeFormula h
    rw [encodeFormula_decodeFormula, encodeFormula] at this
    simpa [IsTimesCode] using this
  · exact decodeFormula_timesCode

lemma decodeFormula_eq_neg_iff (c : ℕ) (a : Formula) :
    decodeFormula c = .neg a ↔ IsNegCode c (encodeFormula a) := by
  constructor
  · intro h
    have := congrArg encodeFormula h
    rw [encodeFormula_decodeFormula, encodeFormula] at this
    simpa [IsNegCode] using this
  · intro h
    rw [decodeFormula_negCode h, decodeFormula_encodeFormula]

lemma decodeFormula_eq_disj_iff (c : ℕ) (a b : Formula) :
    decodeFormula c = .disj a b ↔
      IsDisjCode c (encodeFormula a) (encodeFormula b) := by
  constructor
  · intro h
    have := congrArg encodeFormula h
    rw [encodeFormula_decodeFormula, encodeFormula] at this
    simpa [IsDisjCode] using this
  · intro h
    rw [decodeFormula_disjCode h, decodeFormula_encodeFormula,
      decodeFormula_encodeFormula]

lemma decodeFormula_eq_someNat_iff (c i : ℕ) (a : Formula) :
    decodeFormula c = .someNat i a ↔ IsSomeNatCode c i (encodeFormula a) := by
  constructor
  · intro h
    have := congrArg encodeFormula h
    rw [encodeFormula_decodeFormula, encodeFormula] at this
    simpa [IsSomeNatCode] using this
  · intro h
    rw [decodeFormula_someNatCode h, decodeFormula_encodeFormula]

/-! ## 2. Assignment (valuation) coding via Gödel's β-function + default value -/

/-- Pack `(default, length, a, b)` into a single natural-number assignment code. -/
def mkEnv (d L a b : ℕ) : ℕ :=
  Nat.pair d (Nat.pair L (Nat.pair a b))

def envDefault (e : ℕ) : ℕ := (Nat.unpair e).1
def envLen (e : ℕ) : ℕ := (Nat.unpair (Nat.unpair e).2).1
def envA (e : ℕ) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair e).2).2).1
def envB (e : ℕ) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair e).2).2).2

lemma mkEnv_eq_iff (d L a b e : ℕ) :
    e = mkEnv d L a b ↔
      d = envDefault e ∧ L = envLen e ∧ a = envA e ∧ b = envB e := by
  constructor
  · rintro rfl
    simp [mkEnv, envDefault, envLen, envA, envB]
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp [mkEnv, envDefault, envLen, envA, envB]

/-- Code for the constant valuation `fun _ => n`. -/
def constEnv (n : ℕ) : ℕ := mkEnv n 0 0 0

/-- Decode an assignment code into a valuation `ℕ → ℕ`. -/
def evalEnv (e : ℕ) (i : ℕ) : ℕ :=
  if i < envLen e then valAt (envA e) (envB e) i else envDefault e

theorem evalEnv_constEnv (n : ℕ) : evalEnv (constEnv n) = fun _ => n := by
  funext i
  simp [evalEnv, constEnv, mkEnv, envLen, envDefault]

/-- Relational update on coded assignments: `e'` encodes `Function.update (evalEnv e) i x`. -/
def UpdateEnv (e i x e' : ℕ) : Prop :=
  envDefault e' = envDefault e ∧
  envLen e' = max (envLen e) (i + 1) ∧
  valAt (envA e') (envB e') i = x ∧
  ∀ j < envLen e', j ≠ i → valAt (envA e') (envB e') j = evalEnv e j

theorem evalEnv_of_updateEnv {e i x e' : ℕ} (h : UpdateEnv e i x e') :
    evalEnv e' = Function.update (evalEnv e) i x := by
  rcases h with ⟨hd, hL, hi, hrest⟩
  funext j
  by_cases hji : j = i
  · subst j
    have hilt : i < envLen e' := by omega
    simp [evalEnv, hilt, hi]
  · simp only [Function.update, hji, dite_false]
    by_cases hj : j < envLen e'
    · simp [evalEnv, hj, hrest j hj hji]
    · have hjold : ¬ j < envLen e := by omega
      simp [evalEnv, hj, hjold, hd]

theorem updateEnv_exists (e i x : ℕ) : ∃ e', UpdateEnv e i x e' := by
  let L' := max (envLen e) (i + 1)
  let l : List ℕ := List.ofFn (fun j : Fin L' => if j.1 = i then x else evalEnv e j.1)
  let z := (Nat.unbeta l).unpair
  refine ⟨mkEnv (envDefault e) L' z.1 z.2, ?_⟩
  have hbeta (j : ℕ) (hj : j < L') :
      valAt z.1 z.2 j = (if j = i then x else evalEnv e j) := by
    have hl : j < l.length := by simp [l, hj]
    have ebeta := Nat.beta_unbeta_coe l ⟨j, hl⟩
    change Nat.beta (Nat.unbeta l) j = l[j]'hl at ebeta
    simpa only [Nat.beta, valAt, z, l, List.getElem_ofFn] using ebeta
  have hdef : envDefault (mkEnv (envDefault e) L' z.1 z.2) = envDefault e := by
    simp [mkEnv, envDefault]
  have hlen : envLen (mkEnv (envDefault e) L' z.1 z.2) = L' := by
    simp [mkEnv, envLen]
  have ha : envA (mkEnv (envDefault e) L' z.1 z.2) = z.1 := by
    simp [mkEnv, envA]
  have hb : envB (mkEnv (envDefault e) L' z.1 z.2) = z.2 := by
    simp [mkEnv, envB]
  refine ⟨hdef, hlen, ?_, ?_⟩
  · rw [ha, hb, hbeta i (by omega)]
    simp
  · intro j hj hji
    rw [hlen] at hj
    rw [ha, hb, hbeta j hj]
    simp [hji]

lemma holds_someNat_iff_updateEnv (i : ℕ) (a : Formula) (e : ℕ) :
    holds (.someNat i a) (evalEnv e) ↔
      ∃ x e', UpdateEnv e i x e' ∧ holds a (evalEnv e') := by
  simp only [holds]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨e', he'⟩ := updateEnv_exists e i x
    exact ⟨x, e', he', by rwa [evalEnv_of_updateEnv he']⟩
  · rintro ⟨x, e', he', hx⟩
    rw [evalEnv_of_updateEnv he'] at hx
    exact ⟨x, hx⟩

/-! ## 3. Arithmetic formulas for order, pairing, syntax graphs, and assignment relations -/

/-- `leF i j` holds iff `v i ≤ v j`. -/
def leF (i j : ℕ) : Formula :=
  let k := max i j + 1
  someNat k (plus i k j)

lemma holds_leF (i j : ℕ) (v : ℕ → ℕ) : holds (leF i j) v ↔ v i ≤ v j := by
  unfold leF; dsimp only
  set k := max i j + 1
  have hi : i ≠ k := by omega
  have hj : j ≠ k := by omega
  simp only [holds, Function.update_self, Function.update_of_ne hi, Function.update_of_ne hj]
  constructor
  · rintro ⟨x, hx⟩; omega
  · intro h; exact ⟨v j - v i, by omega⟩

/-- `neF i j` holds iff `v i ≠ v j`. -/
def neF (i j : ℕ) : Formula := neg (equal i j)

lemma holds_neF (i j : ℕ) (v : ℕ → ℕ) : holds (neF i j) v ↔ v i ≠ v j := by
  simp [neF, holds]

/-- `succF i j` holds iff `v j = v i + 1`. -/
def succF (i j : ℕ) : Formula :=
  let c := max i j + 1
  someNat c (both (numeral c 1) (plus i c j))

lemma holds_succF (i j : ℕ) (v : ℕ → ℕ) :
    holds (succF i j) v ↔ v j = v i + 1 := by
  unfold succF; dsimp only
  set c := max i j + 1
  have hi : i ≠ c := by omega
  have hj : j ≠ c := by omega
  simp only [holds, both_iff, Function.update_self,
    Function.update_of_ne hi, Function.update_of_ne hj]
  constructor
  · rintro ⟨x, rfl, hx⟩; omega
  · intro h; exact ⟨1, rfl, by omega⟩

/-- `maxF i j k` holds iff `v k = max (v i) (v j)`. -/
def maxF (i j k : ℕ) : Formula :=
  disj (both (leF j i) (equal k i)) (both (leF i j) (equal k j))

lemma holds_maxF (i j k : ℕ) (v : ℕ → ℕ) :
    holds (maxF i j k) v ↔ v k = max (v i) (v j) := by
  simp only [maxF, holds, both_iff, holds_leF]
  omega

/-- `lin7F t p c` holds iff `v c = 7 * v p + t`. -/
def lin7F (t p c : ℕ) : Formula :=
  let s7 := max p c + 1
  let mul := s7 + 1
  let st := mul + 1
  someNat s7 (both (numeral s7 7)
    (someNat mul (both (times s7 p mul)
      (someNat st (both (numeral st t) (plus mul st c))))))

lemma holds_lin7F (t p c : ℕ) (v : ℕ → ℕ) :
    holds (lin7F t p c) v ↔ v c = 7 * v p + t := by
  unfold lin7F; dsimp only
  set s7 := max p c + 1
  set mul := s7 + 1
  set st := mul + 1
  have hp1 : p ≠ s7 := by omega
  have hc1 : c ≠ s7 := by omega
  have hp2 : p ≠ mul := by omega
  have hc2 : c ≠ mul := by omega
  have hs72 : s7 ≠ mul := by omega
  have hc3 : c ≠ st := by omega
  have hmul3 : mul ≠ st := by omega
  simp only [holds, both_iff, Function.update_self,
    Function.update_of_ne hp1, Function.update_of_ne hc1,
    Function.update_of_ne hp2, Function.update_of_ne hc2,
    Function.update_of_ne hs72, Function.update_of_ne hc3,
    Function.update_of_ne hmul3]
  constructor
  · rintro ⟨x7, rfl, xm, rfl, xt, rfl, hsum⟩; exact hsum.symm
  · intro h; exact ⟨7, rfl, 7 * v p, rfl, t, rfl, h.symm⟩

/-- Arithmetic graph of `Nat.pair`: `pairGraphAt i j k` holds iff `v k = Nat.pair (v i) (v j)`. -/
def pairGraphAt (i j k : ℕ) : Formula :=
  let s := max i (max j k) + 1
  let t := s + 1
  disj
    (both (ltF i j)
      (someNat s (both (times j j s) (plus s i k))))
    (both (leF j i)
      (someNat s (both (times i i s)
        (someNat t (both (plus s i t) (plus t j k))))))

theorem holds_pairGraphAt (i j k : ℕ) (v : ℕ → ℕ) :
    holds (pairGraphAt i j k) v ↔ v k = Nat.pair (v i) (v j) := by
  unfold pairGraphAt; dsimp only
  set s := max i (max j k) + 1
  set t := s + 1
  have his : i ≠ s := by omega
  have hjs : j ≠ s := by omega
  have hks : k ≠ s := by omega
  have hit : i ≠ t := by omega
  have hjt : j ≠ t := by omega
  have hkt : k ≠ t := by omega
  have hst : s ≠ t := by omega
  simp only [holds, both_iff, holds_ltF, holds_leF, Function.update_self,
    Function.update_of_ne his, Function.update_of_ne hjs, Function.update_of_ne hks,
    Function.update_of_ne hit, Function.update_of_ne hjt, Function.update_of_ne hkt,
    Function.update_of_ne hst]
  unfold Nat.pair
  split_ifs with hlt
  · constructor
    · rintro (⟨_, x, rfl, hx⟩ | ⟨hle, _⟩)
      · exact hx.symm
      · omega
    · intro h
      exact Or.inl ⟨hlt, v j * v j, rfl, h.symm⟩
  · have hle : v j ≤ v i := by omega
    constructor
    · rintro (⟨hlt', _⟩ | ⟨_, x, rfl, y, rfl, hy⟩)
      · omega
      · exact hy.symm
    · intro h
      exact Or.inr ⟨hle, v i * v i, rfl, v i * v i + v i, rfl, h.symm⟩

/-- Arithmetic graph of `formulaTag` and `formulaPayload`:
`tagPayloadF c t p` holds iff `v t = formulaTag (v c) ∧ v p = formulaPayload (v c)`. -/
def tagPayloadF (c t p : ℕ) : Formula :=
  let s7 := max c (max t p) + 1
  let mul := s7 + 1
  someNat s7 (both (numeral s7 7)
    (both (ltF t s7)
      (someNat mul (both (times s7 p mul) (plus mul t c)))))

theorem holds_tagPayloadF (c t p : ℕ) (v : ℕ → ℕ) :
    holds (tagPayloadF c t p) v ↔
      v t = formulaTag (v c) ∧ v p = formulaPayload (v c) := by
  unfold tagPayloadF; dsimp only
  set s7 := max c (max t p) + 1
  set mul := s7 + 1
  have hcs7 : c ≠ s7 := by omega
  have hts7 : t ≠ s7 := by omega
  have hps7 : p ≠ s7 := by omega
  have hcmul : c ≠ mul := by omega
  have htmul : t ≠ mul := by omega
  have hpmul : p ≠ mul := by omega
  have hs7mul : s7 ≠ mul := by omega
  simp only [holds, both_iff, holds_ltF, Function.update_self,
    Function.update_of_ne hcs7, Function.update_of_ne hts7, Function.update_of_ne hps7,
    Function.update_of_ne hcmul, Function.update_of_ne htmul, Function.update_of_ne hpmul,
    Function.update_of_ne hs7mul]
  unfold formulaTag formulaPayload
  constructor
  · rintro ⟨x7, rfl, hlt, xm, rfl, hsum⟩
    omega
  · rintro ⟨ht, hp⟩
    exact ⟨7, rfl, by omega, 7 * v p, rfl, by omega⟩

/-! ### Arithmetic constructor graphs for `decodeFormula` -/

def numeralCodeF (c i n : ℕ) : Formula :=
  let p := max c (max i n) + 1
  someNat p (both (pairGraphAt i n p) (lin7F 0 p c))

def equalCodeF (c i j : ℕ) : Formula :=
  let p := max c (max i j) + 1
  someNat p (both (pairGraphAt i j p) (lin7F 1 p c))

def plusCodeF (c i j k : ℕ) : Formula :=
  let q := max c (max i (max j k)) + 1
  let p := q + 1
  someNat q (both (pairGraphAt j k q)
    (someNat p (both (pairGraphAt i q p) (lin7F 2 p c))))

def timesCodeF (c i j k : ℕ) : Formula :=
  let q := max c (max i (max j k)) + 1
  let p := q + 1
  someNat q (both (pairGraphAt j k q)
    (someNat p (both (pairGraphAt i q p) (lin7F 3 p c))))

def negCodeF (c a : ℕ) : Formula := lin7F 4 a c

def disjCodeF (c a b : ℕ) : Formula :=
  let p := max c (max a b) + 1
  someNat p (both (pairGraphAt a b p) (lin7F 5 p c))

def someNatCodeF (c i a : ℕ) : Formula :=
  let p := max c (max i a) + 1
  someNat p (both (pairGraphAt i a p) (lin7F 6 p c))

theorem holds_numeralCodeF (c i n : ℕ) (v : ℕ → ℕ) :
    holds (numeralCodeF c i n) v ↔ IsNumeralCode (v c) (v i) (v n) := by
  unfold numeralCodeF; dsimp only
  set p := max c (max i n) + 1
  have hc : c ≠ p := by omega
  have hi : i ≠ p := by omega
  have hn : n ≠ p := by omega
  simp only [holds, both_iff, holds_pairGraphAt, holds_lin7F,
    Function.update_self, Function.update_of_ne hc,
    Function.update_of_ne hi, Function.update_of_ne hn, IsNumeralCode]
  simp

theorem holds_equalCodeF (c i j : ℕ) (v : ℕ → ℕ) :
    holds (equalCodeF c i j) v ↔ IsEqualCode (v c) (v i) (v j) := by
  unfold equalCodeF; dsimp only
  set p := max c (max i j) + 1
  have hc : c ≠ p := by omega
  have hi : i ≠ p := by omega
  have hj : j ≠ p := by omega
  simp only [holds, both_iff, holds_pairGraphAt, holds_lin7F,
    Function.update_self, Function.update_of_ne hc,
    Function.update_of_ne hi, Function.update_of_ne hj, IsEqualCode]
  simp

theorem holds_plusCodeF (c i j k : ℕ) (v : ℕ → ℕ) :
    holds (plusCodeF c i j k) v ↔ IsPlusCode (v c) (v i) (v j) (v k) := by
  unfold plusCodeF; dsimp only
  set q := max c (max i (max j k)) + 1
  set p := q + 1
  have hcq : c ≠ q := by omega
  have hiq : i ≠ q := by omega
  have hjq : j ≠ q := by omega
  have hkq : k ≠ q := by omega
  have hcp : c ≠ p := by omega
  have hip : i ≠ p := by omega
  have hqp : q ≠ p := by omega
  simp only [holds, both_iff, holds_pairGraphAt, holds_lin7F,
    Function.update_self, Function.update_of_ne hcq, Function.update_of_ne hiq,
    Function.update_of_ne hjq, Function.update_of_ne hkq,
    Function.update_of_ne hcp, Function.update_of_ne hip,
    Function.update_of_ne hqp, IsPlusCode]
  simp

theorem holds_timesCodeF (c i j k : ℕ) (v : ℕ → ℕ) :
    holds (timesCodeF c i j k) v ↔ IsTimesCode (v c) (v i) (v j) (v k) := by
  unfold timesCodeF; dsimp only
  set q := max c (max i (max j k)) + 1
  set p := q + 1
  have hcq : c ≠ q := by omega
  have hiq : i ≠ q := by omega
  have hjq : j ≠ q := by omega
  have hkq : k ≠ q := by omega
  have hcp : c ≠ p := by omega
  have hip : i ≠ p := by omega
  have hqp : q ≠ p := by omega
  simp only [holds, both_iff, holds_pairGraphAt, holds_lin7F,
    Function.update_self, Function.update_of_ne hcq, Function.update_of_ne hiq,
    Function.update_of_ne hjq, Function.update_of_ne hkq,
    Function.update_of_ne hcp, Function.update_of_ne hip,
    Function.update_of_ne hqp, IsTimesCode]
  simp

theorem holds_negCodeF (c a : ℕ) (v : ℕ → ℕ) :
    holds (negCodeF c a) v ↔ IsNegCode (v c) (v a) := by
  simp [negCodeF, holds_lin7F, IsNegCode]

theorem holds_disjCodeF (c a b : ℕ) (v : ℕ → ℕ) :
    holds (disjCodeF c a b) v ↔ IsDisjCode (v c) (v a) (v b) := by
  unfold disjCodeF; dsimp only
  set p := max c (max a b) + 1
  have hc : c ≠ p := by omega
  have ha : a ≠ p := by omega
  have hb : b ≠ p := by omega
  simp only [holds, both_iff, holds_pairGraphAt, holds_lin7F,
    Function.update_self, Function.update_of_ne hc,
    Function.update_of_ne ha, Function.update_of_ne hb, IsDisjCode]
  simp

theorem holds_someNatCodeF (c i a : ℕ) (v : ℕ → ℕ) :
    holds (someNatCodeF c i a) v ↔ IsSomeNatCode (v c) (v i) (v a) := by
  unfold someNatCodeF; dsimp only
  set p := max c (max i a) + 1
  have hc : c ≠ p := by omega
  have hi : i ≠ p := by omega
  have ha : a ≠ p := by omega
  simp only [holds, both_iff, holds_pairGraphAt, holds_lin7F,
    Function.update_self, Function.update_of_ne hc,
    Function.update_of_ne hi, Function.update_of_ne ha, IsSomeNatCode]
  simp

/-- Arithmetic graph of the direct subformula relation `DirectSubCode`. -/
def directSubCodeF (sub parent : ℕ) : Formula :=
  let aux := max sub parent + 1
  disj (negCodeF parent sub)
    (disj (someNat aux (disjCodeF parent sub aux))
      (disj (someNat aux (disjCodeF parent aux sub))
        (someNat aux (someNatCodeF parent aux sub))))

theorem holds_directSubCodeF (sub parent : ℕ) (v : ℕ → ℕ) :
    holds (directSubCodeF sub parent) v ↔ DirectSubCode (v sub) (v parent) := by
  unfold directSubCodeF; dsimp only
  set aux := max sub parent + 1
  have hsub : sub ≠ aux := by omega
  have hpar : parent ≠ aux := by omega
  simp only [DirectSubCode, holds, holds_negCodeF, holds_disjCodeF,
    holds_someNatCodeF, Function.update_self,
    Function.update_of_ne hsub, Function.update_of_ne hpar]

/-! ### Arithmetic formulas for Gödel β-read and coded assignments -/

/-- Relocated Gödel β-function read: `valAtF a b idx out` holds iff
`v out = valAt (v a) (v b) (v idx)`. -/
def valAtF (a b idx out : ℕ) : Formula :=
  let s0 := max a (max b (max idx out)) + 16
  let s1 := s0 + 1
  let s2 := s1 + 1
  let s3 := s2 + 1
  someNat s0 (both (equal s0 a)
    (someNat s1 (both (equal s1 b)
      (someNat s2 (both (equal s2 idx)
        (someNat s3 (both (equal s3 out)
          (someNat 2 (both (equal 2 s0)
            (someNat 3 (both (equal 3 s1)
              (someNat 5 (both (equal 5 s2)
                (someNat 6 (both (equal 6 s3) PowerGraph.cell)))))))))))))))

theorem holds_valAtF (a b idx out : ℕ) (v : ℕ → ℕ) :
    holds (valAtF a b idx out) v ↔ v out = valAt (v a) (v b) (v idx) := by
  unfold valAtF; dsimp only
  set s0 := max a (max b (max idx out)) + 16
  set s1 := s0 + 1
  set s2 := s1 + 1
  set s3 := s2 + 1
  have ha0 : a ≠ s0 := by omega
  have hb0 : b ≠ s0 := by omega
  have hb1 : b ≠ s1 := by omega
  have hi0 : idx ≠ s0 := by omega
  have hi1 : idx ≠ s1 := by omega
  have hi2 : idx ≠ s2 := by omega
  have ho0 : out ≠ s0 := by omega
  have ho1 : out ≠ s1 := by omega
  have ho2 : out ≠ s2 := by omega
  have ho3 : out ≠ s3 := by omega
  have h01 : s0 ≠ s1 := by omega
  have h02 : s0 ≠ s2 := by omega
  have h03 : s0 ≠ s3 := by omega
  have h12 : s1 ≠ s2 := by omega
  have h13 : s1 ≠ s3 := by omega
  have h23 : s2 ≠ s3 := by omega
  have h0_2 : s0 ≠ 2 := by omega
  have h1_2 : s1 ≠ 2 := by omega
  have h2_2 : s2 ≠ 2 := by omega
  have h3_2 : s3 ≠ 2 := by omega
  have h1_3 : s1 ≠ 3 := by omega
  have h2_3 : s2 ≠ 3 := by omega
  have h3_3 : s3 ≠ 3 := by omega
  have h2_5 : s2 ≠ 5 := by omega
  have h3_5 : s3 ≠ 5 := by omega
  have h3_6 : s3 ≠ 6 := by omega
  have h23_c : (2 : ℕ) ≠ 3 := by decide
  have h25_c : (2 : ℕ) ≠ 5 := by decide
  have h26_c : (2 : ℕ) ≠ 6 := by decide
  have h35_c : (3 : ℕ) ≠ 5 := by decide
  have h36_c : (3 : ℕ) ≠ 6 := by decide
  have h56_c : (5 : ℕ) ≠ 6 := by decide
  simp only [holds, both_iff, PowerGraph.cell_iff, Function.update_self,
    Function.update_of_ne ha0, Function.update_of_ne hb0, Function.update_of_ne hb1,
    Function.update_of_ne hi0, Function.update_of_ne hi1, Function.update_of_ne hi2,
    Function.update_of_ne ho0, Function.update_of_ne ho1, Function.update_of_ne ho2,
    Function.update_of_ne ho3, Function.update_of_ne h01, Function.update_of_ne h02,
    Function.update_of_ne h03, Function.update_of_ne h12, Function.update_of_ne h13,
    Function.update_of_ne h23, Function.update_of_ne h0_2, Function.update_of_ne h1_2,
    Function.update_of_ne h2_2, Function.update_of_ne h3_2, Function.update_of_ne h1_3,
    Function.update_of_ne h2_3, Function.update_of_ne h3_3, Function.update_of_ne h2_5,
    Function.update_of_ne h3_5, Function.update_of_ne h3_6,
    Function.update_of_ne h23_c, Function.update_of_ne h25_c, Function.update_of_ne h26_c,
    Function.update_of_ne h35_c, Function.update_of_ne h36_c, Function.update_of_ne h56_c]
  simp

/-- `mkEnvF d L a b e` holds iff `v e = mkEnv (v d) (v L) (v a) (v b)`. -/
def mkEnvF (d L a b e : ℕ) : Formula :=
  let s1 := max d (max L (max a (max b e))) + 1
  let s2 := s1 + 1
  someNat s1 (both (pairGraphAt a b s1)
    (someNat s2 (both (pairGraphAt L s1 s2) (pairGraphAt d s2 e))))

theorem holds_mkEnvF (d L a b e : ℕ) (v : ℕ → ℕ) :
    holds (mkEnvF d L a b e) v ↔ v e = mkEnv (v d) (v L) (v a) (v b) := by
  unfold mkEnvF; dsimp only
  set s1 := max d (max L (max a (max b e))) + 1
  set s2 := s1 + 1
  have hd1 : d ≠ s1 := by omega
  have hL1 : L ≠ s1 := by omega
  have ha1 : a ≠ s1 := by omega
  have hb1 : b ≠ s1 := by omega
  have he1 : e ≠ s1 := by omega
  have hd2 : d ≠ s2 := by omega
  have hL2 : L ≠ s2 := by omega
  have he2 : e ≠ s2 := by omega
  have h12 : s1 ≠ s2 := by omega
  simp only [mkEnv, holds, both_iff, holds_pairGraphAt, Function.update_self,
    Function.update_of_ne hd1, Function.update_of_ne hL1, Function.update_of_ne ha1,
    Function.update_of_ne hb1, Function.update_of_ne he1, Function.update_of_ne hd2,
    Function.update_of_ne hL2, Function.update_of_ne he2, Function.update_of_ne h12]
  simp

/-- `constEnvF n e` holds iff `v e = constEnv (v n)`. -/
def constEnvF (n e : ℕ) : Formula :=
  let z := max n e + 1
  someNat z (both (numeral z 0) (mkEnvF n z z z e))

theorem holds_constEnvF (n e : ℕ) (v : ℕ → ℕ) :
    holds (constEnvF n e) v ↔ v e = constEnv (v n) := by
  unfold constEnvF; dsimp only
  set z := max n e + 1
  have hn : n ≠ z := by omega
  have he : e ≠ z := by omega
  simp only [constEnv, holds, both_iff, holds_mkEnvF, Function.update_self,
    Function.update_of_ne hn, Function.update_of_ne he]
  simp

/-- `evalEnvF e i val` holds iff `v val = evalEnv (v e) (v i)`. -/
def evalEnvF (e i val : ℕ) : Formula :=
  let d := max e (max i val) + 1
  let L := d + 1
  let a := L + 1
  let b := a + 1
  someNat d (someNat L (someNat a (someNat b
    (both (mkEnvF d L a b e)
      (disj (both (ltF i L) (valAtF a b i val))
            (both (leF L i) (equal val d)))))))

theorem holds_evalEnvF (e i val : ℕ) (v : ℕ → ℕ) :
    holds (evalEnvF e i val) v ↔ v val = evalEnv (v e) (v i) := by
  unfold evalEnvF; dsimp only
  set d := max e (max i val) + 1
  set L := d + 1
  set a := L + 1
  set b := a + 1
  have hed : e ≠ d := by omega
  have heL : e ≠ L := by omega
  have hea : e ≠ a := by omega
  have heb : e ≠ b := by omega
  have hid : i ≠ d := by omega
  have hiL : i ≠ L := by omega
  have hia : i ≠ a := by omega
  have hib : i ≠ b := by omega
  have hvd : val ≠ d := by omega
  have hvL : val ≠ L := by omega
  have hva : val ≠ a := by omega
  have hvb : val ≠ b := by omega
  have hdL : d ≠ L := by omega
  have hda : d ≠ a := by omega
  have hdb : d ≠ b := by omega
  have hLa : L ≠ a := by omega
  have hLb : L ≠ b := by omega
  have hab : a ≠ b := by omega
  simp only [holds, both_iff, holds_mkEnvF, holds_ltF, holds_leF, holds_valAtF,
    Function.update_self,
    Function.update_of_ne hed, Function.update_of_ne heL, Function.update_of_ne hea,
    Function.update_of_ne heb, Function.update_of_ne hid, Function.update_of_ne hiL,
    Function.update_of_ne hia, Function.update_of_ne hib, Function.update_of_ne hvd,
    Function.update_of_ne hvL, Function.update_of_ne hva, Function.update_of_ne hvb,
    Function.update_of_ne hdL, Function.update_of_ne hda, Function.update_of_ne hdb,
    Function.update_of_ne hLa, Function.update_of_ne hLb, Function.update_of_ne hab]
  constructor
  · rintro ⟨xd, xL, xa, xb, hmk, hbranch⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (mkEnv_eq_iff xd xL xa xb (v e)).mp hmk
    unfold evalEnv
    split_ifs with hlt
    · rcases hbranch with ⟨_, hv⟩ | ⟨hle, _⟩
      · exact hv
      · omega
    · rcases hbranch with ⟨hlt', _⟩ | ⟨_, hv⟩
      · omega
      · exact hv
  · intro hv
    refine ⟨envDefault (v e), envLen (v e), envA (v e), envB (v e), ?_, ?_⟩
    · exact (mkEnv_eq_iff _ _ _ _ (v e)).mpr ⟨rfl, rfl, rfl, rfl⟩
    · unfold evalEnv at hv
      split_ifs at hv with hlt
      · exact Or.inl ⟨hlt, hv⟩
      · exact Or.inr ⟨by omega, hv⟩

/-- `updateEnvF e i x e'` holds iff `UpdateEnv (v e) (v i) (v x) (v e')`. -/
def updateEnvF (e i x e' : ℕ) : Formula :=
  let d := max e (max i (max x e')) + 1
  let L := d + 1
  let a := L + 1
  let b := a + 1
  let d' := b + 1
  let L' := d' + 1
  let a' := L' + 1
  let b' := a' + 1
  let i1 := b' + 1
  let j := i1 + 1
  let w := j + 1
  someNat d (someNat L (someNat a (someNat b
    (both (mkEnvF d L a b e)
      (someNat d' (someNat L' (someNat a' (someNat b'
        (both (mkEnvF d' L' a' b' e')
          (both (equal d' d)
            (both (someNat i1 (both (succF i i1) (maxF L i1 L')))
              (both (valAtF a' b' i x)
                (allN j (impl (both (ltF j L') (neF j i))
                  (someNat w (both (evalEnvF e j w) (valAtF a' b' j w)))))))))))))))))

set_option maxHeartbeats 600000 in
theorem holds_updateEnvF (e i x e' : ℕ) (v : ℕ → ℕ) :
    holds (updateEnvF e i x e') v ↔ UpdateEnv (v e) (v i) (v x) (v e') := by
  unfold updateEnvF; dsimp only
  set d := max e (max i (max x e')) + 1
  set L := d + 1
  set a := L + 1
  set b := a + 1
  set d' := b + 1
  set L' := d' + 1
  set a' := L' + 1
  set b' := a' + 1
  set i1 := b' + 1
  set j := i1 + 1
  set w := j + 1
  simp only [holds, both_iff, all_iff, impl_iff,
    holds_mkEnvF, holds_succF, holds_maxF, holds_valAtF,
    holds_ltF, holds_neF, holds_evalEnvF]
  have hclean : ∀ (xd xL xa xb xd' xL' xa' xb' : ℕ),
      let v1 := Function.update (Function.update (Function.update (Function.update v d xd) L xL) a xa) b xb
      let v2 := Function.update (Function.update (Function.update (Function.update v1 d' xd') L' xL') a' xa') b' xb'
      v1 e = v e ∧ v1 d = xd ∧ v1 L = xL ∧ v1 a = xa ∧ v1 b = xb ∧
      v2 e = v e ∧ v2 i = v i ∧ v2 x = v x ∧ v2 e' = v e' ∧
      v2 d = xd ∧ v2 L = xL ∧ v2 d' = xd' ∧ v2 L' = xL' ∧ v2 a' = xa' ∧ v2 b' = xb' := by
    intro xd xL xa xb xd' xL' xa' xb'
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Function.update_of_ne (show e ≠ b by omega), Function.update_of_ne (show e ≠ a by omega),
        Function.update_of_ne (show e ≠ L by omega), Function.update_of_ne (show e ≠ d by omega)]
    · simp only [Function.update_of_ne (show d ≠ b by omega), Function.update_of_ne (show d ≠ a by omega),
        Function.update_of_ne (show d ≠ L by omega), Function.update_self]
    · simp only [Function.update_of_ne (show L ≠ b by omega), Function.update_of_ne (show L ≠ a by omega),
        Function.update_self]
    · simp only [Function.update_of_ne (show a ≠ b by omega), Function.update_self]
    · exact Function.update_self _ _ _
    · simp only [Function.update_of_ne (show e ≠ b' by omega), Function.update_of_ne (show e ≠ a' by omega),
        Function.update_of_ne (show e ≠ L' by omega), Function.update_of_ne (show e ≠ d' by omega),
        Function.update_of_ne (show e ≠ b by omega), Function.update_of_ne (show e ≠ a by omega),
        Function.update_of_ne (show e ≠ L by omega), Function.update_of_ne (show e ≠ d by omega)]
    · simp only [Function.update_of_ne (show i ≠ b' by omega), Function.update_of_ne (show i ≠ a' by omega),
        Function.update_of_ne (show i ≠ L' by omega), Function.update_of_ne (show i ≠ d' by omega),
        Function.update_of_ne (show i ≠ b by omega), Function.update_of_ne (show i ≠ a by omega),
        Function.update_of_ne (show i ≠ L by omega), Function.update_of_ne (show i ≠ d by omega)]
    · simp only [Function.update_of_ne (show x ≠ b' by omega), Function.update_of_ne (show x ≠ a' by omega),
        Function.update_of_ne (show x ≠ L' by omega), Function.update_of_ne (show x ≠ d' by omega),
        Function.update_of_ne (show x ≠ b by omega), Function.update_of_ne (show x ≠ a by omega),
        Function.update_of_ne (show x ≠ L by omega), Function.update_of_ne (show x ≠ d by omega)]
    · simp only [Function.update_of_ne (show e' ≠ b' by omega), Function.update_of_ne (show e' ≠ a' by omega),
        Function.update_of_ne (show e' ≠ L' by omega), Function.update_of_ne (show e' ≠ d' by omega),
        Function.update_of_ne (show e' ≠ b by omega), Function.update_of_ne (show e' ≠ a by omega),
        Function.update_of_ne (show e' ≠ L by omega), Function.update_of_ne (show e' ≠ d by omega)]
    · simp only [Function.update_of_ne (show d ≠ b' by omega), Function.update_of_ne (show d ≠ a' by omega),
        Function.update_of_ne (show d ≠ L' by omega), Function.update_of_ne (show d ≠ d' by omega),
        Function.update_of_ne (show d ≠ b by omega), Function.update_of_ne (show d ≠ a by omega),
        Function.update_of_ne (show d ≠ L by omega), Function.update_self]
    · simp only [Function.update_of_ne (show L ≠ b' by omega), Function.update_of_ne (show L ≠ a' by omega),
        Function.update_of_ne (show L ≠ L' by omega), Function.update_of_ne (show L ≠ d' by omega),
        Function.update_of_ne (show L ≠ b by omega), Function.update_of_ne (show L ≠ a by omega),
        Function.update_self]
    · simp only [Function.update_of_ne (show d' ≠ b' by omega), Function.update_of_ne (show d' ≠ a' by omega),
        Function.update_of_ne (show d' ≠ L' by omega), Function.update_self]
    · simp only [Function.update_of_ne (show L' ≠ b' by omega), Function.update_of_ne (show L' ≠ a' by omega),
        Function.update_self]
    · simp only [Function.update_of_ne (show a' ≠ b' by omega), Function.update_self]
    · exact Function.update_self _ _ _
  constructor
  · rintro ⟨xd, xL, xa, xb, hmk1, xd', xL', xa', xb', hmk2, hdd, ⟨xi1, hsucc, hmax⟩, hval_i, hall⟩
    have hc := hclean xd xL xa xb xd' xL' xa' xb'
    dsimp only at hc
    rcases hc with ⟨he1, hd1, hL1, ha1, hb1, he2, hi2, hx2, he'2, hd2, hL2, hd'2, hL'2, ha'2, hb'2⟩
    rw [he1, hd1, hL1, ha1, hb1] at hmk1
    rw [he'2, hd'2, hL'2, ha'2, hb'2] at hmk2
    rw [hd'2, hd2] at hdd
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (mkEnv_eq_iff xd xL xa xb (v e)).mp hmk1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (mkEnv_eq_iff xd' xL' xa' xb' (v e')).mp hmk2
    have hsucc' : xi1 = v i + 1 := by
      simpa only [Function.update_self, Function.update_of_ne (show i ≠ i1 by omega), hi2] using hsucc
    have hmax' : envLen (v e') = max (envLen (v e)) (v i + 1) := by
      rw [← hsucc']
      simpa only [Function.update_self, Function.update_of_ne (show L' ≠ i1 by omega),
        Function.update_of_ne (show L ≠ i1 by omega), hL'2, hL2] using hmax
    have hval_i' : valAt (envA (v e')) (envB (v e')) (v i) = v x := by
      rw [hx2, ha'2, hb'2, hi2] at hval_i
      exact hval_i.symm
    refine ⟨hdd, hmax', hval_i', ?_⟩
    intro jj hjj hneji
    have hj_step := hall jj
    have hcond : jj < envLen (v e') ∧ jj ≠ v i := ⟨hjj, hneji⟩
    have hcond' :
        (Function.update
          (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update (Function.update
              (Function.update v d (envDefault (v e))) L (envLen (v e))) a (envA (v e))) b (envB (v e)))
            d' (envDefault (v e'))) L' (envLen (v e'))) a' (envA (v e'))) b' (envB (v e')))
          j jj) j <
        (Function.update
          (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update (Function.update
              (Function.update v d (envDefault (v e))) L (envLen (v e))) a (envA (v e))) b (envB (v e)))
            d' (envDefault (v e'))) L' (envLen (v e'))) a' (envA (v e'))) b' (envB (v e')))
          j jj) L' ∧
        (Function.update
          (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update (Function.update
              (Function.update v d (envDefault (v e))) L (envLen (v e))) a (envA (v e))) b (envB (v e)))
            d' (envDefault (v e'))) L' (envLen (v e'))) a' (envA (v e'))) b' (envB (v e')))
          j jj) j ≠
        (Function.update
          (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update (Function.update
              (Function.update v d (envDefault (v e))) L (envLen (v e))) a (envA (v e))) b (envB (v e)))
            d' (envDefault (v e'))) L' (envLen (v e'))) a' (envA (v e'))) b' (envB (v e')))
          j jj) i := by
      simpa only [Function.update_self, Function.update_of_ne (show L' ≠ j by omega),
        Function.update_of_ne (show i ≠ j by omega), hL'2, hi2] using hcond
    obtain ⟨xw, hwe, hwa⟩ := hj_step hcond'
    have hwe' : xw = evalEnv (v e) jj := by
      simpa only [Function.update_self, Function.update_of_ne (show e ≠ w by omega),
        Function.update_of_ne (show e ≠ j by omega),
        Function.update_of_ne (show j ≠ w by omega), he2] using hwe
    have hwa' : xw = valAt (envA (v e')) (envB (v e')) jj := by
      simpa only [Function.update_self, Function.update_of_ne (show a' ≠ w by omega),
        Function.update_of_ne (show a' ≠ j by omega),
        Function.update_of_ne (show b' ≠ w by omega),
        Function.update_of_ne (show b' ≠ j by omega),
        Function.update_of_ne (show j ≠ w by omega), ha'2, hb'2] using hwa
    exact hwa'.symm.trans hwe'
  · rintro ⟨hdd, hLmax, hval_i, hall⟩
    refine ⟨envDefault (v e), envLen (v e), envA (v e), envB (v e), ?_,
      envDefault (v e'), envLen (v e'), envA (v e'), envB (v e'), ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      have hc := hclean (envDefault (v e)) (envLen (v e)) (envA (v e)) (envB (v e))
        (envDefault (v e')) (envLen (v e')) (envA (v e')) (envB (v e'))
      dsimp only at hc
      rcases hc with ⟨he1, hd1, hL1, ha1, hb1, he2, hi2, hx2, he'2, hd2, hL2, hd'2, hL'2, ha'2, hb'2⟩
    · rw [he1, hd1, hL1, ha1, hb1]
      exact (mkEnv_eq_iff _ _ _ _ (v e)).mpr ⟨rfl, rfl, rfl, rfl⟩
    · rw [he'2, hd'2, hL'2, ha'2, hb'2]
      exact (mkEnv_eq_iff _ _ _ _ (v e')).mpr ⟨rfl, rfl, rfl, rfl⟩
    · rw [hd'2, hd2]; exact hdd
    · refine ⟨v i + 1, ?_, ?_⟩
      · simp only [Function.update_self, Function.update_of_ne (show i ≠ i1 by omega), hi2]
      · rw [Function.update_of_ne (show L' ≠ i1 by omega),
          Function.update_of_ne (show L ≠ i1 by omega),
          Function.update_self, hL'2, hL2]
        exact hLmax
    · rw [hx2, ha'2, hb'2, hi2]; exact hval_i.symm
    · intro jj hcond
      have hcond' : jj < envLen (v e') ∧ jj ≠ v i := by
        simpa only [Function.update_self, Function.update_of_ne (show L' ≠ j by omega),
          Function.update_of_ne (show i ≠ j by omega), hL'2, hi2] using hcond
      refine ⟨evalEnv (v e) jj, ?_, ?_⟩
      · simp only [Function.update_self, Function.update_of_ne (show e ≠ w by omega),
          Function.update_of_ne (show e ≠ j by omega),
          Function.update_of_ne (show j ≠ w by omega), he2]
      · simp only [Function.update_self, Function.update_of_ne (show a' ≠ w by omega),
          Function.update_of_ne (show a' ≠ j by omega),
          Function.update_of_ne (show b' ≠ w by omega),
          Function.update_of_ne (show b' ≠ j by omega),
          Function.update_of_ne (show j ≠ w by omega), ha'2,
          hall jj hcond'.1 hcond'.2]

/-! ## 4. Bounded truth tables and their membership in `Sω1` -/

/-- `evalEnvConstF z i out` holds iff `v out = evalEnv (v z) i`. -/
def evalEnvConstF (z i out : ℕ) : Formula :=
  let iv := max z out + 1
  someNat iv (both (numeral iv i) (evalEnvF z iv out))

lemma holds_evalEnvConstF (z i out : ℕ) (v : ℕ → ℕ) :
    holds (evalEnvConstF z i out) v ↔ v out = evalEnv (v z) i := by
  unfold evalEnvConstF; dsimp only
  set iv := max z out + 1
  have hz : z ≠ iv := by omega
  have ho : out ≠ iv := by omega
  simp only [holds, both_iff, holds_evalEnvF, Function.update_self,
    Function.update_of_ne hz, Function.update_of_ne ho]
  simp

/-- Bind a list of variables to their values under `evalEnv (v z)`. -/
def bindEnvVars (z : ℕ) : List ℕ → Formula → Formula
  | [], a => a
  | i :: is, a =>
      someNat i (both (evalEnvConstF z i i) (bindEnvVars z is a))

/-- Valuation produced by `bindEnvVars`. -/
def bindEnvVals (z : ℕ) : List ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | [], v => v
  | i :: is, v => bindEnvVals z is (Function.update v i (evalEnv (v z) i))

lemma holds_bindEnvVars (z : ℕ) (l : List ℕ) (a : Formula) (v : ℕ → ℕ)
    (hz : z ∉ l) :
    holds (bindEnvVars z l a) v ↔ holds a (bindEnvVals z l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i is ih =>
      have hzi : z ≠ i := by
        intro e; subst i; exact hz (by simp)
      have hzis : z ∉ is := by
        intro hm; exact hz (by simp [hm])
      simp only [bindEnvVars, holds, both_iff, holds_evalEnvConstF, bindEnvVals]
      constructor
      · rintro ⟨n, hn, hnb⟩
        have hnz : n = evalEnv (v z) i := by
          simpa only [Function.update_self, Function.update_of_ne hzi] using hn
        subst n
        exact (ih (Function.update v i (evalEnv (v z) i)) hzis).mp hnb
      · intro h
        have hnb := (ih (Function.update v i (evalEnv (v z) i)) hzis).mpr h
        exact ⟨evalEnv (v z) i, by simp only [Function.update_self, Function.update_of_ne hzi], hnb⟩

lemma bindEnvVals_not_mem (z : ℕ) (l : List ℕ) (v : ℕ → ℕ) {i : ℕ}
    (hi : i ∉ l) : bindEnvVals z l v i = v i := by
  induction l generalizing v with
  | nil => rfl
  | cons j js ih =>
      have hij : i ≠ j := by intro e; subst j; exact hi (by simp)
      have his : i ∉ js := by intro hm; exact hi (by simp [hm])
      simp [bindEnvVals, ih _ his, Function.update_of_ne hij]

lemma bindEnvVals_mem (z : ℕ) (l : List ℕ) (v : ℕ → ℕ)
    (hl : l.Nodup) (hz : z ∉ l) {i : ℕ} (hi : i ∈ l) :
    bindEnvVals z l v i = evalEnv (v z) i := by
  induction l generalizing v with
  | nil => simp at hi
  | cons j js ih =>
      rw [List.nodup_cons] at hl
      have hzjs : z ∉ js := by intro hm; exact hz (by simp [hm])
      have hzj : z ≠ j := by intro e; subst j; exact hz (by simp)
      simp only [List.mem_cons] at hi
      rcases hi with rfl | his
      · simp only [bindEnvVals]
        rw [bindEnvVals_not_mem z js _ hl.1]
        simp
      · simp only [bindEnvVals]
        rw [ih _ hl.2 hzjs his, Function.update_of_ne hzj]

/-- Arithmetic formula evaluating a fixed `a : Formula` on the coded assignment in variable `eVar`. -/
noncomputable def evalOnEnv (eVar : ℕ) (a : Formula) : Formula :=
  let z := freshVar (insert eVar (freeVars a))
  someNat z (both (equal z eVar) (bindEnvVars z (freeVars a).toList a))

theorem holds_evalOnEnv (eVar : ℕ) (a : Formula) (v : ℕ → ℕ) :
    holds (evalOnEnv eVar a) v ↔ holds a (evalEnv (v eVar)) := by
  let z := freshVar (insert eVar (freeVars a))
  let l := (freeVars a).toList
  have hz_not : z ∉ insert eVar (freeVars a) := freshVar_not_mem _
  have hze : eVar ≠ z := by
    intro h
    exact hz_not (h ▸ Finset.mem_insert_self eVar (freeVars a))
  have hz : z ∉ l := by
    intro hm
    have : z ∈ freeVars a := by simpa [l] using hm
    exact hz_not (Finset.mem_insert_of_mem this)
  have hnodup : l.Nodup := by simpa [l] using Finset.nodup_toList (freeVars a)
  simp only [evalOnEnv, holds, both_iff]
  change (∃ n, (Function.update v z n) z = (Function.update v z n) eVar ∧
      holds (bindEnvVars z l a) (Function.update v z n)) ↔ _
  constructor
  · rintro ⟨n, hne, hnb⟩
    have hnv : n = v eVar := by
      simpa only [Function.update_self, Function.update_of_ne hze] using hne
    subst n
    have hb := (holds_bindEnvVars z l a (Function.update v z (v eVar)) hz).mp hnb
    apply (holds_eq_of_freeVars (a := a)
      (v := bindEnvVals z l (Function.update v z (v eVar)))
      (w := evalEnv (v eVar)) ?_).mp hb
    intro i hi
    have hil : i ∈ l := by simpa [l] using hi
    rw [bindEnvVals_mem z l _ hnodup hz hil, Function.update_self]
  · intro h
    refine ⟨v eVar, by simp only [Function.update_self, Function.update_of_ne hze], ?_⟩
    apply (holds_bindEnvVars z l a _ hz).mpr
    apply (holds_eq_of_freeVars (a := a)
      (v := evalEnv (v eVar))
      (w := bindEnvVals z l (Function.update v z (v eVar))) ?_).mp h
    intro i hi
    have hil : i ∈ l := by simpa [l] using hi
    rw [bindEnvVals_mem z l _ hnodup hz hil, Function.update_self]

/-- Single-code row of the coded truth table for `decodeFormula c`. -/
noncomputable def truthRowFormula (c : ℕ) : Formula :=
  someNat 1 (both (numeral 1 c)
    (someNat 2 (both (pairGraphAt 1 2 0) (evalOnEnv 2 (decodeFormula c)))))

lemma holds_truthRowFormula (c z : ℕ) :
    holds (truthRowFormula c) (fun _ => z) ↔
      (Nat.unpair z).1 = c ∧ holds (decodeFormula c) (evalEnv (Nat.unpair z).2) := by
  simp only [truthRowFormula, holds, both_iff, holds_pairGraphAt, holds_evalOnEnv,
    Function.update_self,
    Function.update_of_ne (show (0 : ℕ) ≠ 2 by decide),
    Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide),
    Function.update_of_ne (show (1 : ℕ) ≠ 2 by decide)]
  constructor
  · rintro ⟨c', rfl, e, hz, hsat⟩
    rw [hz, Nat.unpair_pair]
    exact ⟨rfl, hsat⟩
  · rintro ⟨hc, hsat⟩
    refine ⟨c, rfl, (Nat.unpair z).2, ?_, hsat⟩
    rw [← hc, Nat.pair_unpair]

/-- Finite disjunction of truth rows for all formula codes `c ≤ n`. -/
noncomputable def truthTableFormula : ℕ → Formula
  | 0 => truthRowFormula 0
  | n + 1 => disj (truthTableFormula n) (truthRowFormula (n + 1))

/-- The exact coded truth table for all formula codes `c ≤ n`. -/
def truthTableUpTo (n : ℕ) : Set ℕ :=
  {z | (Nat.unpair z).1 ≤ n ∧
    holds (decodeFormula (Nat.unpair z).1) (evalEnv (Nat.unpair z).2)}

lemma holds_truthTableFormula (n z : ℕ) :
    holds (truthTableFormula n) (fun _ => z) ↔ z ∈ truthTableUpTo n := by
  induction n with
  | zero =>
      simp only [truthTableFormula, holds_truthRowFormula, truthTableUpTo,
        Set.mem_ofPred_eq, Nat.le_zero]
      constructor
      · rintro ⟨h0, hs⟩; exact ⟨h0, by rwa [h0]⟩
      · rintro ⟨h0, hs⟩; exact ⟨h0, by rwa [h0] at hs⟩
  | succ n ih =>
      simp only [truthTableFormula, holds, ih, holds_truthRowFormula,
        truthTableUpTo, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hle, hs⟩ | ⟨heq, hs⟩)
        · exact ⟨Nat.le_succ_of_le hle, hs⟩
        · exact ⟨by omega, by rwa [heq]⟩
      · rintro ⟨hle, hs⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨Nat.lt_succ_iff.mp hlt, hs⟩
        · exact Or.inr ⟨heq, by rwa [heq] at hs⟩

theorem truthTableUpTo_mem_Sω1 (n : ℕ) : truthTableUpTo n ∈ Sω1 := by
  rw [Sω1_eq_H]
  exact ⟨truthTableFormula n, fun z => (holds_truthTableFormula n z).symm⟩

/-! ## 5. Tarski local-closure specification and uniform `S2Formula` coding -/

/-- Local Tarski truth-table closure for all formula codes `c ≤ n`. -/
def IsTruthTableUpTo (n : ℕ) (T : Set ℕ) : Prop :=
  ∀ c ≤ n, ∀ e,
    (∀ i m, IsNumeralCode c i m → (Nat.pair c e ∈ T ↔ evalEnv e i = m)) ∧
    (∀ i j, IsEqualCode c i j → (Nat.pair c e ∈ T ↔ evalEnv e i = evalEnv e j)) ∧
    (∀ i j k, IsPlusCode c i j k →
      (Nat.pair c e ∈ T ↔ evalEnv e i + evalEnv e j = evalEnv e k)) ∧
    (∀ i j k, IsTimesCode c i j k →
      (Nat.pair c e ∈ T ↔ evalEnv e i * evalEnv e j = evalEnv e k)) ∧
    (∀ ca, IsNegCode c ca → (Nat.pair c e ∈ T ↔ Nat.pair ca e ∉ T)) ∧
    (∀ ca cb, IsDisjCode c ca cb →
      (Nat.pair c e ∈ T ↔ Nat.pair ca e ∈ T ∨ Nat.pair cb e ∈ T)) ∧
    (∀ i ca, IsSomeNatCode c i ca →
      (Nat.pair c e ∈ T ↔ ∃ x e', UpdateEnv e i x e' ∧ Nat.pair ca e' ∈ T))

theorem truthTableUpTo_isTruthTable (n : ℕ) :
    IsTruthTableUpTo n (truthTableUpTo n) := by
  intro c hc e
  have hmem : ∀ c' e', c' ≤ n →
      (Nat.pair c' e' ∈ truthTableUpTo n ↔ holds (decodeFormula c') (evalEnv e')) := by
    intro c' e' hc'
    simp [truthTableUpTo, hc']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i m hcode
    rw [hmem c e hc, decodeFormula_numeralCode hcode, holds]
  · intro i j hcode
    rw [hmem c e hc, decodeFormula_equalCode hcode, holds]
  · intro i j k hcode
    rw [hmem c e hc, decodeFormula_plusCode hcode, holds]
  · intro i j k hcode
    rw [hmem c e hc, decodeFormula_timesCode hcode, holds]
  · intro ca hcode
    have hlt : ca < c := directSubCode_lt (Or.inl hcode)
    rw [hmem c e hc, hmem ca e (by omega), decodeFormula_negCode hcode, holds]
  · intro ca cb hcode
    have hlta : ca < c := directSubCode_lt (Or.inr (Or.inl ⟨cb, hcode⟩))
    have hltb : cb < c := directSubCode_lt (Or.inr (Or.inr (Or.inl ⟨ca, hcode⟩)))
    rw [hmem c e hc, hmem ca e (by omega), hmem cb e (by omega),
      decodeFormula_disjCode hcode, holds]
  · intro i ca hcode
    have hlta : ca < c := directSubCode_lt (Or.inr (Or.inr (Or.inr ⟨i, hcode⟩)))
    rw [hmem c e hc, decodeFormula_someNatCode hcode, holds_someNat_iff_updateEnv]
    exact exists_congr fun x => exists_congr fun e' =>
      and_congr_right fun _ => (hmem ca e' (by omega)).symm

theorem truthTableUpTo_sound (n : ℕ) (T : Set ℕ) (hT : IsTruthTableUpTo n T) :
    ∀ c ≤ n, ∀ e, Nat.pair c e ∈ T ↔ holds (decodeFormula c) (evalEnv e) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
      intro hc e
      obtain ⟨hnum, heq, hplus, htimes, hneg, hdisj, hsome⟩ := hT c hc e
      cases hdec : decodeFormula c with
      | numeral i m =>
          have hcode := (decodeFormula_eq_numeral_iff c i m).mp hdec
          exact (hnum i m hcode).trans (by simp [holds])
      | equal i j =>
          have hcode := (decodeFormula_eq_equal_iff c i j).mp hdec
          exact (heq i j hcode).trans (by simp [holds])
      | plus i j k =>
          have hcode := (decodeFormula_eq_plus_iff c i j k).mp hdec
          exact (hplus i j k hcode).trans (by simp [holds])
      | times i j k =>
          have hcode := (decodeFormula_eq_times_iff c i j k).mp hdec
          exact (htimes i j k hcode).trans (by simp [holds])
      | neg a =>
          have hcode := (decodeFormula_eq_neg_iff c a).mp hdec
          have hlt : encodeFormula a < c := directSubCode_lt (Or.inl hcode)
          rw [hneg (encodeFormula a) hcode, ih (encodeFormula a) hlt (by omega) e,
            decodeFormula_encodeFormula, holds]
      | disj a b =>
          have hcode := (decodeFormula_eq_disj_iff c a b).mp hdec
          have hlta : encodeFormula a < c :=
            directSubCode_lt (Or.inr (Or.inl ⟨encodeFormula b, hcode⟩))
          have hltb : encodeFormula b < c :=
            directSubCode_lt (Or.inr (Or.inr (Or.inl ⟨encodeFormula a, hcode⟩)))
          rw [hdisj (encodeFormula a) (encodeFormula b) hcode,
            ih (encodeFormula a) hlta (by omega) e,
            ih (encodeFormula b) hltb (by omega) e,
            decodeFormula_encodeFormula, decodeFormula_encodeFormula, holds]
      | someNat i a =>
          have hcode := (decodeFormula_eq_someNat_iff c i a).mp hdec
          have hlta : encodeFormula a < c :=
            directSubCode_lt (Or.inr (Or.inr (Or.inr ⟨i, hcode⟩)))
          rw [hsome i (encodeFormula a) hcode, holds_someNat_iff_updateEnv]
          exact exists_congr fun x => exists_congr fun e' =>
            and_congr_right fun _ => by
              rw [ih (encodeFormula a) hlta (by omega) e', decodeFormula_encodeFormula]

/-! ### `S2Formula` encoding of `IsTruthTableUpTo` and `CodedTruth decodeFormula` -/

def s2Both (φ ψ : S2Formula) : S2Formula :=
  .neg (.disj (.neg φ) (.neg ψ))

def s2AllNat (i : ℕ) (φ : S2Formula) : S2Formula :=
  .neg (.someNat i (.neg φ))

def s2Impl (φ ψ : S2Formula) : S2Formula :=
  .disj (.neg φ) ψ

def s2Iff (φ ψ : S2Formula) : S2Formula :=
  s2Both (s2Impl φ ψ) (s2Impl ψ φ)

lemma holds2_s2Both (v : ℕ → ℕ) (V : ℕ → Set ℕ) (φ ψ : S2Formula) :
    holds2 v V (s2Both φ ψ) ↔ holds2 v V φ ∧ holds2 v V ψ := by
  simp [s2Both, holds2]

lemma holds2_s2AllNat (v : ℕ → ℕ) (V : ℕ → Set ℕ) (i : ℕ) (φ : S2Formula) :
    holds2 v V (s2AllNat i φ) ↔ ∀ n, holds2 (Function.update v i n) V φ := by
  simp [s2AllNat, holds2]

lemma holds2_s2Impl (v : ℕ → ℕ) (V : ℕ → Set ℕ) (φ ψ : S2Formula) :
    holds2 v V (s2Impl φ ψ) ↔ (holds2 v V φ → holds2 v V ψ) := by
  simp [s2Impl, holds2, imp_iff_not_or]

lemma holds2_s2Iff (v : ℕ → ℕ) (V : ℕ → Set ℕ) (φ ψ : S2Formula) :
    holds2 v V (s2Iff φ ψ) ↔ (holds2 v V φ ↔ holds2 v V ψ) := by
  simp [s2Iff, holds2_s2Both, holds2_s2Impl, iff_iff_implies_and_implies]

/-- `memPairS2 c e X` holds iff `Nat.pair (v c) (v e) ∈ V X`. -/
def memPairS2 (c e X : ℕ) : S2Formula :=
  let p := max c e + 1
  .someNat p (s2Both (.atom (pairGraphAt c e p)) (.mem p X))

lemma holds2_memPairS2 (c e X : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    holds2 v V (memPairS2 c e X) ↔ Nat.pair (v c) (v e) ∈ V X := by
  unfold memPairS2; dsimp only
  set p := max c e + 1
  have hc : c ≠ p := by omega
  have he : e ≠ p := by omega
  simp only [holds2, holds2_s2Both, holds_pairGraphAt, Function.update_self,
    Function.update_of_ne hc, Function.update_of_ne he]
  simp

/-- Arithmetic formula for `evalEnv (v e) (v i) = evalEnv (v e) (v j)`. -/
def evalEqF (e i j : ℕ) : Formula :=
  let w := max e (max i j) + 1
  someNat w (both (evalEnvF e i w) (evalEnvF e j w))

lemma holds_evalEqF (e i j : ℕ) (v : ℕ → ℕ) :
    holds (evalEqF e i j) v ↔ evalEnv (v e) (v i) = evalEnv (v e) (v j) := by
  unfold evalEqF; dsimp only
  set w := max e (max i j) + 1
  have he : e ≠ w := by omega
  have hi : i ≠ w := by omega
  have hj : j ≠ w := by omega
  simp only [holds, both_iff, holds_evalEnvF, Function.update_self,
    Function.update_of_ne he, Function.update_of_ne hi, Function.update_of_ne hj]
  simp

/-- Arithmetic formula for `evalEnv (v e) (v i) + evalEnv (v e) (v j) = evalEnv (v e) (v k)`. -/
def evalPlusF (e i j k : ℕ) : Formula :=
  let wi := max e (max i (max j k)) + 1
  let wj := wi + 1
  let wk := wj + 1
  someNat wi (someNat wj (someNat wk
    (both (evalEnvF e i wi)
      (both (evalEnvF e j wj)
        (both (evalEnvF e k wk) (plus wi wj wk))))))

lemma holds_evalPlusF (e i j k : ℕ) (v : ℕ → ℕ) :
    holds (evalPlusF e i j k) v ↔
      evalEnv (v e) (v i) + evalEnv (v e) (v j) = evalEnv (v e) (v k) := by
  unfold evalPlusF; dsimp only
  set wi := max e (max i (max j k)) + 1
  set wj := wi + 1
  set wk := wj + 1
  simp only [holds, both_iff, holds_evalEnvF, Function.update_self,
    Function.update_of_ne (show e ≠ wi by omega),
    Function.update_of_ne (show e ≠ wj by omega),
    Function.update_of_ne (show e ≠ wk by omega),
    Function.update_of_ne (show i ≠ wi by omega),
    Function.update_of_ne (show i ≠ wj by omega),
    Function.update_of_ne (show i ≠ wk by omega),
    Function.update_of_ne (show j ≠ wi by omega),
    Function.update_of_ne (show j ≠ wj by omega),
    Function.update_of_ne (show j ≠ wk by omega),
    Function.update_of_ne (show k ≠ wi by omega),
    Function.update_of_ne (show k ≠ wj by omega),
    Function.update_of_ne (show k ≠ wk by omega),
    Function.update_of_ne (show wi ≠ wj by omega),
    Function.update_of_ne (show wi ≠ wk by omega),
    Function.update_of_ne (show wj ≠ wk by omega)]
  simp

/-- Arithmetic formula for `evalEnv (v e) (v i) * evalEnv (v e) (v j) = evalEnv (v e) (v k)`. -/
def evalTimesF (e i j k : ℕ) : Formula :=
  let wi := max e (max i (max j k)) + 1
  let wj := wi + 1
  let wk := wj + 1
  someNat wi (someNat wj (someNat wk
    (both (evalEnvF e i wi)
      (both (evalEnvF e j wj)
        (both (evalEnvF e k wk) (times wi wj wk))))))

lemma holds_evalTimesF (e i j k : ℕ) (v : ℕ → ℕ) :
    holds (evalTimesF e i j k) v ↔
      evalEnv (v e) (v i) * evalEnv (v e) (v j) = evalEnv (v e) (v k) := by
  unfold evalTimesF; dsimp only
  set wi := max e (max i (max j k)) + 1
  set wj := wi + 1
  set wk := wj + 1
  simp only [holds, both_iff, holds_evalEnvF, Function.update_self,
    Function.update_of_ne (show e ≠ wi by omega),
    Function.update_of_ne (show e ≠ wj by omega),
    Function.update_of_ne (show e ≠ wk by omega),
    Function.update_of_ne (show i ≠ wi by omega),
    Function.update_of_ne (show i ≠ wj by omega),
    Function.update_of_ne (show i ≠ wk by omega),
    Function.update_of_ne (show j ≠ wi by omega),
    Function.update_of_ne (show j ≠ wj by omega),
    Function.update_of_ne (show j ≠ wk by omega),
    Function.update_of_ne (show k ≠ wi by omega),
    Function.update_of_ne (show k ≠ wj by omega),
    Function.update_of_ne (show k ≠ wk by omega),
    Function.update_of_ne (show wi ≠ wj by omega),
    Function.update_of_ne (show wi ≠ wk by omega),
    Function.update_of_ne (show wj ≠ wk by omega)]
  simp

/-- Single `S2Formula` expressing `IsTruthTableUpTo (v nVar) (V X)`. -/
def truthTableUpToS2 (nVar X : ℕ) : S2Formula :=
  let c := nVar + 1
  let e := c + 1
  let i := e + 1
  let j := i + 1
  let k := j + 1
  let x := k + 1
  let e' := x + 1
  let clNum := s2AllNat i (s2AllNat j
    (s2Impl (.atom (numeralCodeF c i j))
      (s2Iff (memPairS2 c e X) (.atom (evalEnvF e i j)))))
  let clEq := s2AllNat i (s2AllNat j
    (s2Impl (.atom (equalCodeF c i j))
      (s2Iff (memPairS2 c e X) (.atom (evalEqF e i j)))))
  let clPlus := s2AllNat i (s2AllNat j (s2AllNat k
    (s2Impl (.atom (plusCodeF c i j k))
      (s2Iff (memPairS2 c e X) (.atom (evalPlusF e i j k))))))
  let clTimes := s2AllNat i (s2AllNat j (s2AllNat k
    (s2Impl (.atom (timesCodeF c i j k))
      (s2Iff (memPairS2 c e X) (.atom (evalTimesF e i j k))))))
  let clNeg := s2AllNat i
    (s2Impl (.atom (negCodeF c i))
      (s2Iff (memPairS2 c e X) (.neg (memPairS2 i e X))))
  let clDisj := s2AllNat i (s2AllNat j
    (s2Impl (.atom (disjCodeF c i j))
      (s2Iff (memPairS2 c e X) (.disj (memPairS2 i e X) (memPairS2 j e X)))))
  let clSome := s2AllNat i (s2AllNat j
    (s2Impl (.atom (someNatCodeF c i j))
      (s2Iff (memPairS2 c e X)
        (.someNat x (.someNat e'
          (s2Both (.atom (updateEnvF e i x e')) (memPairS2 j e' X)))))))
  s2AllNat c (s2Impl (.atom (leF c nVar))
    (s2AllNat e
      (s2Both clNum (s2Both clEq (s2Both clPlus (s2Both clTimes
        (s2Both clNeg (s2Both clDisj clSome))))))))

set_option maxHeartbeats 600000 in
theorem holds2_truthTableUpToS2 (nVar X : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    holds2 v V (truthTableUpToS2 nVar X) ↔ IsTruthTableUpTo (v nVar) (V X) := by
  unfold truthTableUpToS2; dsimp only
  set c := nVar + 1
  set e := c + 1
  set i := e + 1
  set j := i + 1
  set k := j + 1
  set x := k + 1
  set e' := x + 1
  simp only [IsTruthTableUpTo,
    holds2_s2AllNat, holds2_s2Impl, holds2_s2Both, holds2_s2Iff,
    holds2_memPairS2, holds2,
    holds_leF, holds_numeralCodeF, holds_equalCodeF, holds_plusCodeF,
    holds_timesCodeF, holds_negCodeF, holds_disjCodeF, holds_someNatCodeF,
    holds_evalEnvF, holds_evalEqF, holds_evalPlusF, holds_evalTimesF,
    holds_updateEnvF, Function.update_self,
    Function.update_of_ne (show nVar ≠ c by omega),
    Function.update_of_ne (show c ≠ e by omega),
    Function.update_of_ne (show c ≠ i by omega),
    Function.update_of_ne (show c ≠ j by omega),
    Function.update_of_ne (show c ≠ k by omega),
    Function.update_of_ne (show e ≠ i by omega),
    Function.update_of_ne (show e ≠ j by omega),
    Function.update_of_ne (show e ≠ k by omega),
    Function.update_of_ne (show e ≠ x by omega),
    Function.update_of_ne (show e ≠ e' by omega),
    Function.update_of_ne (show i ≠ j by omega),
    Function.update_of_ne (show i ≠ k by omega),
    Function.update_of_ne (show i ≠ x by omega),
    Function.update_of_ne (show i ≠ e' by omega),
    Function.update_of_ne (show j ≠ k by omega),
    Function.update_of_ne (show j ≠ x by omega),
    Function.update_of_ne (show j ≠ e' by omega),
    Function.update_of_ne (show x ≠ e' by omega),
    eq_comm]

/-- Uniform `S2Formula` defining `diagonalIndex decodeFormula` with empty parameters. -/
def diagonalFormulaS2 : S2Formula :=
  .neg (.someReal 0
    (s2Both (truthTableUpToS2 0 0)
      (.someNat 1
        (s2Both (.atom (constEnvF 0 1))
          (memPairS2 0 1 0)))))

theorem holds2_diagonalFormulaS2 (n : ℕ) :
    n ∈ diagonalIndex decodeFormula ↔
      holds2 (fun _ => n) (fun _ => ∅) diagonalFormulaS2 := by
  simp only [diagonalIndex, Set.mem_ofPred_eq, diagonalFormulaS2,
    holds2, holds2_s2Both, holds2_truthTableUpToS2, holds2_memPairS2,
    holds_constEnvF, Function.update_self,
    Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide)]
  apply not_congr
  constructor
  · intro hsat
    refine ⟨truthTableUpTo n, truthTableUpTo_mem_Sω1 n,
      truthTableUpTo_isTruthTable n, constEnv n, rfl, ?_⟩
    simp only [truthTableUpTo, Set.mem_ofPred_eq, Nat.unpair_pair, le_rfl, true_and]
    rwa [evalEnv_constEnv]
  · rintro ⟨T, _, hT, _, rfl, hmem⟩
    have hs := (truthTableUpTo_sound n T hT n le_rfl (constEnv n)).mp hmem
    rwa [evalEnv_constEnv] at hs

/-- Unconditional truth-coding witness for the explicit computable bijection `decodeFormula`. -/
theorem codedTruth_decodeFormula : CodedTruth decodeFormula :=
  ⟨diagonalFormulaS2, fun _ => ∅, fun _ => empty_mem_Sω1, holds2_diagonalFormulaS2⟩

/-- Unconditional strict growth at the coded second-order stage `Sω1 ⊂ Sω2`. -/
theorem Sω1_strict_subset_Sω2 : Sω1 ⊂ Sω2 :=
  Sω1_strict_subset_Sω2_of_codedTruth decodeFormula decodeFormula_surjective
    codedTruth_decodeFormula

/-- Unconditional prime-coordinate witness for strict growth at `Sω2`. -/
theorem prime_witness_Sω2 (e : ℕ ≃ Nat.Primes) :
    indexImage e (diagonalIndex decodeFormula) ∈ primeSω2 e ∧
      indexImage e (diagonalIndex decodeFormula) ∉ primeRealSection e :=
  prime_witness_of_codedTruth e decodeFormula decodeFormula_surjective
    codedTruth_decodeFormula

/-- Unconditional strict successor growth for squarefree prime selections. -/
theorem primeSω1_strict_subset_primeSω2 (e : ℕ ≃ Nat.Primes) :
    primeRealSection e ⊂ primeSω2 e :=
  primeSω1_strict_subset_primeSω2_of_codedTruth e decodeFormula
    decodeFormula_surjective codedTruth_decodeFormula

end FVLT.PrimeBoundary.Hierarchy.Constructible.Coding
