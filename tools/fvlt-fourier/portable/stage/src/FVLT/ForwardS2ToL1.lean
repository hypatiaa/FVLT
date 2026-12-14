import FVLT.RawBridge

/-! Forward satisfaction translation `S2Formula → L1Formula`, proving
`Sω2 ⊆ actualSω2` on top of `StageComparison.lean` and `RawBridge.lean`.

Slot allocation inside `L1`:
- Slot `0`: input slot holding `codeHF (ordinalCode n)` at the root, and
  reused as a local bound scratch slot inside `.mem i X` (where every free
  natural/real variable lies in a strictly positive slot).
- Even positive slots `natSlot i = 2 * i + 2`: natural-number variables `i`,
  storing `codeHF (ordinalCode (v i))`.
- Odd positive slots `realSlot X = 2 * X + 1`: second-order real variables `X`,
  storing `V X ∈ Sω1 = L1`.
-/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open Set
open FVLT.PrimeBoundary.Hierarchy.Arith
open FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
open FVLT.PrimeBoundary.Hierarchy.Constructible.Bridge
open scoped Classical

noncomputable section

set_option linter.style.haveILetI false

/-! ### 1. Characterization of HF elements inside `L1` -/

lemma codeHF_injective : Function.Injective codeHF := by
  intro x y h
  apply hf_ext
  intro z
  have hz : z ∈ codeHF x ↔ z ∈ codeHF y := by rw [h]
  exact hz

lemma univ_mem_L1 : (Set.univ : Set ℕ) ∈ L1 := by
  refine ⟨SetFormula.equal (.var 0) (.var 0), fun n => ?_⟩
  simp [SetFormula.sat, SetFormula.evalTerm]

lemma codeHF_eq_of_finite {B : Set ℕ} (h : B.Finite) :
    B = codeHF (pack h.toFinset) := by
  ext y
  simp [codeHF, mem_pack, Set.Finite.mem_toFinset]

lemma isHF_iff (B : Set ℕ) :
    (∃ C, C ∈ L1 ∧ L1mem B C) ↔ ∃ x : ℕ, B = codeHF x := by
  constructor
  · rintro ⟨_, _, hfin, _⟩
    exact ⟨pack hfin.toFinset, codeHF_eq_of_finite hfin⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Set.univ, univ_mem_L1, codeHF_finite x, ?_⟩
    exact Set.mem_univ _

lemma L1mem_codeHF_iff (x : ℕ) (A : Set ℕ) :
    L1mem (codeHF x) A ↔ x ∈ A := by
  constructor
  · rintro ⟨hfin, hp⟩
    rwa [pack_codeHF x hfin] at hp
  · intro hx
    have hfin := codeHF_finite x
    refine ⟨hfin, ?_⟩
    rwa [pack_codeHF x hfin]

/-! ### 2. `L1Formula` combinators and HF predicate -/

def l1And (φ ψ : L1Formula) : L1Formula :=
  .neg (.disj (.neg φ) (.neg ψ))

lemma holdsL1_l1And (W : ℕ → Set ℕ) (φ ψ : L1Formula) :
    holdsL1 W (l1And φ ψ) ↔ holdsL1 W φ ∧ holdsL1 W ψ := by
  simp [l1And, holdsL1]

/-- First-order `L1` predicate asserting that slot `i` holds a hereditarily
finite set (`codeHF x` for some `x : ℕ`). -/
def isHFF (i : ℕ) : L1Formula :=
  .some (i + 1) (.mem i (i + 1))

lemma holdsL1_isHFF (W : ℕ → Set ℕ) (i : ℕ) :
    holdsL1 W (isHFF i) ↔ ∃ x : ℕ, W i = codeHF x := by
  have hne : i ≠ i + 1 := Nat.ne_of_lt (Nat.lt_succ_self i)
  simp only [isHFF, holdsL1, Function.update_of_ne hne, Function.update_self]
  exact isHF_iff (W i)

/-! ### 3. Pure `SetFormula` lifting into `L1Formula` -/

/-- Free variables of a `SetFormula`. -/
def freeVarsHF : SetFormula → Finset ℕ
  | .equal s t => termVars s ∪ termVars t
  | .mem s t => termVars s ∪ termVars t
  | .neg p => freeVarsHF p
  | .disj p q => freeVarsHF p ∪ freeVarsHF q
  | .some i p => (freeVarsHF p).erase i

lemma variableOnly_subT (r : ℕ → ℕ) (t : HTerm) :
    variableOnly (subT r t) = variableOnly t := by
  cases t <;> rfl

lemma pureHF_sub (p : SetFormula) (r : ℕ → ℕ) (k : ℕ) :
    pureHF (sub p r k) = pureHF p := by
  induction p generalizing r k with
  | equal s t => simp [sub, pureHF, variableOnly_subT]
  | mem s t => simp [sub, pureHF, variableOnly_subT]
  | neg p ih => simpa [sub, pureHF] using ih r k
  | disj p q ihp ihq => simp [sub, pureHF, ihp, ihq]
  | some i p ih => simpa [sub, pureHF] using ih _ _

lemma mem_termVars_subT {r : ℕ → ℕ} {t : HTerm} {x : ℕ}
    (hx : x ∈ termVars (subT r t)) : ∃ i ∈ termVars t, r i = x := by
  cases t with
  | var i =>
      simp only [subT, termVars, Finset.mem_singleton] at hx
      exact ⟨i, by simp [termVars], hx.symm⟩
  | const _ =>
      simp [subT, termVars] at hx

lemma mem_freeVarsHF_sub {p : SetFormula} {r : ℕ → ℕ} {k x : ℕ}
    (hk : ∀ i, r i < k) (hx : x ∈ freeVarsHF (sub p r k)) :
    ∃ i ∈ freeVarsHF p, r i = x := by
  induction p generalizing r k with
  | equal s t =>
      simp only [sub, freeVarsHF, Finset.mem_union] at hx ⊢
      rcases hx with hs | ht
      · rcases mem_termVars_subT hs with ⟨i, hi, rfl⟩
        exact ⟨i, Or.inl hi, rfl⟩
      · rcases mem_termVars_subT ht with ⟨i, hi, rfl⟩
        exact ⟨i, Or.inr hi, rfl⟩
  | mem s t =>
      simp only [sub, freeVarsHF, Finset.mem_union] at hx ⊢
      rcases hx with hs | ht
      · rcases mem_termVars_subT hs with ⟨i, hi, rfl⟩
        exact ⟨i, Or.inl hi, rfl⟩
      · rcases mem_termVars_subT ht with ⟨i, hi, rfl⟩
        exact ⟨i, Or.inr hi, rfl⟩
  | neg p ih =>
      exact ih hk hx
  | disj p q ihp ihq =>
      simp only [sub, freeVarsHF, Finset.mem_union] at hx ⊢
      rcases hx with hp | hq
      · rcases ihp hk hp with ⟨i, hi, rfl⟩
        exact ⟨i, Or.inl hi, rfl⟩
      · rcases ihq hk hq with ⟨i, hi, rfl⟩
        exact ⟨i, Or.inr hi, rfl⟩
  | some i p ih =>
      simp only [sub, freeVarsHF, Finset.mem_erase] at hx ⊢
      have hk' : ∀ j, Function.update r i k j < k + 1 := by
        intro j
        by_cases hji : j = i
        · subst j; simp
        · simp [Function.update, hji]
          exact Nat.le_of_lt (hk j)
      rcases ih hk' hx.2 with ⟨j, hj, hjeq⟩
      by_cases hji : j = i
      · subst j
        simp [Function.update] at hjeq
        exact (hx.1 hjeq.symm).elim
      · simp [Function.update, hji] at hjeq
        exact ⟨j, ⟨hji, hj⟩, hjeq⟩

/-- Translate a pure (variable-only) `SetFormula` into `L1Formula` by
relativizing every existential quantifier to `isHFF`. -/
def liftHF : SetFormula → L1Formula
  | .equal (.var i) (.var j) => .eq i j
  | .mem (.var i) (.var j) => .mem i j
  | .equal _ _ => .neg (.eq 0 0)
  | .mem _ _ => .neg (.eq 0 0)
  | .neg p => .neg (liftHF p)
  | .disj p q => .disj (liftHF p) (liftHF q)
  | .some i p => .some i (l1And (isHFF i) (liftHF p))

lemma holdsL1_liftHF (p : SetFormula) (hp : pureHF p = true)
    (v : ℕ → ℕ) (W : ℕ → Set ℕ)
    (hW : ∀ i ∈ freeVarsHF p, W i = codeHF (v i)) :
    holdsL1 W (liftHF p) ↔ SetFormula.sat v p := by
  induction p generalizing v W with
  | equal s t =>
      cases s with
      | const _ => simp [pureHF, variableOnly] at hp
      | var i =>
          cases t with
          | const _ => simp [pureHF, variableOnly] at hp
          | var j =>
              have hi : W i = codeHF (v i) := hW i (by simp [freeVarsHF, termVars])
              have hj : W j = codeHF (v j) := hW j (by simp [freeVarsHF, termVars])
              simp only [liftHF, holdsL1, SetFormula.sat, SetFormula.evalTerm, hi, hj]
              exact codeHF_injective.eq_iff
  | mem s t =>
      cases s with
      | const _ => simp [pureHF, variableOnly] at hp
      | var i =>
          cases t with
          | const _ => simp [pureHF, variableOnly] at hp
          | var j =>
              have hi : W i = codeHF (v i) := hW i (by simp [freeVarsHF, termVars])
              have hj : W j = codeHF (v j) := hW j (by simp [freeVarsHF, termVars])
              simp only [liftHF, holdsL1, SetFormula.sat, SetFormula.evalTerm, hi, hj]
              exact L1mem_codeHF (v i) (v j)
  | neg p ih =>
      exact not_congr (ih hp v W hW)
  | disj p q ihp ihq =>
      simp only [pureHF, Bool.and_eq_true] at hp
      exact or_congr
        (ihp hp.1 v W fun i hi => hW i (by simp [freeVarsHF, hi]))
        (ihq hp.2 v W fun i hi => hW i (by simp [freeVarsHF, hi]))
  | some i p ih =>
      simp only [liftHF, holdsL1, holdsL1_l1And, holdsL1_isHFF,
        Function.update_self, SetFormula.sat]
      constructor
      · rintro ⟨B, _, ⟨x, rfl⟩, hsat⟩
        refine ⟨x, (ih hp (Function.update v i x) (Function.update W i (codeHF x)) ?_).mp hsat⟩
        intro j hj
        by_cases hji : j = i
        · subst j; simp
        · simp [Function.update, hji]
          exact hW j (by simp [freeVarsHF, Finset.mem_erase, hji, hj])
      · rintro ⟨x, hsat⟩
        refine ⟨codeHF x, codeHF_mem_L1 x, ⟨x, rfl⟩, ?_⟩
        refine (ih hp (Function.update v i x) (Function.update W i (codeHF x)) ?_).mpr hsat
        intro j hj
        by_cases hji : j = i
        · subst j; simp
        · simp [Function.update, hji]
          exact hW j (by simp [freeVarsHF, Finset.mem_erase, hji, hj])

/-! ### 4. Purity of `rawF` and lifted `ordL1`, `rawL1` predicates -/

lemma pureHF_duoF (a x y : ℕ) : pureHF (duoF a x y) = true := by rfl
lemma pureHF_pairF (a x y : ℕ) : pureHF (pairF a x y) = true := by rfl
lemma pureHF_edgeF (g i y : ℕ) : pureHF (edgeF g i y) = true := by rfl

lemma pureHF_bit (i j : ℕ) : pureHF (bit i j) = true := by
  unfold bit
  rw [pureHF_sub]
  exact transArith_pure (bitF 0 1)

lemma pureHF_checkF : pureHF checkF = true := by
  simp only [checkF, allF, impl, Discipline.both, iffF, inside, pureHF,
    pureHF_edgeF, domain_pure, pureHF_sub, pureHF_bit, variableOnly, Bool.and_self]

lemma pureHF_rawF : pureHF rawF = true := by
  simp only [rawF, Discipline.both, pureHF, pureHF_checkF, pureHF_edgeF, Bool.and_self]

/-- `L1` formula asserting that slot `i` (already HF) is an ordinal code. -/
def ordL1 (i : ℕ) : L1Formula :=
  liftHF (sub (ordF 0) (fun _ => i) (i + 1))

lemma holdsL1_ordL1 (W : ℕ → Set ℕ) (i x : ℕ) (hi : W i = codeHF x) :
    holdsL1 W (ordL1 i) ↔ ∃ n : ℕ, x = ordinalCode n := by
  have hk : ∀ t : ℕ, i < i + 1 := fun _ => Nat.lt_succ_self i
  have hp : pureHF (sub (ordF 0) (fun _ => i) (i + 1)) = true := by
    rw [pureHF_sub]; exact domain_pure 0
  rw [ordL1, holdsL1_liftHF _ hp (fun _ => x) W]
  · rw [sub_ok _ _ _ _ hk, sOrd]
  · intro m hm
    rcases mem_freeVarsHF_sub hk hm with ⟨_, _, rfl⟩
    exact hi

/-- `L1` formula asserting that `W b = codeHF (ordinalCode x)` when `W a = codeHF x`
(for distinct slots `a ≠ b`). -/
def rawL1 (a b : ℕ) : L1Formula :=
  liftHF (sub rawF (fun t => if t = 0 then a else b) (a + b + 1))

lemma holdsL1_rawL1 (W : ℕ → Set ℕ) (a b x y : ℕ) (hab : a ≠ b)
    (ha : W a = codeHF x) (hb : W b = codeHF y) :
    holdsL1 W (rawL1 a b) ↔ y = ordinalCode x := by
  let r : ℕ → ℕ := fun t => if t = 0 then a else b
  have hk : ∀ t : ℕ, r t < a + b + 1 := by
    intro t; dsimp [r]; split <;> omega
  have hp : pureHF (sub rawF r (a + b + 1)) = true := by
    rw [pureHF_sub]; exact pureHF_rawF
  let v : ℕ → ℕ := fun m => if m = a then x else y
  rw [rawL1, holdsL1_liftHF _ hp v W]
  · rw [sub_ok _ _ _ _ hk, raw_ok]
    have h0 : v (r 0) = x := by simp [r, v]
    have h1 : v (r 1) = y := by simp [r, v, hab.symm]
    rw [h0, h1]
  · intro m hm
    rcases mem_freeVarsHF_sub hk hm with ⟨t, _, rfl⟩
    dsimp [r, v]
    split
    · simpa using ha
    · simp [hab.symm, hb]

/-! ### 5. Disjoint slot allocation and arithmetic translation `Formula → L1Formula` -/

/-- Slot for natural-number variable `i` (`2 * i + 2`, even and `≥ 2`). -/
def natSlot (i : ℕ) : ℕ := 2 * i + 2

/-- Slot for second-order real variable `X` (`2 * X + 1`, odd and `≥ 1`). -/
def realSlot (X : ℕ) : ℕ := 2 * X + 1

lemma natSlot_ne_zero (i : ℕ) : natSlot i ≠ 0 := by
  simp [natSlot]

lemma realSlot_ne_zero (X : ℕ) : realSlot X ≠ 0 := by
  simp [realSlot]

lemma natSlot_ne_realSlot (i X : ℕ) : natSlot i ≠ realSlot X := by
  simp only [natSlot, realSlot]; omega

lemma natSlot_injective : Function.Injective natSlot := by
  intro i j h; simp only [natSlot] at h; omega

lemma realSlot_injective : Function.Injective realSlot := by
  intro X Y h; simp only [realSlot] at h; omega

lemma natSlot_decode (i : ℕ) : (natSlot i - 2) / 2 = i := by
  simp only [natSlot]; omega

/-- Translate a first-order arithmetic formula into `L1Formula` on `natSlot`s,
where `natSlot i` holds `codeHF (ordinalCode (v i))`. -/
def transArithL1 : Formula → L1Formula
  | .numeral i n =>
      liftHF (sub (numF 0 n) (fun _ => natSlot i) (natSlot i + 1))
  | .equal i j =>
      .eq (natSlot i) (natSlot j)
  | .plus i j k =>
      liftHF (sub (addF 0 1 2)
        (fun t => if t = 0 then natSlot i else if t = 1 then natSlot j else natSlot k)
        (natSlot i + natSlot j + natSlot k + 1))
  | .times i j k =>
      liftHF (sub (mulF 0 1 2)
        (fun t => if t = 0 then natSlot i else if t = 1 then natSlot j else natSlot k)
        (natSlot i + natSlot j + natSlot k + 1))
  | .neg a => .neg (transArithL1 a)
  | .disj a b => .disj (transArithL1 a) (transArithL1 b)
  | .someNat i a =>
      .some (natSlot i) (l1And (isHFF (natSlot i))
        (l1And (ordL1 (natSlot i)) (transArithL1 a)))

lemma holdsL1_transArithL1 (a : Formula) (v : ℕ → ℕ) (W : ℕ → Set ℕ)
    (hnat : ∀ i ∈ freeVars a, W (natSlot i) = codeHF (ordinalCode (v i))) :
    holdsL1 W (transArithL1 a) ↔ holds a v := by
  induction a generalizing v W with
  | numeral i n =>
      have hk : ∀ _ : ℕ, natSlot i < natSlot i + 1 := fun _ => Nat.lt_succ_self _
      have hp : pureHF (sub (numF 0 n) (fun _ => natSlot i) (natSlot i + 1)) = true := by
        rw [pureHF_sub]; exact num_pure 0 n
      have hi : W (natSlot i) = codeHF (ordinalCode (v i)) :=
        hnat i (by simp [freeVars])
      rw [transArithL1, holdsL1_liftHF _ hp (fun _ => ordinalCode (v i)) W]
      · rw [sub_ok _ _ _ _ hk, num_iff]
        exact ordinalCode_injective.eq_iff
      · intro m hm
        rcases mem_freeVarsHF_sub hk hm with ⟨_, _, rfl⟩
        exact hi
  | equal i j =>
      have hi : W (natSlot i) = codeHF (ordinalCode (v i)) :=
        hnat i (by simp [freeVars])
      have hj : W (natSlot j) = codeHF (ordinalCode (v j)) :=
        hnat j (by simp [freeVars])
      simp only [transArithL1, holdsL1, holds, hi, hj]
      exact codeHF_injective.eq_iff.trans ordinalCode_injective.eq_iff
  | plus i j k =>
      let r : ℕ → ℕ := fun t =>
        if t = 0 then natSlot i else if t = 1 then natSlot j else natSlot k
      let bound : ℕ := natSlot i + natSlot j + natSlot k + 1
      have hk : ∀ t : ℕ, r t < bound := by
        intro t; dsimp [r, bound]; split <;> [omega; split <;> omega]
      have hp : pureHF (sub (addF 0 1 2) r bound) = true := by
        rw [pureHF_sub]; exact add_pure 0 1 2
      let ρ : ℕ → ℕ := fun m => ordinalCode (v ((m - 2) / 2))
      rw [transArithL1, holdsL1_liftHF _ hp ρ W]
      · rw [sub_ok _ _ _ _ hk]
        have h0 : ρ (r 0) = c (v i) := by simp [r, ρ, natSlot_decode, c]
        have h1 : ρ (r 1) = c (v j) := by simp [r, ρ, natSlot_decode, c]
        have h2 : ρ (r 2) = c (v k) := by simp [r, ρ, natSlot_decode, c]
        rw [add_iff (fun t => ρ (r t)) 0 1 2 (v i) (v j) h0 h1, h2]
        exact ordinalCode_injective.eq_iff.trans eq_comm
      · intro m hm
        rcases mem_freeVarsHF_sub hk hm with ⟨t, _, rfl⟩
        dsimp [r, ρ]
        split
        · rw [natSlot_decode]; exact hnat i (by simp [freeVars])
        · split
          · rw [natSlot_decode]; exact hnat j (by simp [freeVars])
          · rw [natSlot_decode]; exact hnat k (by simp [freeVars])
  | times i j k =>
      let r : ℕ → ℕ := fun t =>
        if t = 0 then natSlot i else if t = 1 then natSlot j else natSlot k
      let bound : ℕ := natSlot i + natSlot j + natSlot k + 1
      have hk : ∀ t : ℕ, r t < bound := by
        intro t; dsimp [r, bound]; split <;> [omega; split <;> omega]
      have hp : pureHF (sub (mulF 0 1 2) r bound) = true := by
        rw [pureHF_sub]; exact mul_pure 0 1 2
      let ρ : ℕ → ℕ := fun m => ordinalCode (v ((m - 2) / 2))
      rw [transArithL1, holdsL1_liftHF _ hp ρ W]
      · rw [sub_ok _ _ _ _ hk]
        have h0 : ρ (r 0) = c (v i) := by simp [r, ρ, natSlot_decode, c]
        have h1 : ρ (r 1) = c (v j) := by simp [r, ρ, natSlot_decode, c]
        have h2 : ρ (r 2) = c (v k) := by simp [r, ρ, natSlot_decode, c]
        rw [mul_iff (fun t => ρ (r t)) 0 1 2 (v i) (v j) h0 h1, h2]
        exact ordinalCode_injective.eq_iff.trans eq_comm
      · intro m hm
        rcases mem_freeVarsHF_sub hk hm with ⟨t, _, rfl⟩
        dsimp [r, ρ]
        split
        · rw [natSlot_decode]; exact hnat i (by simp [freeVars])
        · split
          · rw [natSlot_decode]; exact hnat j (by simp [freeVars])
          · rw [natSlot_decode]; exact hnat k (by simp [freeVars])
  | neg a ih =>
      exact not_congr (ih v W hnat)
  | disj a b iha ihb =>
      exact or_congr
        (iha v W fun i hi => hnat i (by simp [freeVars, hi]))
        (ihb v W fun i hi => hnat i (by simp [freeVars, hi]))
  | someNat i a ih =>
      simp only [transArithL1, holdsL1, holdsL1_l1And, holdsL1_isHFF,
        Function.update_self, holds]
      constructor
      · rintro ⟨B, _, ⟨x, rfl⟩, hord, hbody⟩
        obtain ⟨n, rfl⟩ :=
          (holdsL1_ordL1 (Function.update W (natSlot i) (codeHF x)) (natSlot i) x
            (Function.update_self _ _ _)).mp hord
        refine ⟨n, (ih (Function.update v i n)
          (Function.update W (natSlot i) (codeHF (ordinalCode n))) ?_).mp hbody⟩
        intro j hj
        by_cases hji : j = i
        · subst j; simp
        · have hne : natSlot j ≠ natSlot i := fun e => hji (natSlot_injective e)
          simp [Function.update, hji, hne]
          exact hnat j (by simp [freeVars, Finset.mem_erase, hji, hj])
      · rintro ⟨n, hbody⟩
        refine ⟨codeHF (ordinalCode n), codeHF_mem_L1 _, ⟨ordinalCode n, rfl⟩, ?_, ?_⟩
        · exact (holdsL1_ordL1 _ (natSlot i) (ordinalCode n)
            (Function.update_self _ _ _)).mpr ⟨n, rfl⟩
        · refine (ih (Function.update v i n)
            (Function.update W (natSlot i) (codeHF (ordinalCode n))) ?_).mpr hbody
          intro j hj
          by_cases hji : j = i
          · subst j; simp
          · have hne : natSlot j ≠ natSlot i := fun e => hji (natSlot_injective e)
            simp [Function.update, hji, hne]
            exact hnat j (by simp [freeVars, Finset.mem_erase, hji, hj])

/-! ### 6. Full forward translation `S2Formula → L1Formula` -/

/-- Free natural-number variables of an `S2Formula`. -/
def freeNatVars : S2Formula → Finset ℕ
  | .atom a => freeVars a
  | .mem i _ => {i}
  | .neg φ => freeNatVars φ
  | .disj φ ψ => freeNatVars φ ∪ freeNatVars ψ
  | .someNat i φ => (freeNatVars φ).erase i
  | .someReal _ φ => freeNatVars φ

/-- Translate an `S2Formula` into `L1Formula`.
- Natural variables `i` live at `natSlot i` as `codeHF (ordinalCode (v i))`.
- Real variables `X` live at `realSlot X` as `V X ∈ L1`.
- `.mem i X` binds slot `0` locally to the raw HF code `codeHF (v i)` via
  `rawL1 0 (natSlot i)`, then checks `.mem 0 (realSlot X)`. -/
def transS2 : S2Formula → L1Formula
  | .atom a => transArithL1 a
  | .mem i X =>
      .some 0 (l1And (isHFF 0) (l1And (rawL1 0 (natSlot i)) (.mem 0 (realSlot X))))
  | .neg φ => .neg (transS2 φ)
  | .disj φ ψ => .disj (transS2 φ) (transS2 ψ)
  | .someNat i φ =>
      .some (natSlot i) (l1And (isHFF (natSlot i))
        (l1And (ordL1 (natSlot i)) (transS2 φ)))
  | .someReal X φ =>
      .some (realSlot X) (transS2 φ)

theorem holdsL1_transS2 (φ : S2Formula) (v : ℕ → ℕ) (V W : ℕ → Set ℕ)
    (hnat : ∀ i ∈ freeNatVars φ, W (natSlot i) = codeHF (ordinalCode (v i)))
    (hreal : ∀ X, W (realSlot X) = V X) :
    holdsL1 W (transS2 φ) ↔ holds2 v V φ := by
  induction φ generalizing v V W with
  | atom a =>
      exact holdsL1_transArithL1 a v W hnat
  | mem i X =>
      have hi : W (natSlot i) = codeHF (ordinalCode (v i)) :=
        hnat i (by simp [freeNatVars])
      have hX : W (realSlot X) = V X := hreal X
      have h0n : (0 : ℕ) ≠ natSlot i := (natSlot_ne_zero i).symm
      have h0r : (0 : ℕ) ≠ realSlot X := (realSlot_ne_zero X).symm
      simp only [transS2, holdsL1, holdsL1_l1And, holdsL1_isHFF,
        Function.update_self, Function.update_of_ne h0r.symm, hX, holds2]
      constructor
      · rintro ⟨B, _, ⟨x, rfl⟩, hraw, hmem⟩
        have hord : ordinalCode (v i) = ordinalCode x :=
          (holdsL1_rawL1 (Function.update W 0 (codeHF x)) 0 (natSlot i)
            x (ordinalCode (v i)) h0n
            (Function.update_self _ _ _)
            (by rw [Function.update_of_ne h0n.symm, hi])).mp hraw
        have hxv : x = v i := (ordinalCode_injective hord).symm
        subst hxv
        exact (L1mem_codeHF_iff (v i) (V X)).mp hmem
      · intro hmem
        refine ⟨codeHF (v i), codeHF_mem_L1 _, ⟨v i, rfl⟩, ?_, ?_⟩
        · exact (holdsL1_rawL1 (Function.update W 0 (codeHF (v i))) 0 (natSlot i)
            (v i) (ordinalCode (v i)) h0n
            (Function.update_self _ _ _)
            (by rw [Function.update_of_ne h0n.symm, hi])).mpr rfl
        · exact (L1mem_codeHF_iff (v i) (V X)).mpr hmem
  | neg φ ih =>
      exact not_congr (ih v V W hnat hreal)
  | disj φ ψ ihφ ihψ =>
      exact or_congr
        (ihφ v V W (fun i hi => hnat i (by simp [freeNatVars, hi])) hreal)
        (ihψ v V W (fun i hi => hnat i (by simp [freeNatVars, hi])) hreal)
  | someNat i φ ih =>
      simp only [transS2, holdsL1, holdsL1_l1And, holdsL1_isHFF,
        Function.update_self, holds2]
      constructor
      · rintro ⟨B, _, ⟨x, rfl⟩, hord, hbody⟩
        obtain ⟨n, rfl⟩ :=
          (holdsL1_ordL1 (Function.update W (natSlot i) (codeHF x)) (natSlot i) x
            (Function.update_self _ _ _)).mp hord
        refine ⟨n, (ih (Function.update v i n) V
          (Function.update W (natSlot i) (codeHF (ordinalCode n))) ?_ ?_).mp hbody⟩
        · intro j hj
          by_cases hji : j = i
          · subst j; simp
          · have hne : natSlot j ≠ natSlot i := fun e => hji (natSlot_injective e)
            simp [Function.update, hji, hne]
            exact hnat j (by simp [freeNatVars, Finset.mem_erase, hji, hj])
        · intro X
          rw [Function.update_of_ne (natSlot_ne_realSlot i X).symm]
          exact hreal X
      · rintro ⟨n, hbody⟩
        refine ⟨codeHF (ordinalCode n), codeHF_mem_L1 _, ⟨ordinalCode n, rfl⟩, ?_, ?_⟩
        · exact (holdsL1_ordL1 _ (natSlot i) (ordinalCode n)
            (Function.update_self _ _ _)).mpr ⟨n, rfl⟩
        · refine (ih (Function.update v i n) V
            (Function.update W (natSlot i) (codeHF (ordinalCode n))) ?_ ?_).mpr hbody
          · intro j hj
            by_cases hji : j = i
            · subst j; simp
            · have hne : natSlot j ≠ natSlot i := fun e => hji (natSlot_injective e)
              simp [Function.update, hji, hne]
              exact hnat j (by simp [freeNatVars, Finset.mem_erase, hji, hj])
          · intro X
            rw [Function.update_of_ne (natSlot_ne_realSlot i X).symm]
            exact hreal X
  | someReal X φ ih =>
      simp only [transS2, holdsL1, holds2, Bridge.domains]
      refine exists_congr fun A => and_congr_right fun _ => ?_
      refine ih v (Function.update V X A) (Function.update W (realSlot X) A) ?_ ?_
      · intro i hi
        rw [Function.update_of_ne (natSlot_ne_realSlot i X)]
        exact hnat i hi
      · intro Y
        by_cases hYX : Y = X
        · subst Y; simp
        · have hne : realSlot Y ≠ realSlot X := fun e => hYX (realSlot_injective e)
          simp [Function.update, hYX, hne, hreal Y]

/-! ### 7. Root input binding and `Sω2 ⊆ actualSω2` -/

/-- Bind `natSlot i` for every `i ∈ l` to the input value in slot `0`. -/
def bindNatSlots : List ℕ → L1Formula → L1Formula
  | [], ψ => ψ
  | i :: is, ψ =>
      .some (natSlot i) (l1And (.eq (natSlot i) 0) (bindNatSlots is ψ))

/-- The valuation produced by `bindNatSlots`. -/
def bindNatVals : List ℕ → (ℕ → Set ℕ) → (ℕ → Set ℕ)
  | [], W => W
  | i :: is, W => bindNatVals is (Function.update W (natSlot i) (W 0))

lemma holdsL1_bindNatSlots (l : List ℕ) (ψ : L1Formula) (W : ℕ → Set ℕ)
    (h0 : W 0 ∈ L1) :
    holdsL1 W (bindNatSlots l ψ) ↔ holdsL1 (bindNatVals l W) ψ := by
  induction l generalizing W with
  | nil => rfl
  | cons i is ih =>
      have hne : (0 : ℕ) ≠ natSlot i := (natSlot_ne_zero i).symm
      simp only [bindNatSlots, holdsL1, holdsL1_l1And, Function.update_self,
        Function.update_of_ne hne, bindNatVals]
      constructor
      · rintro ⟨B, _, rfl, hbody⟩
        have h0' : Function.update W (natSlot i) (W 0) 0 ∈ L1 := by
          simpa [Function.update_of_ne hne] using h0
        exact (ih (Function.update W (natSlot i) (W 0)) h0').mp hbody
      · intro hbody
        have h0' : Function.update W (natSlot i) (W 0) 0 ∈ L1 := by
          simpa [Function.update_of_ne hne] using h0
        exact ⟨W 0, h0, rfl, (ih (Function.update W (natSlot i) (W 0)) h0').mpr hbody⟩

lemma bindNatVals_realSlot (l : List ℕ) (W : ℕ → Set ℕ) (X : ℕ) :
    bindNatVals l W (realSlot X) = W (realSlot X) := by
  induction l generalizing W with
  | nil => rfl
  | cons i is ih =>
      simp only [bindNatVals, ih, Function.update_of_ne (natSlot_ne_realSlot i X).symm]

lemma bindNatVals_natSlot_not_mem (l : List ℕ) (W : ℕ → Set ℕ) {i : ℕ}
    (hi : i ∉ l) : bindNatVals l W (natSlot i) = W (natSlot i) := by
  induction l generalizing W with
  | nil => rfl
  | cons j js ih =>
      have hij : i ≠ j := fun e => hi (by simp [e])
      have hijs : i ∉ js := fun h => hi (by simp [h])
      have hne : natSlot i ≠ natSlot j := fun e => hij (natSlot_injective e)
      simp only [bindNatVals, ih _ hijs, Function.update_of_ne hne]

lemma bindNatVals_natSlot_mem (l : List ℕ) (W : ℕ → Set ℕ) {i : ℕ}
    (hi : i ∈ l) : bindNatVals l W (natSlot i) = W 0 := by
  induction l generalizing W with
  | nil => simp at hi
  | cons j js ih =>
      by_cases hijs : i ∈ js
      · simp only [bindNatVals]
        rw [ih _ hijs, Function.update_of_ne (natSlot_ne_zero j).symm]
      · simp only [List.mem_cons] at hi
        rcases hi with rfl | h
        · simp only [bindNatVals]
          rw [bindNatVals_natSlot_not_mem js _ hijs, Function.update_self]
        · exact (hijs h).elim

/-- The forward stage inclusion: every set in the coded two-sorted successor
stage `Sω2` belongs to the actual constructible real section `actualSω2`. -/
theorem Sω2_subset_actualSω2 : Sω2 ⊆ actualSω2 := by
  rintro B ⟨φ, V, hV, hB⟩
  let ψ : L1Formula := bindNatSlots (freeNatVars φ).toList (transS2 φ)
  let W : ℕ → Set ℕ := fun k => if k % 2 = 1 then V (k / 2) else codeHF 0
  refine ⟨ψ, W, ?_, fun n => ?_⟩
  · intro k
    dsimp [W]
    split
    · rw [← Bridge.domains]
      exact hV (k / 2)
    · exact codeHF_mem_L1 0
  · rw [hB n]
    let Wn : ℕ → Set ℕ := Function.update W 0 (codeHF (ordinalCode n))
    have h0 : Wn 0 ∈ L1 := by
      simp only [Wn, Function.update_self]
      exact codeHF_mem_L1 (ordinalCode n)
    change holds2 (fun _ => n) V φ ↔ holdsL1 Wn ψ
    rw [holdsL1_bindNatSlots (freeNatVars φ).toList (transS2 φ) Wn h0]
    symm
    refine holdsL1_transS2 φ (fun _ => n) V (bindNatVals (freeNatVars φ).toList Wn) ?_ ?_
    · intro i hi
      have hil : i ∈ (freeNatVars φ).toList := Finset.mem_toList.mpr hi
      rw [bindNatVals_natSlot_mem _ _ hil]
      simp [Wn]
    · intro X
      rw [bindNatVals_realSlot]
      have hne : realSlot X ≠ 0 := realSlot_ne_zero X
      dsimp only [Wn]
      rw [Function.update_of_ne hne]
      simp only [W, realSlot]
      have hmod : (2 * X + 1) % 2 = 1 := by omega
      have hdiv : (2 * X + 1) / 2 = X := by omega
      simp [hmod, hdiv]


end
end FVLT.PrimeBoundary.Hierarchy.Constructible
