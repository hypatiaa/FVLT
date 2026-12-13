import FVLT.OrdinalCodes
namespace FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
open SetFormula
abbrev Env := ℕ → HFCode

abbrev c := ordinalCode

def trans (x : ℕ) := ∀ a b, hfMem a x → hfMem b a → hfMem b x
def ord (x : ℕ) := trans x ∧ ∀ a, hfMem a x → trans a

theorem trans_c (n : ℕ) : trans (c n) := by
  intro a b ha hb
  obtain ⟨i,hi,rfl⟩ := (hfMem_ordinalCode _ _).mp ha
  obtain ⟨j,hj,rfl⟩ := (hfMem_ordinalCode _ _).mp hb
  exact hfMem_ordinalCode_iff.mpr (hj.trans hi)

theorem ord_c (n : ℕ) : ord (c n) := by
  refine ⟨trans_c n, ?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := (hfMem_ordinalCode _ _).mp ha
  exact trans_c i

theorem ord_iff (x : ℕ) : ord x ↔ ∃ n, x = c n := by
  refine ⟨?_, by rintro ⟨n,rfl⟩; exact ord_c n⟩
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    have liftMem (a : ℕ) (ha : hfMem a x) : ∃ k, a = c k :=
      ih a (hfMem_lt ha) ⟨hx.2 a ha,fun b hb => hx.2 b (hx.1 a b ha hb)⟩
    let s := Finset.equivBitIndices x
    by_cases hs : s.Nonempty
    · obtain ⟨n,hn⟩ := liftMem (s.max' hs) (Finset.max'_mem _ _)
      have hn' : hfMem (c n) x := hn ▸ (show hfMem (s.max' hs) x from Finset.max'_mem _ _)
      refine ⟨n+1,hf_ext ?_⟩
      intro a
      constructor
      · intro ha
        have le : a ≤ s.max' hs := Finset.le_max' _ _ ha
        rw [hn] at le
        obtain ⟨i,rfl⟩ := liftMem a ha
        exact hfMem_ordinalCode_iff.mpr (Nat.lt_succ_of_le (ordinalCode_strictMono.le_iff_le.mp le))
      · intro ha
        obtain ⟨i,hi,rfl⟩ := (hfMem_ordinalCode _ _).mp ha
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
        · exact hx.1 _ _ hn' (hfMem_ordinalCode_iff.mpr h)
        · exact h.symm ▸ hn'
    · refine ⟨0,hf_ext ?_⟩
      exact fun a => iff_of_false (fun ha => hs ⟨a,ha⟩) (hfMem_zero _)

def both (p q : SetFormula) := neg (disj (neg p) (neg q))
def impl (p q : SetFormula) := disj (neg p) q
def iffF (p q : SetFormula) := both (impl p q) (impl q p)
def allF (i : ℕ) (p : SetFormula) := neg (SetFormula.some i (neg p))
def inside (i j : ℕ) := mem (.var i) (.var j)
def same (i j : ℕ) := equal (.var i) (.var j)

variable (ρ : Env) (p q : SetFormula) (i j : ℕ)
@[simp] theorem sBoth : sat ρ (both p q) ↔ sat ρ p ∧ sat ρ q := by simp [both,sat]
@[simp] theorem sImpl : sat ρ (impl p q) ↔ (sat ρ p → sat ρ q) := by
  simp only [impl,sat]; exact or_iff_not_imp_left.trans (by simp)
@[simp] theorem sIff : sat ρ (iffF p q) ↔ (sat ρ p ↔ sat ρ q) := by
  simp only [iffF,sBoth,sImpl,iff_iff_implies_and_implies]
@[simp] theorem sAll : sat ρ (allF i p) ↔ ∀ a, sat (Function.update ρ i a) p := by
  simp [allF,sat]
@[simp] theorem sMem : sat ρ (inside i j) ↔ hfMem (ρ i) (ρ j) := Iff.rfl
@[simp] theorem sEq : sat ρ (same i j) ↔ ρ i = ρ j := Iff.rfl

def transF (x : ℕ) :=
  allF (x+1) (allF (x+2) (impl (inside (x+1) x)
    (impl (inside (x+2) (x+1)) (inside (x+2) x))))
def ordF (x : ℕ) := both (transF x) (allF (x+1) (impl (inside (x+1) x) (transF (x+1))))
def zeroF (x : ℕ) := allF (x+1) (neg (inside (x+1) x))
def succF (x y : ℕ) :=
  let z := x+y+1
  allF z (iffF (inside z y) (disj (inside z x) (same z x)))
def successor (x y : ℕ) := ∀ z, hfMem z y ↔ hfMem z x ∨ z = x

@[simp] theorem sTrans : sat ρ (transF i) ↔ trans (ρ i) := by
  simp (disch := omega) only [transF, sAll,sImpl,sMem,Function.update_self,
    Function.update_of_ne,trans]
@[simp] theorem sOrd : sat ρ (ordF i) ↔ ∃ n, ρ i = c n := by
  rw [← ord_iff]
  simp (disch := omega) only [ordF, sBoth,sTrans,sAll,sImpl,sMem,Function.update_self,
    Function.update_of_ne,ord]
@[simp] theorem sZero : sat ρ (zeroF i) ↔ ρ i = 0 := by
  simp (disch := omega) only [zeroF,sAll,sat,sMem,Function.update_self,Function.update_of_ne]
  exact ⟨fun h => hf_ext fun a => iff_of_false (h a) (hfMem_zero a),fun h => h.symm ▸ hfMem_zero⟩
@[simp] theorem sSucc : sat ρ (succF i j) ↔ successor (ρ i) (ρ j) := by
  simp (disch := omega) only [succF,sAll,sIff,sat,sMem,sEq,Function.update_self,
    Function.update_of_ne,successor]

theorem successor_c (n y : ℕ) : successor (c n) y ↔ y = c (n+1) := by
  have h : successor (c n) (c (n+1)) := by
    intro z
    simp only [c,hfMem_ordinalCode]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
      · exact Or.inl ⟨i,h,rfl⟩
      · exact Or.inr (congrArg _ h)
    · rintro (⟨i,hi,rfl⟩|rfl)
      · exact ⟨i,by omega,rfl⟩
      · exact ⟨n,by omega,rfl⟩
  exact ⟨fun e => hf_ext fun z => (e z).trans (h z).symm, fun e => e.symm ▸ h⟩

#print axioms sOrd
#print axioms sSucc
end FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
