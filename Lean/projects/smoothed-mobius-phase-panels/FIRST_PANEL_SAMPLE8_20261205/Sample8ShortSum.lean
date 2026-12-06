module

public import FirstSampleGridExp
public meta import FirstSampleGridExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Paired short-sum block certificates for the rational sample-8 anchor. -/

@[expose] public section

open Lean Elab Term Meta BSN Enclosure
open scoped BigOperators

namespace FVLT.PhaseAwarePanels.FirstPanel.Sample8ShortSum

open FirstSample Complex

def sigmaNumerator : ℕ := 996885007970071194189963489227714994920101432840
def heightNumerator : ℕ := 3000175332798515898093313296176029020616639171213691073677964
def denominator : ℕ := 10^48

noncomputable def sigma : ℝ := sfrac false sigmaNumerator denominator
noncomputable def height : ℝ := sfrac false heightNumerator denominator
noncomputable def ordinate (reflected : Bool) : ℂ :=
  ⟨if reflected then 1 - sigma else sigma, height⟩

noncomputable def logN (n : ℕ) : ℝ := Real.log (sfrac false n 1)
noncomputable def amplitude (n : ℕ) : ℝ := Real.exp ((sfrac false 1 1 - sigma) * logN n)
noncomputable def phase (n : ℕ) : ℝ := height * logN n

noncomputable def component (reflected imag : Bool) (n : ℕ) : ℝ :=
  (if reflected then (amplitude n)⁻¹ else amplitude n * (sfrac false n 1)⁻¹) *
    (if imag then -Real.sin (phase n) else Real.cos (phase n))

theorem component_eq_power (n : ℕ) (hn : 1 ≤ n) (r i : Bool) :
    component r i n =
      if i then ((n : ℂ)^(-ordinate r)).im else ((n : ℂ)^(-ordinate r)).re := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnR.ne'
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log hnR.le).symm
  have harg : Real.log (n : ℝ) * (-height) = -phase n := by
    simp [phase, logN, sfrac_false_div]
    ring
  have hparts (x : ℝ) :
      ((n : ℂ)^(-(⟨x, height⟩ : ℂ))).re = Real.exp (Real.log n * -x) * Real.cos (phase n) ∧
      ((n : ℂ)^(-(⟨x, height⟩ : ℂ))).im = Real.exp (Real.log n * -x) * (-Real.sin (phase n)) := by
    simp only [Complex.cpow_def_of_ne_zero hnC, hlog, Complex.exp_re, Complex.exp_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, zero_mul, sub_zero, add_zero, harg, Real.cos_neg, Real.sin_neg]
    exact ⟨trivial, trivial⟩
  have hD : amplitude n * (sfrac false n 1)⁻¹ = Real.exp (Real.log n * -sigma) := by
    simp only [amplitude, logN, sfrac_false_div, Nat.cast_one, div_one]
    rw [show (Real.log (n : ℝ) * -sigma) = (1 - sigma) * Real.log n - Real.log n by ring,
      Real.exp_sub, Real.exp_log hnR, div_eq_mul_inv]
  have hR : (amplitude n)⁻¹ = Real.exp (Real.log n * -(1 - sigma)) := by
    rw [amplitude, ← Real.exp_neg]
    simp only [logN, sfrac_false_div, Nat.cast_one, div_one]
    congr 1
    ring
  cases r <;> cases i
  · simpa [component, ordinate, hD] using (hparts sigma).1.symm
  · simpa [component, ordinate, hD] using (hparts sigma).2.symm
  · simpa [component, ordinate, hR] using (hparts (1 - sigma)).1.symm
  · simpa [component, ordinate, hR] using (hparts (1 - sigma)).2.symm

private meta def componentsNear (n D : ℕ) : MetaM (Array RNear) := do
  let s ← BSN.evalNat (mkConst ``sigmaNumerator)
  let t ← BSN.evalNat (mkConst ``heightNumerator)
  let q ← BSN.evalNat (mkConst ``denominator)
  let logD := D * 10^15
  let ln ← mkLogNearOf n 1 logD logD
  let arg ← mulNear (← mkConstNear t q) ln
  let c ← mkCosImageNear arg D
  let ms ← negNear (← mkSinImageNear arg D)
  let b ← subNear (← mkConstNear 1 1) (← mkConstNear s q)
  let a ← mkGridExpImageNear (← mulNear b ln) (D * 8)
  let direct ← mulNear a (← mkInvImageNear (← mkConstNear n 1) (D * 8))
  let reflected ← mkInvImageNear a (D * 8)
  return #[← mulNear direct c, ← mulNear direct ms,
    ← mulNear reflected c, ← mulNear reflected ms]

/-- Build a shared four-component enclosure over one contiguous interval. -/
elab "sample8ShortSumNear% " lo:num hi:num prec:num : term => do
  let (a, b, D) := (lo.getNat, hi.getNat, prec.getNat)
  unless 1 ≤ a && a < b && 1 ≤ D do throwError "invalid sample-8 short-sum block"
  let mut vals : Array (Array RNear) := #[]
  for n in [a:b] do
    vals := vals.push (← componentsNear n D)
  let mut proofs : Array Expr := #[]
  for k in [0:4] do
    let f := mkApp2 (mkConst ``component) (toExpr (decide (2 ≤ k))) (toExpr (decide (k % 2 = 1)))
    let result ← mkFinsetIcoSumNear (fun n => do
      let some value := vals[n-a]? | throwError "missing block row"
      let some v := value[k]? | throwError "missing block component"
      pure v) f a b
    proofs := proofs.push result.proof
  let last ← mkAppM ``And.intro #[proofs[2]!, proofs[3]!]
  let rest ← mkAppM ``And.intro #[proofs[1]!, last]
  mkAppM ``And.intro #[proofs[0]!, rest]

noncomputable def sumComplex (r : Bool) : ℂ :=
  ∑ n ∈ Finset.Icc (1 : ℕ) 691008, (n : ℂ)^(-ordinate r)

noncomputable def directSumCenter : ℂ := ⟨538870319028965624 / 10^18, 159755942984303952 / 10^18⟩
noncomputable def reflectedSumCenter : ℂ := ⟨-399442115020845413673 / 10^18, 178618321593329026018 / 10^18⟩

def directDisk : Prop := ‖sumComplex false - directSumCenter‖ ≤ (1 / 10^13 : ℝ)
def reflectedDisk : Prop := ‖sumComplex true - reflectedSumCenter‖ ≤ (1 / 10^13 : ℝ)

private meta def componentExpr (k : ℕ) : Expr :=
  mkApp2 (mkConst ``component) (toExpr (decide (2 ≤ k))) (toExpr (decide (k % 2 = 1)))

private meta def pairProofs (proofs : Array Expr) : MetaM Expr := do
  let last ← mkAppM ``And.intro #[proofs[2]!, proofs[3]!]
  let rest ← mkAppM ``And.intro #[proofs[1]!, last]
  mkAppM ``And.intro #[proofs[0]!, rest]

private meta def unpackNear (proof : Expr) : MetaM RNear := do
  let ty ← instantiateMVars (← inferType proof)
  let_expr Enclosure.Real.IsNear x neg cn cd rn rd := ty
    | throwError "expected a paired short-sum enclosure, got {ty}"
  let neg ← whnf neg
  return {
    proof := proof
    x := x
    neg := neg.isConstOf ``Bool.true
    cn := ← BSN.evalNat cn
    cd := ← BSN.evalNat cd
    rn := ← BSN.evalNat rn
    rd := ← BSN.evalNat rd }

private meta def unpackPair (proof : Expr) : MetaM (Array RNear) := do
  let mut tail := proof
  let mut vals := #[]
  for _ in [0:3] do
    vals := vals.push (← unpackNear (← mkAppM ``And.left #[tail]))
    tail ← mkAppM ``And.right #[tail]
  return vals.push (← unpackNear tail)

/-- Merge two adjacent paired rectangles without re-evaluating their terms. -/
elab "joinSample8ShortSumNear% " lo:num mid:num hi:num lhs:ident rhs:ident : term => do
  let (a, m, b) := (lo.getNat, mid.getNat, hi.getNat)
  unless a < m && m < b do throwError "invalid paired sum partition"
  let lv ← unpackPair (← elabTerm lhs none)
  let rv ← unpackPair (← elabTerm rhs none)
  let mut proofs : Array Expr := #[]
  for k in [0:4] do
    let some l := lv[k]? | throwError "missing left component {k}"
    let some r := rv[k]? | throwError "missing right component {k}"
    let f := componentExpr k
    let eqProof := mkAppN (mkConst ``Enclosure.sum_Ico_consec_real)
      #[f, natLitShared a, natLitShared m, natLitShared b, BSN.reflBoolTrue, BSN.reflBoolTrue]
    let result ← ofEqNear (mkFinsetIcoSumE f a b) eqProof (← addNear l r)
    proofs := proofs.push result.proof
  pairProofs proofs

private theorem component_full (r i : Bool) :
    (∑ n ∈ Finset.Ico 1 691009, component r i n) =
      if i then (sumComplex r).im
      else (sumComplex r).re := by
  have hi : Finset.Ico 1 691009 = Finset.Icc 1 691008 := by
    rw [show (691009 : ℕ) = 691008 + 1 by norm_num, Finset.Ico_add_one_right_eq_Icc]
  rw [hi, sumComplex]
  cases i
  · rw [ite_eq_right (by decide : ¬ false = true), Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [component_eq_power n (Finset.mem_Icc.mp hn).1 r false, ite_eq_right (by decide : ¬ false = true)]
  · rw [ite_eq_left rfl, Complex.im_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [component_eq_power n (Finset.mem_Icc.mp hn).1 r true, ite_eq_left rfl]

/-- Two complex disk bounds from four component estimates at the full cutoff. -/
theorem disks_of_components
    (h0 : |(∑ n ∈ Finset.Ico 1 691009, component false false n) - 538870319028965624 / 10^18| ≤ 1 / 20000000000000)
    (h1 : |(∑ n ∈ Finset.Ico 1 691009, component false true n) - 159755942984303952 / 10^18| ≤ 1 / 20000000000000)
    (h2 : |(∑ n ∈ Finset.Ico 1 691009, component true false n) - -399442115020845413673 / 10^18| ≤ 1 / 20000000000000)
    (h3 : |(∑ n ∈ Finset.Ico 1 691009, component true true n) - 178618321593329026018 / 10^18| ≤ 1 / 20000000000000) :
    directDisk ∧ reflectedDisk := by
  rw [component_full] at h0 h1 h2 h3
  simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1 h2 h3
  constructor
  · unfold directDisk
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (by simp only [Complex.sub_re, Complex.sub_im]; norm_num [directSumCenter] at *; linarith)
  · unfold reflectedDisk
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (by simp only [Complex.sub_re, Complex.sub_im]; norm_num [reflectedSumCenter] at *; linarith)

elab "sample8_short_sum_theorem " name:ident " := " body:term : command =>
  Lean.Elab.Command.liftTermElabM do
    let value ← instantiateMVars (← elabTermAndSynthesize body none)
    let type ← instantiateMVars (← inferType value)
    let name := (← getCurrNamespace) ++ name.getId
    Lean.addDecl (.thmDecl { name := name, levelParams := [], type := type, value := value })

end FVLT.PhaseAwarePanels.FirstPanel.Sample8ShortSum
