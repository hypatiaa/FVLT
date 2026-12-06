import PanelGridMoments

/-! Proof-producing real enclosures for the fixed-center grid moments. -/

open Lean Elab Term Meta BSN Enclosure

namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid

open Complex PanelContour FirstSample

noncomputable section

def momentCenter : ℂ := ⟨sfrac false 1 2, sfrac false 12000701331193 4⟩

theorem crossing_as_sfrac : crossing = sfrac false 1382017 2 := by
  norm_num [crossing, sfrac]

theorem gridMomentRange_re (t σ : ℝ) (k a b : ℕ) :
    (gridMomentRange t σ k a b).re = ∑ i ∈ Finset.Ico a b, (gridMomentTerm t σ k i).re :=
  map_sum Complex.reCLM _ _

theorem gridMomentRange_im (t σ : ℝ) (k a b : ℕ) :
    (gridMomentRange t σ k a b).im = ∑ i ∈ Finset.Ico a b, (gridMomentTerm t σ k i).im :=
  map_sum Complex.imCLM _ _

theorem gridMomentRange_join {t σ : ℝ} {k a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    {p q : ℂ} {ε δ : ℝ}
    (hp : ‖gridMomentRange t σ k a b - p‖ ≤ ε)
    (hq : ‖gridMomentRange t σ k b c - q‖ ≤ δ) :
    ‖gridMomentRange t σ k a c - (p + q)‖ ≤ ε + δ := by
  have h := Finset.sum_Ico_consecutive (gridMomentTerm t σ k) hab hbc
  change gridMomentRange t σ k a b + gridMomentRange t σ k b c = gridMomentRange t σ k a c at h
  rw [← h, show gridMomentRange t σ k a b + gridMomentRange t σ k b c - (p+q) =
    (gridMomentRange t σ k a b-p)+(gridMomentRange t σ k b c-q) by ring]
  exact (norm_add_le _ _).trans (add_le_add hp hq)

structure GridNear where
  value : Expr
  re : RNear
  im : RNear

meta def nearbyOfParts (re im : RNear) : MetaM GridNear := do
  let value := mkApp2 (Lean.mkConst ``Complex.mk) re.x im.x
  let re ← ofEqNear (mkApp (Lean.mkConst ``Complex.re) value) (← mkEqRefl re.x) re
  let im ← ofEqNear (mkApp (Lean.mkConst ``Complex.im) value) (← mkEqRefl im.x) im
  return { value, re, im }

meta def nearbyOfEq (value eq : Expr) (h : GridNear) : MetaM GridNear := do
  let ofPart (name : Name) (r : RNear) : MetaM RNear := do
    let f := Lean.mkConst name
    ofEqNear (mkApp f value) (← mkAppM ``congrArg #[f, eq]) r
  return { value, re := ← ofPart ``Complex.re h.re, im := ← ofPart ``Complex.im h.im }

meta def nearbyMul (u v : GridNear) : MetaM GridNear := do
  let value ← mkAppM ``HMul.hMul #[u.value, v.value]
  let a ← subNear (← mulNear u.re v.re) (← mulNear u.im v.im)
  let b ← addNear (← mulNear u.re v.im) (← mulNear u.im v.re)
  let re ← ofEqNear (mkApp (Lean.mkConst ``Complex.re) value)
    (mkApp2 (Lean.mkConst ``Complex.mul_re) u.value v.value) a
  let im ← ofEqNear (mkApp (Lean.mkConst ``Complex.im) value)
    (mkApp2 (Lean.mkConst ``Complex.mul_im) u.value v.value) b
  return { value, re, im }

theorem complex_one_as_sfrac : (1 : ℂ) = ⟨sfrac false 1 1, sfrac false 0 1⟩ := by
  apply Complex.ext <;> norm_num [sfrac]

theorem nodeLogShift_im (i : ℕ) : (nodeLogShift i).im = nodeArg (rowSign i) (rowIndex i) := by
  simp [nodeLogShift, Complex.sub_im]

meta def nearbyPow (u : GridNear) : ℕ → MetaM GridNear
  | 0 => do
    let value ← mkAppM ``HPow.hPow #[u.value, mkNatLit 0]
    let one ← nearbyOfParts (← mkConstNear 1 1) (← mkConstNear 0 1)
    let eq := Lean.mkConst ``complex_one_as_sfrac
    let one ← nearbyOfEq (← inferType eq).getAppArgs[1]! eq one
    nearbyOfEq value (← mkAppM ``pow_zero #[u.value])
      one
  | k+1 => do
    let value ← mkAppM ``HPow.hPow #[u.value, mkNatLit (k+1)]
    nearbyOfEq value (← mkAppM ``pow_succ #[u.value, mkNatLit k])
      (← nearbyMul (← nearbyPow u k) u)

meta def nearbyExp (u : GridNear) (d : ℕ) : MetaM GridNear := do
  let value := mkRealFn ``Complex.exp u.value
  let e ← mkGridExpImageNear u.re d
  let re ← ofEqNear (mkApp (Lean.mkConst ``Complex.re) value)
    (mkApp (Lean.mkConst ``Complex.exp_re) u.value) (← mulNear e (← mkCosImageNear u.im d))
  let im ← ofEqNear (mkApp (Lean.mkConst ``Complex.im) value)
    (mkApp (Lean.mkConst ``Complex.exp_im) u.value) (← mulNear e (← mkSinImageNear u.im d))
  return { value, re, im }

meta def nearbyLogCrossing (d : ℕ) : MetaM RNear := do
  let h ← mkLogNearOf 1382017 2 d d
  ofEqNear (mkRealFn ``Real.log (Lean.mkConst ``crossing))
    (← mkAppM ``congrArg #[Lean.mkConst ``Real.log, Lean.mkConst ``crossing_as_sfrac]) h

private meta def mkGridNodeNear (t σ π logCross : RNear) (i : ℕ) : MetaM (GridNear × GridNear) := do
  if i ≥ 1537 then throwError "Grid row {i} is out of range"
  let n := decide (i < 768)
  let j := if n then 768 - i else i - 768
  let p := if n then 88449088 - j else 88449088 + j
  let d := 10^27
  let high := 10^40
  let wProof := mkAppN (Lean.mkConst ``Enclosure.Real.IsNear.const)
    #[toExpr n, natLitShared j, natLitShared 128]
  let w : RNear := { proof := wProof, x := mkSfracR n j 128, neg := n, cn := j, cd := 128, rn := 0, rd := 1 }
  let u ← mkConstNear p 128
  let half ← mkConstNear 1 2
  let hlog ← mkLogNearOf (p^2 + j^2) 16384 high high
  let l ← mulNear half hlog
  let arg ← mkArctanNearGen j p high
  let arg ← if n then negNear arg else pure arg
  let angle ← mulNear π w
  let ep ← mkGridExpImageNear angle d
  let em ← mkGridExpImageNear (← negNear angle) d
  let hp ← mulNear (← addNear ep em) half
  let hm ← mulNear (← subNear ep em) half
  let coshCert ← ofEqNear (mkRealFn ``Real.cosh angle.x)
    (mkApp (Lean.mkConst ``cosh_at_half) angle.x) hp
  let sinhCert ← ofEqNear (mkRealFn ``Real.sinh angle.x)
    (mkApp (Lean.mkConst ``sinh_at_half) angle.x) hm
  let two ← mkConstNear 2 1
  let dr ← mulNear two (← mulNear (← mkSinImageNear angle d) sinhCert)
  let di ← mulNear two (← mulNear (← mkCosImageNear angle d) coshCert)
  let er ← subNear (← subNear (← mulNear t arg) (← mulNear σ l))
    (← mulNear (← mulNear two π) (← mulNear u w))
  let ei ← addNear (← subNear (← negNear (← mulNear t l)) (← mulNear σ arg))
    (← mulNear π (← subNear (← mulNear u u) (← mulNear w w)))
  let e ← mkGridExpImageNear er d
  let nr ← mulNear e (← mkCosImageNear ei d)
  let ni ← mulNear e (← mkSinImageNear ei d)
  let inv ← mkInvImageNear (← addNear (← mulNear dr dr) (← mulNear di di)) d
  let re ← recentreToBits 112 (← mulNear (← addNear (← mulNear nr dr) (← mulNear ni di)) inv)
  let im ← recentreToBits 112 (← mulNear (← subNear (← mulNear ni dr) (← mulNear nr di)) inv)
  let row := mkAppN (Lean.mkConst ``gridRow) #[t.x, σ.x, natLitShared i]
  let args := #[t.x, σ.x, toExpr n, natLitShared j]
  let re ← ofEqNear (mkApp (Lean.mkConst ``Complex.re) row) (mkAppN (Lean.mkConst ``gridEval_re) args) re
  let im ← ofEqNear (mkApp (Lean.mkConst ``Complex.im) row) (mkAppN (Lean.mkConst ``gridEval_im) args) im
  let rowNear : GridNear := { value := row, re, im }
  let shiftedLog := mkApp (Lean.mkConst ``nodeLogShift) (natLitShared i)
  let lr ← subNear l logCross
  let lr ← ofEqNear (mkApp (Lean.mkConst ``Complex.re) shiftedLog) (← mkEqRefl lr.x) lr
  let li ← ofEqNear (mkApp (Lean.mkConst ``Complex.im) shiftedLog) (mkApp (Lean.mkConst ``nodeLogShift_im) (natLitShared i)) arg
  return (rowNear, { value := shiftedLog, re := lr, im := li })

private meta def mkGridMomentTermNear (t σ : RNear) (rowNear logNear : GridNear) (k i : ℕ) :
    MetaM GridNear := do
  let result ← nearbyMul rowNear (← nearbyPow logNear k)
  let value := mkAppN (Lean.mkConst ``gridMomentTerm) #[t.x, σ.x, natLitShared k, natLitShared i]
  let result ← nearbyOfEq value (← mkEqRefl result.value) result
  return { result with re := ← recentreToBits 112 result.re, im := ← recentreToBits 112 result.im }

private meta def mkGridMomentBlockNear (t σ : RNear)
    (node : ℕ → MetaM (GridNear × GridNear)) (k a b : ℕ) : MetaM Expr := do
  let cache ← IO.mkRef ({} : Std.HashMap ℕ GridNear)
  let term (i : ℕ) := do
    if let some r := (← cache.get)[i]? then return r
    let (r, l) ← node i
    let r ← mkGridMomentTermNear t σ r l k i
    cache.modify (·.insert i r)
    return r
  let part (name : Name) := withLocalDeclD `i (Lean.mkConst ``Nat) fun i =>
    mkLambdaFVars #[i] (mkApp (Lean.mkConst name) (mkAppN (Lean.mkConst ``gridMomentTerm)
      #[t.x, σ.x, natLitShared k, i]))
  let re ← mkFinsetIcoSumNear (fun i => return (← term i).re) (← part ``Complex.re) a b
  let im ← mkFinsetIcoSumNear (fun i => return (← term i).im) (← part ``Complex.im) a b
  let args := #[t.x, σ.x, natLitShared k, natLitShared a, natLitShared b]
  let z := mkAppN (Lean.mkConst ``gridMomentRange) args
  let re ← ofEqNear (mkApp (Lean.mkConst ``Complex.re) z) (mkAppN (Lean.mkConst ``gridMomentRange_re) args) re
  let im ← ofEqNear (mkApp (Lean.mkConst ``Complex.im) z) (mkAppN (Lean.mkConst ``gridMomentRange_im) args) im
  return mkAppN (Lean.mkConst ``Enclosure.Complex.IsNear.of_parts)
    #[z, toExpr re.neg, natLitShared re.cn, natLitShared re.cd, natLitShared re.rn, natLitShared re.rd,
      toExpr im.neg, natLitShared im.cn, natLitShared im.cd, natLitShared im.rn, natLitShared im.rd,
      re.proof, im.proof]

/-- Five certified moment rectangles, sharing the high-phase node enclosures. -/
elab "gridMomentBlockNear% " lo:num hi:num : term => do
  let t ← mkConstNear 12000701331193 4
  let σ ← mkConstNear 1 2
  let π ← mkPiNear (10^40)
  let logCross ← nearbyLogCrossing (10^40)
  let cache ← IO.mkRef ({} : Std.HashMap ℕ (GridNear × GridNear))
  let node (i : ℕ) := do
    if let some r := (← cache.get)[i]? then return r
    let r ← mkGridNodeNear t σ π logCross i
    cache.modify (·.insert i r)
    return r
  let a := lo.getNat
  let b := hi.getNat
  let v0 ← mkGridMomentBlockNear t σ node 0 a b
  let v1 ← mkGridMomentBlockNear t σ node 1 a b
  let v2 ← mkGridMomentBlockNear t σ node 2 a b
  let v3 ← mkGridMomentBlockNear t σ node 3 a b
  let v4 ← mkGridMomentBlockNear t σ node 4 a b
  return ← mkAppM ``And.intro #[v0, ← mkAppM ``And.intro
    #[v1, ← mkAppM ``And.intro #[v2, ← mkAppM ``And.intro #[v3, v4]]]]

end

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
