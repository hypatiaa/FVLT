import ScoutGeometry
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors
noncomputable section
namespace FVLT.Geometry
abbrev F := ZMod 2
abbrev R := E.CoordinateRing
abbrev K := E.FunctionField
abbrev Aff := (FractionalIdeal R⁰ K)ˣ
abbrev DivPair := Aff × Multiplicative ℤ

local instance modFin : Module.Finite (Polynomial F) R := Module.Finite.of_basis (CoordinateRing.basis E)
def wt (x : R) := (Algebra.norm (Polynomial F) x).natDegree
def finitePart (x : R⁰) : Aff :=
  toPrincipalIdeal R K (Units.mk0 (algebraMap R K x)
    (map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K) x.property))
theorem finite_coe (x : R⁰) : (finitePart x : FractionalIdeal R⁰ K) =
    (Ideal.span {(x : R)} : Ideal R) := by
  rw [finitePart,coe_toPrincipalIdeal,FractionalIdeal.coeIdeal_span_singleton]; rfl

def chart (x : R⁰) : DivPair := (finitePart x, Multiplicative.ofAdd (-(wt x : ℤ)))

theorem chart_mul (x y : R⁰) : chart (x*y) = chart x * chart y := by
  apply Prod.ext
  · change finitePart (x*y) = finitePart x * finitePart y
    apply Units.ext
    rw [Units.val_mul,finite_coe,finite_coe,finite_coe,← FractionalIdeal.coeIdeal_mul,
      Ideal.span_singleton_mul_span_singleton]; rfl
  · change Multiplicative.ofAdd (-(wt (x*y : R⁰) : ℤ)) = _
    apply Multiplicative.toAdd.injective
    change -(wt (x*y : R⁰) : ℤ) = -(wt x : ℤ) + -(wt y : ℤ)
    unfold wt
    rw [Submonoid.coe_mul,map_mul, natDegree_mul (Algebra.norm_ne_zero_iff.mpr
      (nonZeroDivisors.ne_zero x.property)) (Algebra.norm_ne_zero_iff.mpr
      (nonZeroDivisors.ne_zero y.property))]
    omega

theorem same_degree {x y : R⁰} (e : finitePart x = finitePart y) : wt x = wt y := by
  have h := congrArg (fun t : Aff => (t : FractionalIdeal R⁰ K)) e
  rw [finite_coe,finite_coe,FractionalIdeal.coeIdeal_inj, Ideal.span_singleton_eq_span_singleton] at h
  have a := h.map (Algebra.norm (Polynomial F))
  exact le_antisymm (natDegree_le_of_dvd a.dvd (Algebra.norm_ne_zero_iff.mpr
    (nonZeroDivisors.ne_zero y.property))) (natDegree_le_of_dvd a.symm.dvd
      (Algebra.norm_ne_zero_iff.mpr (nonZeroDivisors.ne_zero x.property)))

def X0 : R⁰ := ⟨CoordinateRing.XClass E 0,mem_nonZeroDivisors_of_ne_zero (CoordinateRing.XClass_ne_zero _)⟩
def Y0 : R⁰ := ⟨CoordinateRing.YClass E 0,mem_nonZeroDivisors_of_ne_zero (CoordinateRing.YClass_ne_zero _)⟩

theorem norm_degree (p q : F[X]) : (Algebra.norm (Polynomial F)
    (p • (1 : R) + q • CoordinateRing.mk E X)).degree =
    max (2 • p.degree) (2 • q.degree + 3) :=
  CoordinateRing.degree_norm_smul_basis (W' := E) p q
theorem xwt : wt X0 = 2 := by
  have h := norm_degree X 0
  simp [CoordinateRing.smul] at h
  unfold wt
  simpa [X0,CoordinateRing.XClass] using natDegree_eq_of_degree_eq_some h
theorem ywt : wt Y0 = 3 := by
  have h := norm_degree 0 1
  simp at h
  unfold wt
  simpa [Y0,CoordinateRing.YClass] using natDegree_eq_of_degree_eq_some h

abbrev I := CoordinateRing.XYIdeal' pReg
abbrev J := CoordinateRing.XYIdeal' qReg
theorem xy : finitePart X0 = I * J := by
  apply Units.ext
  rw [finite_coe,Units.val_mul,CoordinateRing.XYIdeal'_eq, CoordinateRing.XYIdeal'_eq,
    ← FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_inj,mul_comm]
  have e := CoordinateRing.XYIdeal_neg_mul pReg
  rw [show E.negY 0 0 = 1 by decide] at e
  exact e.symm

theorem tangent : finitePart X0 * (I * I) = finitePart Y0 * J := by
  apply Units.ext
  simp only [Units.val_mul,finite_coe,I,J,CoordinateRing.XYIdeal'_eq,
    ← FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_inj]
  have e := CoordinateRing.XYIdeal_mul_XYIdeal pReg.left pReg.left (by decide)
  rw [show E.slope 0 0 0 0 = 0 by simp [Affine.slope,E],show E.addX 0 0 0 = 0 by decide,
    show E.addY 0 0 0 0 = 1 by decide] at e
  simpa [linePolynomial,X0,Y0,CoordinateRing.XIdeal,CoordinateRing.YIdeal] using e

-- Principal Cartier data on the affine open and at the single omitted place.
def principals : Subgroup DivPair where
  carrier := {d | ∃ f g : R⁰, d = chart f / chart g}
  one_mem' := ⟨1,1,(div_self' _).symm⟩
  inv_mem' := by
    rintro d ⟨f,g,rfl⟩
    exact ⟨g,f,inv_div _ _⟩
  mul_mem' := by
    rintro a b ⟨f,g,rfl⟩ ⟨p,q,rfl⟩
    exact ⟨f*p,g*q,by rw [chart_mul,chart_mul]; exact div_mul_div_comm _ _ _ _⟩

theorem chart_mem (x : R⁰) : chart x ∈ principals := by
  exact ⟨x*1,1,by rw [chart_mul,mul_div_cancel_right]⟩

theorem same_infinity {a b : DivPair} (ha : a ∈ principals) (hb : b ∈ principals)
    (e : a.1 = b.1) : a.2 = b.2 := by
  have h : (a/b).1 = 1 := by rw [Prod.fst_div,e,div_self']
  have g : (a/b).2 = 1 := by
    obtain ⟨f,q,t⟩ := principals.div_mem ha hb
    rw [t] at h ⊢
    change finitePart f / finitePart q = 1 at h
    change Multiplicative.ofAdd (-(wt f : ℤ)) / Multiplicative.ofAdd (-(wt q : ℤ)) = 1
    rw [same_degree (div_eq_one.mp h),div_self']
  exact div_eq_one.mp g

def divisor (a b c : ℤ) : DivPair := (markedIdeal b c, Multiplicative.ofAdd a)

theorem Xdiv : chart X0 = divisor (-2) 1 1 := by
  simp [chart,divisor,xwt,xy,markedIdeal,I,J]

theorem Ydiv : chart Y0 = divisor (-3) 3 0 := by
  have u := tangent
  rw [xy] at u
  have e : finitePart Y0 = I^3 := by
    apply mul_right_cancel (b := J)
    rw [← u,pow_succ,pow_two]; ac_rfl
  simp [chart,divisor,ywt,e,markedIdeal,I]

theorem forward {a b c : ℤ} (h : Principal a b c) : divisor a b c ∈ principals := by
  obtain ⟨m,n,h₁,h₂,h₃⟩ := (basis_iff a b c).mp h
  have eq : divisor a b c = chart X0 ^ (m+n) / chart Y0 ^ n := by
    rw [Xdiv,Ydiv]
    apply Prod.ext
    · change markedIdeal b c = markedIdeal 1 1 ^ (m+n) / markedIdeal 3 0 ^ n
      simp only [markedIdeal,h₂,h₃,zpow_one,zpow_zero,mul_one,mul_zpow,← zpow_mul]
      rw [mul_div_right_comm,div_eq_mul_inv,← zpow_sub]
      congr 2
      omega
    · apply Multiplicative.toAdd.injective
      change a = (m+n) • (-2 : ℤ) - n • (-3 : ℤ)
      rw [h₁]; simp; ring
  rw [eq]
  exact principals.div_mem (principals.zpow_mem (chart_mem X0) _) (principals.zpow_mem (chart_mem Y0) _)

theorem trivial (x : R⁰) : ClassGroup.mk K (finitePart x) = 1 :=
  (ClassGroup.mk_eq_one_of_coe_ideal (finite_coe x)).mpr ⟨x,nonZeroDivisors.ne_zero x.property,rfl⟩

theorem projective_iff (a b c : ℤ) : divisor a b c ∈ principals ↔ Principal a b c := by
  refine ⟨fun h => ?_, forward⟩
  have i : ClassGroup.mk K (markedIdeal b c) = 1 := by
    obtain ⟨f,g,e⟩ := h
    change ClassGroup.mk K (divisor a b c).1 = 1
    rw [e,Prod.fst_div,_root_.map_div]
    change ClassGroup.mk K (finitePart f) / ClassGroup.mk K (finitePart g) = 1
    rw [trivial,trivial,div_self']
  have aux : Principal (-b-c) b c := ⟨by omega,ClassGroup.mk_eq_one_iff.mp i⟩
  have v : a = -b-c := Multiplicative.ofAdd.injective (same_infinity h (forward aux) rfl)
  rwa [v]

theorem projectiveBasis (a b c : ℤ) : divisor a b c ∈ principals ↔
    ∃ m n : ℤ, FVLT.Marked.Coords a b c m n :=
  (projective_iff a b c).trans (concreteBasis a b c)
end FVLT.Geometry

namespace FVLT.Geometry
def frac (f g : R⁰) : Kˣ :=
  Units.mk0 (algebraMap R K f) (map_ne_zero_of_mem_nonZeroDivisors _
    (IsFractionRing.injective R K) f.property) /
  Units.mk0 (algebraMap R K g) (map_ne_zero_of_mem_nonZeroDivisors _
    (IsFractionRing.injective R K) g.property)
theorem finite_chart (f g : R⁰) : (chart f / chart g).1 = toPrincipalIdeal R K (frac f g) := by
  rw [frac,_root_.map_div]; rfl
theorem well_defined (f g p q : R⁰) (h : frac f g = frac p q) :
    chart f / chart g = chart p / chart q := by
  have e : (chart f / chart g).1 = (chart p / chart q).1 := by rw [finite_chart,finite_chart,h]
  exact Prod.ext e (same_infinity (principals.div_mem (chart_mem f) (chart_mem g))
    (principals.div_mem (chart_mem p) (chart_mem q)) e)
end FVLT.Geometry
