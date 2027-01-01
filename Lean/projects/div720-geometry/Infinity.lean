import Orders
open WeierstrassCurve Polynomial Module
open scoped nonZeroDivisors
noncomputable section
namespace FVLT.Geometry
theorem equationR : (Y0:R)^2 + (Y0:R) = (X0:R)^3 := by
  have h : Affine.CoordinateRing.mk E E.polynomial = (0:R) := AdjoinRoot.mk_self
  have e : E.polynomial = (X : F[X][X])^2 + X - C (X^3) := by
    simp [E,WeierstrassCurve.Affine.polynomial]
  have eq := (congrArg (Affine.CoordinateRing.mk E) e).symm.trans h
  rw [map_sub,sub_eq_zero] at eq
  simpa [X0,Y0,Affine.CoordinateRing.XClass,Affine.CoordinateRing.YClass,map_pow] using eq

def tO := frac X0 Y0
def zO := frac 1 Y0

theorem zOrder : orderO zO = 3 := by
  rw [zO,fractionOrder,ywt]
  simp [wt]

theorem atO : Projective.Equation E ![0,1,0] := by
  rw [Projective.equation_iff]
  simp

theorem genericPoint : Projective.Equation (E.map (algebraMap F K)) ![(tO:K),1,(zO:K)] := by
  have eq := congrArg (algebraMap R K) equationR
  rw [map_add,map_pow,map_pow] at eq
  have h : algebraMap R K (Y0:R) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K) Y0.property
  rw [Projective.equation_iff]
  have a : (tO:K) = algebraMap R K X0 / algebraMap R K Y0 := rfl
  have b : (zO:K) = 1 / algebraMap R K Y0 := by
    change algebraMap R K (1:R) / _ = _
    rw [map_one]
  simp [WeierstrassCurve.map,E,a,b]
  field_simp
  linear_combination eq

theorem principal_orders (f g : R⁰) :
    (divOf (frac f g)).1 = toPrincipalIdeal R K (frac f g) ∧
    orderO (frac f g) = (wt g : ℤ) - wt f :=
  ⟨(spec _).2,fractionOrder f g⟩

theorem gap_formula (n : ℕ) (hn : 0 < n) :
    finrank F (rr n) + {m : ℕ | 0 < m ∧ m ∉ poleSet}.ncard = n+1 := by
  rw [gapCount]
  exact onePointRR _ hn
end FVLT.Geometry
