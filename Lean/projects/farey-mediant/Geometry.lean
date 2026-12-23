import Init
namespace Mediant
-- Left endpoint a/b, right c/d, survivor x/y, scaled left and right distances L and R.
theorem split {a b c d : Int} (unit : b*c-a*d=1) :
 b*(a+c)-a*(b+d)=1 ∧ (b+d)*c-(a+c)*d=1 := by
 constructor <;> grind -lia only
theorem coordinates {a b c d x y L R : Int}
 (unit : b*c-a*d=1) (l : L=b*x-a*y) (r : R=c*y-d*x) :
 y=d*L+b*R ∧ x=c*L+a*R ∧
 (b+d)*x-(a+c)*y=L-R ∧
 (2*b+d)*x-(2*a+c)*y=2*L-R ∧
 (b+2*d)*x-(a+2*c)*y=L-2*R := by
 have hx : (b*c-a*d)*x=1*x := congrArg (·*x) unit
 have hy : (b*c-a*d)*y=1*y := congrArg (·*y) unit
 grind -lia only
-- L<=R selects left (either child can be considered at equality).
-- Absolute value comparison by cross multiplication. The same theorem applies
-- on the right by exchanging b,d and L,R. This controls the real proxy only.
theorem closer {b d L R : Int} (pos : 0 < b*R+d*L) :
 (-(R-L)*(2*b+d) < (2*L-R)*(b+d) ∧
  (2*L-R)*(b+d) < (R-L)*(2*b+d)) ↔
 (4*b+3*d)*L < (3*b+2*d)*R := by
 have u : (2*L-R)*(b+d) = -(R-L)*(2*b+d)+(b*R+d*L) := by grind -lia only
 have v : (2*L-R)*(b+d) - (R-L)*(2*b+d) =
    (4*b+3*d)*L - (3*b+2*d)*R := by grind -lia only
 omega
#print axioms split
#print axioms coordinates
#print axioms closer
end Mediant
