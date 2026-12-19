import MeetJoin900
namespace Mixture900
open Blind900 MeetJoin900
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

def form (c : Chain) (u v : Vec) : ℤ :=
  let k := c.k
  let t := reject k (List.zipWith (· * ·) k [0,1,2,3,4,5,6])
  let D := dot k k * dot t t
  let proj := fun (f g : Vec) =>
    dot f k * dot g k * dot t t + dot f t * dot g t * dot k k
  let inn := fun f g => D * dot f g - proj f g
  let X := inn c.a c.a
  let Y := inn c.m c.m
  let g := D * dot c.a c.a - 8 * proj c.a c.m
  let r := inn c.a
  let s := inn c.m
  (g*g - 64*X*Y)*inn u v - 8*g*(r u*s v + r v*s u) +
    64*(X*s u*s v + Y*r u*r v)

def U := combo 365 (45,100)
def V := combo 365 (25,180)
def W := combo 365 (20,225)
def α := -form second W W
def β := -form first U U
def C (u v : Vec) := α * form first u v + β * form second u v

theorem signs : 0 < α ∧ 0 < β ∧
    C U V < 0 ∧ C U W < 0 ∧ C V W < 0 ∧
    C U U < C U V + C U W ∧ C V V < C U V + C V W ∧
    C W W < C U W + C V W := by decide +kernel

theorem necessary (g Q r t X Y : ℝ) (hq : 0 < Q)
    (h : 64*(X*Q-r^2)*(Y*Q-t^2) ≤ (g*Q-8*r*t)^2) :
    0 ≤ (g^2-64*X*Y)*Q-16*g*r*t+64*(X*t^2+Y*r^2) := by
  apply nonneg_of_mul_nonneg_right _ hq
  linarith only [h]

theorem negative (a b c d e f x y z : ℝ)
    (hd : d < 0) (he : e < 0) (hf : f < 0)
    (ha : a < d+e) (hb : b < d+f) (hc : c < e+f)
    (hn : 0 < x^2+y^2+z^2) :
    a*x^2+b*y^2+c*z^2+2*(d*x*y+e*x*z+f*y*z) < 0 := by
  have h : (a-(d+e))*x^2+(b-(d+f))*y^2+(c-(e+f))*z^2 < 0 := by
    have h1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.le) (sq_nonneg x)
    have h2 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.le) (sq_nonneg y)
    have h3 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc.le) (sq_nonneg z)
    by_cases hx : 0 < x^2
    · linarith only [h2,h3,mul_neg_of_neg_of_pos (sub_neg.mpr ha) hx]
    by_cases hy : 0 < y^2
    · linarith only [h1,h3,mul_neg_of_neg_of_pos (sub_neg.mpr hb) hy]
    have hz : 0 < z^2 := by linarith
    linarith only [h1,h2,mul_neg_of_neg_of_pos (sub_neg.mpr hc) hz]
  linarith only [h,mul_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg (x+y)),
    mul_nonpos_of_nonpos_of_nonneg he.le (sq_nonneg (x+z)),
    mul_nonpos_of_nonpos_of_nonneg hf.le (sq_nonneg (y+z))]
def poly (c : Chain) (x y z : ℝ) : ℝ :=
  form c U U*x^2 + form c V V*y^2 + form c W W*z^2 +
    2*(form c U V*x*y+form c U W*x*z+form c V W*y*z)

theorem incompatible (x y z : ℝ) (hn : 0 < x^2+y^2+z^2) :
    ¬ (0 ≤ poly first x y z ∧ 0 ≤ poly second x y z) := by
  obtain ⟨hp,hq,hd,he,hf,ha,hb,hc⟩ := signs
  have h := negative (C U U) (C V V) (C W W) (C U V) (C U W) (C V W)
    x y z (by exact_mod_cast hd) (by exact_mod_cast he) (by exact_mod_cast hf)
    (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc) hn
  rintro ⟨h1,h2⟩
  have hsum := add_nonneg (mul_nonneg (show 0 ≤ (α : ℝ) by exact_mod_cast hp.le) h1)
    (mul_nonneg (show 0 ≤ (β : ℝ) by exact_mod_cast hq.le) h2)
  unfold C at h
  push_cast at h
  unfold poly at hsum
  linarith only [h,hsum]
end Mixture900
