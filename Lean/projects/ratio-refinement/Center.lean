import Init
namespace Signed
def tot (v : List (Int × Int)) (f : Int → Int → Int) : Int :=
 (v.map fun z => f z.1 z.2).sum
theorem recover (v : List (Int × Int)) (m j : Int) :
 tot v (fun a c => m*a-j*c) + j*tot v (fun _ c => c) = m*tot v (fun a _ => a) := by
 induction v with
 | nil => simp [tot]
 | cons t ts ih =>
  simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
  grind
theorem sandwich (e d H R : Int) (he : -R ≤ e ∧ e ≤ R) (hd : -H ≤ d ∧ d ≤ H) :
    -(H*R) ≤ d*e ∧ d*e ≤ H*R := by
  rcases Int.le_total 0 d with h|h
  · have a := Int.mul_le_mul_of_nonneg_left he.1 h
    have b := Int.mul_le_mul_of_nonneg_left he.2 h
    have c := Int.mul_le_mul_of_nonneg_right hd.2 (show 0 ≤ R by omega)
    rw [Int.mul_neg] at a
    omega
  · have a := Int.mul_le_mul_of_nonneg_left he.1 (show 0 ≤ -d by omega)
    have b := Int.mul_le_mul_of_nonneg_left he.2 (show 0 ≤ -d by omega)
    have c := Int.mul_le_mul_of_nonneg_right (show -d ≤ H by omega) (show 0 ≤ R by omega)
    rw [Int.mul_neg,Int.neg_mul,Int.neg_mul] at a
    rw [Int.neg_mul,Int.neg_mul] at b
    rw [Int.neg_mul] at c
    omega
theorem row (m j a c k H R : Int)
 (he : -R ≤ m*a-j*c ∧ m*a-j*c ≤ R)
 (hd : -H ≤ 2*c-k ∧ 2*c-k ≤ H) :
 -(H*R) ≤ m*(2*a*c) - (2*j*(c*c)+k*(m*a-j*c)) ∧
 m*(2*a*c) - (2*j*(c*c)+k*(m*a-j*c)) ≤ H*R := by
 rw [show m*(2*a*c) - (2*j*(c*c)+k*(m*a-j*c)) = (2*c-k)*(m*a-j*c) by grind]
 exact sandwich _ _ _ _ he hd
theorem aggregate (v : List (Int × Int)) (H : Int)
 (ok : ∀ t ∈ v, -(H*t.2) ≤ t.1 ∧ t.1 ≤ H*t.2) :
 -(H*tot v (fun _ r => r)) ≤ tot v (fun e _ => e) ∧
 tot v (fun e _ => e) ≤ H*tot v (fun _ r => r) := by
 induction v with
 | nil => simp [tot]
 | cons t ts ih =>
  have a := ok t (by simp)
  have b := ih (fun z hz => ok z (by simp [hz]))
  simp only [tot,List.map_cons,List.sum_cons, Int.mul_add] at b ⊢
  omega
#print axioms row
#print axioms aggregate
theorem width (m lo hi z H R C : Int)
 (hh : 0 ≤ H) (hr : R ≤ C)
 (hl : z-H*R ≤ m*lo) (hu : m*hi ≤ z+H*R) :
 m*(hi-lo) ≤ 2*(H*C) := by
 have h := Int.mul_le_mul_of_nonneg_left hr hh
 rw [Int.mul_sub]
 omega
theorem cap64 (lo hi C cap : Int)
 (bound : 64*(hi-lo) ≤ 2*(1*C)) (small : C ≤ 32*cap) :
 hi-lo ≤ cap := by omega
theorem sufficientInputs :
  (1947^2 ≤ 46201709 ∧ 128504 ≤ 32*6797 ∧ 6797^2 ≤ 46201709) ∧
  (1901^2 ≤ 46201141 ∧ 123172 ≤ 32*6797 ∧ 6797^2 ≤ 46201141) ∧
  (2046^2 ≤ 57234748 ∧ 105784 ≤ 32*7565 ∧ 7565^2 ≤ 57234748) := by decide
theorem savings (p small actual large : Int) (h : small ≤ actual ∧ actual ≤ large) :
 p-large ≤ p-actual ∧ p-actual ≤ p-small := by omega
#print axioms recover
#print axioms width
#print axioms cap64
#print axioms sufficientInputs
#print axioms savings
end Signed
def cases18 : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
(1947,6797,32126,32518,1832764,2,4),
(1947,6797,8032,7232,201580,2,16),
(1947,6797,2008,954,16158,2,64),
(1947,6797,96378,98234,2078944,4,4),
(1947,6797,24094,23516,240942,4,16),
(1947,6797,6024,4552,19938,4,64),
(1901,6797,30794,30688,1717328,2,4),
(1901,6797,7698,7024,199910,2,16),
(1901,6797,1924,876,11076,2,64),
(1901,6797,92380,92722,1915702,4,4),
(1901,6797,23094,22892,229588,4,16),
(1901,6797,5774,4486,12870,4,64),
(2046,7565,26446,25780,1204048,2,4),
(2046,7565,6612,5770,91998,2,16),
(2046,7565,1652,774,6996,2,64),
(2046,7565,79338,77960,1342188,4,4),
(2046,7565,19834,18856,106114,4,16),
(2046,7565,4958,3840,8012,4,64)
]
theorem prediction : cases18.length = 18 ∧
 (cases18.all fun (n,b,p,w,_,_,_) => decide (n ≤ b) && (decide (p ≤ b) == decide (w ≤ b))) = true ∧
 (cases18.filter fun (_,b,_,w,_,_,_) => w ≤ b).length = 7 := by decide
theorem wideBands : (cases18.filter fun (_,_,_,_,_,h,m) => h == 4 && m == 64).length = 3 ∧
 (cases18.all fun (_,b,_,w,u,h,m) => decide (h = 4 → m = 64 → w ≤ b ∧ b < u)) = true := by decide
#print axioms prediction
#print axioms wideBands
