import RawCut
open RawCut
namespace ContactMean

theorem families (a b : ℕ) (ha : a%6=1 ∨ a%6=5)
    (hb : b%6=1 ∨ b%6=5) (h : 4*a+1=3*b ∨ 3*b+1=4*a) :
    ∃ k : ℕ, (a=18*k+1 ∧ b=24*k+1) ∨ (a=18*k+5 ∧ b=24*k+7) ∨
      (a=18*k+13 ∧ b=24*k+17) ∨ (a=18*k+17 ∧ b=24*k+23) := by
  refine ⟨a/18,?_⟩
  omega

theorem classify (n a b : ℕ) (hn : 10 ≤ n) (ha : 0<a) (hb : 0<b)
    (hu : a%6=1 ∨ a%6=5) (hv : b%6=1 ∨ b%6=5) (hs : b*b ≤ 3*n*n)
    (eq : edge (3*n*n) a = edge (4*n*n) b) :
    ∃ k : ℕ, (a=18*k+1 ∧ b=24*k+1) ∨ (a=18*k+5 ∧ b=24*k+7) ∨
      (a=18*k+13 ∧ b=24*k+17) ∨ (a=18*k+17 ∧ b=24*k+23) := by
  exact families a b hu hv (contact n a b hn ha hb hu (by omega) hs eq)

theorem gate (n a b : ℕ) (ha : 0<a) (hb : 0<b)
    (h : 4*a+1=3*b ∨ 3*b+1=4*a) :
    let r := (3*n*n)%(2*a)
    edge (3*n*n) a = edge (4*n*n) b ↔
      (4*a+1=3*b ∧ n*n ≤ r*b) ∨ (3*b+1=4*a ∧ r*b+n*n < 2*a*b) := by
  let t := edge (3*n*n) a
  let r := (3*n*n)%(2*a)
  have er : r+2*a*t=3*n*n := Nat.mod_add_div _ _
  have lt : r*b < 2*a*b := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by omega)) hb
  have q : t = edge (4*n*n) b ↔ t*(2*b) ≤ 4*n*n ∧ 4*n*n < (t+1)*(2*b) := by
    unfold edge
    rw [← Nat.le_div_iff_mul_le (by omega : 0<2*b),← Nat.div_lt_iff_lt_mul (by omega : 0<2*b)]
    omega
  change t = edge (4*n*n) b ↔ (4*a+1=3*b ∧ n*n ≤ r*b) ∨ (3*b+1=4*a ∧ r*b+n*n < 2*a*b)
  rw [q,← mul_le_mul_iff_right₀ ha,← mul_lt_mul_iff_right₀ ha]
  have u := congrArg (fun z => z*b) er
  rcases h with h|h
  · have v := congrArg (fun z => z*n*n) h
    simp only [show 3*b+1≠4*a by omega,false_and,or_false,eq_true h,true_and]
    constructor
    · intro w
      nlinarith [w.1]
    · intro w
      constructor <;> nlinarith
  · have v := congrArg (fun z => z*n*n) h
    simp only [show 4*a+1≠3*b by omega,false_and,false_or,eq_true h,true_and]
    constructor
    · intro w
      nlinarith [w.2]
    · intro w
      constructor <;> nlinarith

theorem pattern (x y s t : ℤ) (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1)
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) :
    4*(if x=s ∧ y=t then 1 else 0 : ℤ) = 1+s*x+t*y+s*t*(x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> decide

end ContactMean

#print axioms ContactMean.families
#print axioms ContactMean.classify
#print axioms ContactMean.gate
#print axioms ContactMean.pattern
