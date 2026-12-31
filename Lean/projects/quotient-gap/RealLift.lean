import PrimeReturn
namespace RealLift

def Q (j : ℕ) : ℤ := 24*2^j

theorem next (j : ℕ) : Q (j+1) = 2*Q j := by
  unfold Q
  rw [pow_succ]
  ring

theorem step (j : ℕ) (a x k : ℤ) (hx : x%2=1)
    (ha : a = x^2+Q j*k) :
    ∃ y t : ℤ, y%2=1 ∧ a=y^2+Q (j+1)*t := by
  rw [next]
  by_cases h : k%2=0
  · refine ⟨x,k/2,hx,?_⟩
    rw [ha, mul_comm (2:ℤ) (Q j), mul_assoc, show 2*(k/2)=k by omega]
  · have e : 2*((k-x-6*2^j)/2) = k-x-6*2^j := by omega
    refine ⟨x+12*2^j,(k-x-6*2^j)/2,by omega,?_⟩
    rw [ha,mul_comm (2:ℤ) (Q j),mul_assoc (Q j) 2,e]
    unfold Q
    ring

theorem lift (j : ℕ) (a : ℤ) (ha : a%24=1) :
    ∃ x k : ℤ, x%2=1 ∧ a=x^2+Q j*k := by
  induction j with
  | zero =>
    refine ⟨1,a/24,by decide,?_⟩
    simp only [Q,pow_zero,one_pow,mul_one]
    omega
  | succ j ih =>
    obtain ⟨x,k,hx,e⟩ := ih
    exact step j a x k hx e

theorem unitSquare (a : ℤ) (h : a%6=1 ∨ a%6=5) :
    (a*a)%24=1 := by
  have e : (a%24*(a%24))%24=1 := by
    have t : a%24=1 ∨ a%24=5 ∨ a%24=7 ∨ a%24=11 ∨
        a%24=13 ∨ a%24=17 ∨ a%24=19 ∨ a%24=23 := by omega
    rcases t with t|t|t|t|t|t|t|t <;> rw [t] <;> decide
  rwa [Int.mul_emod]

theorem realUnit (j : ℕ) (χ : ℤ → ℤ)
    (per : ∀ u k, χ (u+Q j*k) = χ u)
    (mult : ∀ u v, χ (u*v) = χ u*χ v)
    (val : ∀ u, χ u = 0 ∨ χ u = 1 ∨ χ u = -1)
    (nz : ∀ u, u%6=1 ∨ u%6=5 → χ u ≠ 0)
    (a : ℤ) (ha : a%24=1) : χ a=1 := by
  obtain ⟨x,k,_,e⟩ := lift j a ha
  have hn := nz a (by omega)
  rw [e,per,pow_two,mult] at hn ⊢
  rcases val x with h|h|h <;> rw [h] at hn ⊢ <;> norm_num at *

theorem factor (j : ℕ) (χ : ℤ → ℤ)
    (per : ∀ u k, χ (u+Q j*k) = χ u)
    (mult : ∀ u v, χ (u*v) = χ u*χ v)
    (val : ∀ u, χ u = 0 ∨ χ u = 1 ∨ χ u = -1)
    (nz : ∀ u, u%6=1 ∨ u%6=5 → χ u ≠ 0)
    (a b : ℤ) (ha : a%6=1 ∨ a%6=5) (e : a%24=b%24) : χ a=χ b := by
  have h : (a*b)%24=1 := by
    rw [Int.mul_emod,← e,← Int.mul_emod]
    exact unitSquare a ha
  have t := realUnit j χ per mult val nz _ h
  rw [mult] at t
  rcases val a with p|p|p <;> rcases val b with q|q|q <;>
    rw [p,q] at t ⊢ <;> norm_num at *

open Finset

theorem capacity (V : Finset ℕ) (q r H : ℕ) (_hq : 0 < q)
    (h : ∀ i ∈ V, i ≤ H ∧ i%q=r) : V.card ≤ H/q+1 := by
  suffices V.card ≤ (range (H/q+1)).card by simpa using this
  apply card_le_card_of_injOn (fun i => i/q)
  · intro i hi
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (h i hi).1)
  · intro i hi j hj e
    have t := Nat.mod_add_div i q
    rw [(h i hi).2,show i/q = j/q from e] at t
    have u := Nat.mod_add_div j q
    rw [(h j hj).2] at u
    omega

theorem lane (n : ℕ) (A L R : Finset ℕ) (s g : ℕ → ℤ) (D : ℤ)
    (q r H : ℕ) (hq : 0 < q) (ha : ∀ i ∈ A, i ≤ H ∧ i%q=r)
    (h : Disjoint L R) (hs : ∀ a ∈ A, |s a| ≤ 1)
    (ht : |∑ i ∈ L ∪ R, g i| ≤ D)
    (hp : ∀ a ∈ A, ∀ t, |PrimeReturn.prefixSum (L ∪ R) g a t| ≤ D) :
    |PrimeReturn.form n A L s g + PrimeReturn.form n A R s g| ≤
      ((H/q+1:ℕ):ℤ)*(3*D) := by
  apply le_trans (PrimeReturn.compensate n A L R s g D h hs ht hp)
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast capacity A q r H hq ha
  · have := (abs_nonneg _).trans ht
    omega

theorem cell (ll lr rl rr main E : ℤ) (_he : 0 ≤ E)
    (a : |ll-main| ≤ E) (b : |ll+lr| ≤ E)
    (c : |ll+rl| ≤ E) (e : |rl+rr| ≤ E) :
    |lr+main| ≤ 2*E ∧ |rl+main| ≤ 2*E ∧ |rr-main| ≤ 3*E := by
  have t := PrimeReturn.matrix ll lr rl rr main E E E a b c e
  omega

end RealLift

#print axioms RealLift.next
#print axioms RealLift.step
#print axioms RealLift.lift
#print axioms RealLift.unitSquare
#print axioms RealLift.realUnit
#print axioms RealLift.factor
#print axioms RealLift.capacity
#print axioms RealLift.lane
#print axioms RealLift.cell
