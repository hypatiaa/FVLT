import Init
namespace Ergo
def D (t : Nat) : Int := ↑((t+5)/6) + ↑((t+1)/6) - ↑((t/2+5)/6) - ↑((t/2+1)/6)
theorem rho (t : Nat) : ↑(t/6) ≤ D t ∧ D t ≤ ↑(t/6) + 1 := by
  unfold D
  omega
theorem amp (x n : Nat) : -5 ≤ D (2*x/n) + D (3*x/n) - 5*D (x/n) ∧
    D (2*x/n) + D (3*x/n) - 5*D (x/n) ≤ 5 := by
  have a := rho (2*x/n)
  have b := rho (3*x/n)
  have c := rho (x/n)
  have p : 2*x/n/6 = x/n/3 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show n*6 = 2*(n*3) by omega, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
  have q : 3*x/n/6 = x/n/2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show n*6 = 3*(n*2) by omega, Nat.mul_div_mul_left _ _ (by decide : 0 < 3)]
  omega
theorem sharp : D 2 + D 3 - 5*D 1 = -5 := by decide
def pairs : Nat → Nat
| 0 => 0
| k+1 => pairs k + k*(k-1)
theorem wrong : 3 * pairs 3 ≠ 3*(3^2-1) := by decide
theorem count (h : Nat) : 3*pairs h = h*(h-1)*(h-2) := by
  induction h with
  | zero => rfl
  | succ k ih =>
    rw [pairs, Nat.mul_add, ih]
    cases k with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ m =>
        simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
        grind
#print axioms amp
#print axioms count
theorem loose (h : Nat) : 3*pairs h ≤ h*(h^2-1) := by
  rw [count]
  have h1 : (h-1)*(h-2) ≤ h^2-1 := by
    cases h with
    | zero => decide
    | succ k =>
      have t := Nat.mul_le_mul_left k (show k-1 ≤ k by omega)
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have eq : (k+1)^2 = k*k+2*k+1 := by grind
      omega
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left h h1
def mag (z : Int) := if z < 0 then -z else z
def mass (xs : List Int) := (xs.map mag).sum
def energy (xs : List Int) := (xs.map (fun z => z*z)).sum
theorem triangle (xs : List Int) : -mass xs ≤ xs.sum ∧ xs.sum ≤ mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons z zs ih =>
    have m : mass (z::zs) = mag z + mass zs := by simp [mass]
    rw [m,List.sum_cons]
    unfold mag
    split <;> omega
theorem row (xs : List Int) :
    max (xs.sum*xs.sum-energy xs) 0 ≤ mass xs*mass xs-energy xs := by
  obtain ⟨lo,hi⟩ := triangle xs
  have t := Int.mul_nonneg (show 0 ≤ mass xs - xs.sum by omega) (show 0 ≤ mass xs + xs.sum by omega)
  have bound : xs.sum*xs.sum ≤ mass xs*mass xs := by
    rw [Int.sub_mul,Int.mul_add,Int.mul_add,Int.mul_comm xs.sum (mass xs)] at t
    omega
  have en : energy xs ≤ mass xs*mass xs := by
    clear lo hi t bound
    induction xs with
    | nil => simp [mass,energy]
    | cons z zs ih =>
      have m : mass (z::zs) = mag z + mass zs := by simp [mass]
      have e : energy (z::zs) = z*z + energy zs := by simp [energy]
      have sq : mag z * mag z = z*z := by unfold mag; split <;> grind
      obtain ⟨l,r⟩ := triangle zs
      have pos : 0 ≤ mag z := by unfold mag; split <;> omega
      have u := Int.mul_nonneg pos (show 0 ≤ mass zs by omega)
      rw [m,e,Int.add_mul,Int.mul_add,Int.mul_add,sq,Int.mul_comm (mass zs) (mag z)]
      omega
  omega
#print axioms rho
#print axioms sharp
#print axioms wrong
#print axioms loose
#print axioms row
theorem cap (xs : List Int) (h : ∀ z ∈ xs, mag z ≤ 5) :
    mass xs ≤ 5*xs.length ∧
    mass xs*mass xs-energy xs ≤ 25*(xs.length:Int)*((xs.length:Int)-1) := by
  induction xs with
  | nil => simp [mass, energy]
  | cons z zs ih =>
    obtain ⟨ha,hb⟩ := ih (fun y hy => h y (List.mem_cons_of_mem z hy))
    have hz := h z (by simp)
    have m : mass (z::zs) = mag z + mass zs := by simp [mass]
    have e : energy (z::zs) = z*z + energy zs := by simp [energy]
    have sq : mag z * mag z = z*z := by unfold mag; split <;> grind
    obtain ⟨lo,hi⟩ := triangle zs
    have ub := Int.mul_le_mul_of_nonneg_right hz (show 0 ≤ mass zs by omega)
    rw [m,e,List.length_cons,Int.natCast_add,Int.natCast_one]
    constructor
    · omega
    · grind
#print axioms cap
def total (f : Nat → Int) : Nat → Int
| 0 => 0
| k+1 => total f k + f k

-- Row k has k slots, corresponding to d = h-k with zeros outside support.
theorem allRows (v : Nat → List Int) (h : Nat)
    (size : ∀ k < h, (v k).length = k)
    (bounded : ∀ k < h, ∀ z ∈ v k, mag z ≤ 5) :
    total (fun k => max ((v k).sum*(v k).sum-energy (v k)) 0) h ≤
    total (fun k => mass (v k)*mass (v k)-energy (v k)) h ∧
    total (fun k => mass (v k)*mass (v k)-energy (v k)) h ≤ 25*(pairs h : Int) := by
  induction h with
  | zero => simp [total,pairs]
  | succ h ih =>
    obtain ⟨p,q⟩ := ih (fun k hk => size k (by omega)) (fun k hk => bounded k (by omega))
    have r := row (v h)
    have t := (cap (v h) (bounded h (by omega))).2
    rw [size h (by omega)] at t
    have e : 25*(h:Int)*((h:Int)-1) = 25*((h*(h-1) : Nat):Int) := by
      cases h with
      | zero => decide
      | succ h => simp [Int.mul_assoc]
    rw [e] at t
    simp only [total,pairs,Int.natCast_add]
    omega
#print axioms allRows
end Ergo
