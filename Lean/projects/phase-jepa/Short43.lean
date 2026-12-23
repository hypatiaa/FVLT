import Same43
namespace Same
-- A direct 72-period computation for the actual arithmetic coefficients.
theorem Kperiod (t : Nat) : K (t+72) = K t := by
  have shift (n k : Nat) : F (n+6*k) = F n + 2*k := by unfold F; omega
  have ds (n k : Nat) : D (n+12*k) = D n + 2*(k:Int) := by
    unfold D
    rw [show n+12*k = n+6*(2*k) by omega, shift,
        show (n+6*(2*k))/2 = n/2+6*k by omega,shift]
    omega
  unfold K
  rw [show (t+72)/3 = t/3 + 12*2 by omega, ds,
      show (t+72)/2 = t/2 + 12*3 by omega, ds,
      show (t+72)/6 = t/6 + 12*1 by omega, ds]
  omega

theorem Kbound (t : Nat) : -5 ≤ K t ∧ K t ≤ 5 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < 72
    · have small : ∀ i : Fin 72, -5 ≤ K i.val ∧ K i.val ≤ 5 := by decide +kernel
      exact small ⟨t,h⟩
    · have hv := Kperiod (t-72)
      rw [Nat.sub_add_cancel (by omega)] at hv
      rw [hv]
      exact ih _ (by omega)

theorem rowBudget (v : List Int) (hv : ∀ z ∈ v, -5 ≤ z ∧ z ≤ 5) :
    -5*(v.length:Int) ≤ v.sum ∧ v.sum ≤ 5*(v.length:Int) := by
  induction v with
  | nil => simp
  | cons z vs ih =>
    have := hv z (by simp)
    have h := ih fun t ht => hv t (by simp [ht])
    simp only [List.length_cons,List.sum_cons,Int.natCast_add,Int.natCast_one]
    omega

def mass (v : List Int) := max 0 (v.sum*v.sum - (v.map (fun z => z*z)).sum)
theorem cost (v : List Int) (m : Nat) (len : v.length ≤ m)
    (hv : ∀ z ∈ v, -5 ≤ z ∧ z ≤ 5) : mass v ≤ 25*((m:Int)*m) := by
  have q : ∀ vs : List Int, 0 ≤ (vs.map (fun z => z*z)).sum := by
    intro vs
    induction vs with
    | nil => simp
    | cons z vs ih =>
      simp only [List.map_cons,List.sum_cons]
      by_cases h : 0 ≤ z
      · have := Int.mul_nonneg h h; omega
      · have := Int.mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z by omega)
        rw [Int.neg_mul_neg] at this; omega
  have h := rowBudget v hv
  have hq := q v
  have hn := Int.mul_nonneg (show 0 ≤ 5*(m:Int)-v.sum by omega)
    (show 0 ≤ 5*(m:Int)+v.sum by omega)
  have he : (5*(m:Int)-v.sum)*(5*m+v.sum) = 25*((m:Int)*m)-v.sum*v.sum := by grind
  have := Int.mul_nonneg (show 0 ≤ (m:Int) by omega) (show 0 ≤ (m:Int) by omega)
  unfold mass; omega

theorem shortBudget (vs : List (List Int)) (x h m : Nat)
    (height : h*h ≤ 3*x) (count : vs.length ≤ h) (width : m*m ≤ h)
    (ok : ∀ v ∈ vs, v.length ≤ m ∧ ∀ z ∈ v, -5 ≤ z ∧ z ≤ 5) :
    (vs.map mass).sum ≤ 75*(x:Int) := by
  have total : (vs.map mass).sum ≤ ((vs.length * (m*m) * 25 : Nat):Int) := by
    clear count
    induction vs with
    | nil => simp
    | cons v vs ih =>
      have hv := ok v (by simp)
      have a := cost v m hv.1 hv.2
      have b := ih fun w hw => ok w (by simp [hw])
      simp only [List.length_cons, Nat.succ_mul, Int.natCast_add, Int.natCast_mul, List.map_cons, List.sum_cons] at *
      omega
  have := Nat.le_trans (Nat.mul_le_mul count width) height
  omega
#print axioms Kbound
#print axioms shortBudget
end Same

