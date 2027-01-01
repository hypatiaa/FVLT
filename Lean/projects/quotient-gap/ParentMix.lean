import PrimePair
open Finset
namespace ParentMix
variable {ι : Type*} (s : Finset ι) (P D S : ι → ℝ)

theorem floorEnergy (hd : ∀ i ∈ s, P i ^ 2 ≤ D i) :
    (∑ i ∈ s, P i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, D i := by
  have z : (∑ i ∈ s, P i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, P i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) P
  exact z.trans
    (mul_le_mul_of_nonneg_left (sum_le_sum hd) (by positivity))

theorem interference {h : ℝ} (hd : ∀ i ∈ s, P i ^ 2 ≤ D i)
    (hs : ∀ i ∈ s, (S i)^2 ≤ h^2) :
    (∑ i ∈ s, P i)^2 * (∑ i ∈ s, (D i + (S i ^ 2 - D i))) ≤
      ((s.card:ℝ)*h)^2 * ∑ i ∈ s, D i := by
  simp only [show ∀ i, D i + (S i ^ 2 - D i) = S i ^ 2 by intro i; ring]
  have a : (∑ i ∈ s, S i ^ 2) ≤ (s.card:ℝ)*h^2 := by
    simpa using sum_le_sum (f := fun i => S i ^ 2) (g := fun _ => h^2) hs
  calc
    _ ≤ ((s.card:ℝ) * ∑ i ∈ s, D i) * ((s.card:ℝ)*h^2) :=
      mul_le_mul (floorEnergy s P D hd) a (by positivity)
        ((sq_nonneg _).trans (floorEnergy s P D hd))
    _ = _ := by ring

theorem rootMatch (p a b h : ℕ) (hh : p+b ≤ a+h) :
    p - min p a ≤ h := by omega

theorem spacing (n h m q r : ℕ) (hh : (h-1)^3 ≤ n) (hn : 3 ≤ h)
    (hx : n < q*m) (hm : q^2 ≤ m) (hr : q+2 ≤ r) :
    h^2 ≤ r*m - q*m := by
  have a : (h-1)^2 < m := by
    by_contra! z
    have b : q ≤ h-1 := by nlinarith
    have t := Nat.mul_le_mul b z
    nlinarith
  have b : h^2 ≤ 2*m := by
    have u := Nat.sub_add_cancel (show 1 ≤ h by omega)
    nlinarith [show 2 ≤ h-1 by omega]
  have v := Nat.mul_le_mul_right m hr
  rw [add_mul] at v
  omega
#print axioms floorEnergy
#print axioms interference
#print axioms rootMatch
#print axioms spacing
end ParentMix
