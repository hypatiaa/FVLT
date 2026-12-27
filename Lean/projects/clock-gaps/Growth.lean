import Locked
set_option maxRecDepth 8192
open Finset
namespace Locked
set_option maxHeartbeats 3000000
theorem abundant (C : ℝ) (hc : 0 ≤ C) :
    ∃ (i : ℕ) (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ 2^i ≤ p ∧ p ≤ 2*2^i) ∧
        C*(1.99:ℝ)^i < P.card := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  let g (p : Nat.Primes) := Nat.log 2 p.val
  have sm := (summable_geometric_of_lt_one (r := (1.99:ℝ)/2) (by norm_num) (by norm_num)).mul_left C
  apply summable_of_sum_le (c := ∑' i : ℕ, C*((1.99:ℝ)/2)^i)
  · intro p
    change (0:ℝ) ≤ 1/(p.val:ℝ)
    positivity
  intro u
  rw [← sum_fiberwise_of_maps_to (g := g) (t := u.image g) (fun i hi => mem_image_of_mem _ hi)]
  refine le_trans ?_ (sm.sum_le_tsum (u.image g) (fun _ _ => by positivity))
  apply sum_le_sum
  intro i _
  let v := u.filter fun p => g p = i
  have bounds (p : Nat.Primes) (hv : p ∈ v) : 2^i ≤ p.val ∧ p.val ≤ 2*2^i := by
    rw [← (mem_filter.mp hv).2]
    unfold g
    rw [← pow_succ']
    exact ⟨Nat.pow_log_le_self 2 p.property.ne_zero,(Nat.lt_pow_succ_log_self (by decide : 1<2) p.val).le⟩
  have z := h i (v.image Subtype.val) (by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact ⟨p.property,bounds p hp⟩)
  have img : (v.image Subtype.val).card = v.card := card_image_of_injOn (fun a _ b _ hab => Subtype.ext hab)
  rw [img] at z
  refine le_trans (sum_le_card_nsmul v (fun p => (1:ℝ)/p.val) (1/(2:ℝ)^i) ?_) ?_
  · intro p hp
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (bounds p hp).1
  · rw [nsmul_eq_mul,div_pow,← mul_div_assoc,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right z (by positivity)
#print axioms abundant
theorem choose_bound (m : ℕ) (hm : 6 ≤ m) :
    (m:ℝ)^4 ≤ 384 * (m.choose 4:ℝ) := by
  have w := Nat.pow_sub_le_descFactorial m 4
  rw [Nat.descFactorial_eq_factorial_mul_choose] at w
  have a := Nat.pow_le_pow_left (show m ≤ 2*(m+1-4) by omega) 4
  rw [mul_pow] at a
  norm_num [Nat.factorial] at w a
  exact_mod_cast (show m^4 ≤ 384*m.choose 4 by omega)

theorem ninth (m : ℕ) (hm : 6 ≤ m) (v : ℝ)
    (hv : m * (16*(m.choose 4 : ℝ)^2) ≤ 513*v) :
    (m:ℝ)^9 ≤ 5000000*v := by
  have a := pow_le_pow_left₀ (by positivity) (choose_bound m hm) 2
  have b := mul_le_mul_of_nonneg_left a (show 0 ≤ (m:ℝ) by positivity)
  have pv : 0 ≤ v := by nlinarith only [hv, show 0 ≤ (m:ℝ)*(16*(m.choose 4:ℝ)^2) by positivity]
  nlinarith only [b,hv,pv]
def cost (y : ℕ) (P : Finset ℕ) (U : ℕ → ℕ → Finset ℕ) :=
  ∑ d ∈ P, ∑ n ∈ (Ico (16*y^3) (513*y^3) : Finset ℕ), (n:ℝ)*((U d n).card:ℝ)^2

theorem noUniform (C : ℝ) (hc : 0 ≤ C) (Y : ℕ) :
    ∃ (y : ℕ) (P : Finset ℕ), Y ≤ y ∧ 1024 ≤ y ∧
    (∀ p ∈ P, Nat.Prime p ∧ y ≤ p ∧ p ≤ 2*y) ∧
    ∀ U : ℕ → ℕ → Finset ℕ,
    (∀ d ∈ P, ∀ e ∈ pool P, e ∈ U d (tick (16*y^4) d e) ∨
      ∃ f, f ≠ e ∧ tick (16*y^4) d e = tick (16*y^4) d f ∧ Swap e f) →
    C * (X (16*y^4) : ℝ)^17 < (cost y P U)^16 := by
  let A := (5000000:ℝ)^16 * C * 256^17
  let D := A + 2*(Y:ℝ) + 4096
  have pa : 0 ≤ A := by unfold A; positivity
  have pd : 1 ≤ D := by unfold D; linarith [Nat.cast_nonneg (α:=ℝ) Y]
  obtain ⟨i,P,hp,gt⟩ := abundant D (by linarith)
  let y : ℕ := 2^i
  have bound : P.card ≤ 2*y+1 := by
    have t : P ⊆ range (2*y+1) := fun p h => mem_range.mpr (Nat.lt_succ_of_le (hp p h).2.2)
    simpa using card_le_card t
  have hD : D < P.card := lt_of_le_of_lt (le_mul_of_one_le_right (by linarith : 0 ≤ D)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1.99))) gt
  have hcount : 2*Y+4096 < P.card := by
    unfold D at hD
    exact_mod_cast (show 2*(Y:ℝ)+4096 < P.card by linarith)
  refine ⟨y,P,by omega,by omega,hp,?_⟩
  intro U cov
  have pv : 0 ≤ cost y P U := by unfold cost; positivity
  have v := ninth P.card (by omega) (cost y P U) (primeBand y (by omega) P hp U cov)
  have upper : (X (16*y^4) : ℝ) ≤ 256*(y:ℝ)^8 := by
    have pos : 1 ≤ y^8 := Nat.one_le_pow 8 y (by omega)
    have t : X (16*y^4) ≤ 256*y^8 := by
      unfold X
      rw [show 16*y^4*(16*y^4) = 256*y^8 by ring]
      omega
    exact_mod_cast t
  have b : (y:ℝ)^136 ≤ ((1.99:ℝ)^i)^144 := by
    unfold y
    push_cast
    rw [← pow_mul, Nat.mul_comm i 136, pow_mul, ← pow_mul (1.99:ℝ), Nat.mul_comm i 144, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    have small : (2:ℝ)^17 ≤ (1.99:ℝ)^18 := by norm_num
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity) small 8
  have a : A ≤ D^144 := le_trans (by unfold D; linarith [Nat.cast_nonneg (α:=ℝ) Y] : A ≤ D)
    (le_self_pow₀ pd (by decide))
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 5000000^16)
  calc
    _ ≤ (5000000:ℝ)^16 * (C*(256*(y:ℝ)^8)^17) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) upper _) hc) (by positivity)
    _ = A*(y:ℝ)^136 := by unfold A; ring
    _ ≤ D^144 * ((1.99:ℝ)^i)^144 := mul_le_mul a b (by positivity) (by positivity)
    _ = (D*1.99^i)^144 := (mul_pow _ _ _).symm
    _ < (P.card:ℝ)^144 := pow_lt_pow_left₀ (n:=144) gt (mul_nonneg (le_trans zero_le_one pd) (by positivity)) (by decide)
    _ = ((P.card:ℝ)^9)^16 := by ring
    _ ≤ (5000000*cost y P U)^16 := pow_le_pow_left₀ (by positivity) v _
    _ = _ := mul_pow _ _ _
#print axioms noUniform
end Locked
