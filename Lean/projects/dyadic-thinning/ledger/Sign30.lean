import Primitive23
open Disp23 ArithmeticFunction
namespace Sign30
theorem small (n : ℕ) (h : 2 ≤ n) (u : n < 35) : c n ≤ 0 := by
  unfold c
  split
  next hc =>
    have t : ∀ i : Fin 35, 2 ≤ i.val → i.val.Coprime 6 → i.val.Prime ∨ i.val = 25 := by decide +kernel
    rcases t ⟨n,u⟩ h hc with hp | he
    · rw [moebius_apply_prime hp]; decide
    · change n = 25 at he
      subst n
      rw [show 25 = 5^2 by decide,moebius_apply_prime_pow (by decide) (by decide)]
      simp
  next => exact le_rfl

theorem scaled (g n : ℕ) (h : 2 ≤ n) (u : n < 35) :
    c (g*n) = c g * (if g.Coprime n then c n else 0) ∧
    (if g.Coprime n then c n else 0) ≤ 0 := by
  rw [product]
  split <;> simp [small n h u]

theorem largeCommon (X n m g : ℕ) (lo : X < 2*n) (lt : n < m)
    (hi : m ≤ X) (hg : X < 35*g) (a : g ∣ n) (b : g ∣ m) : 0 ≤ c n * c m := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  have ij : i < j := lt_of_not_ge fun h => lt.not_ge (Nat.mul_le_mul_left g h)
  have uj : j < 35 := by
    by_contra! h
    have z := Nat.mul_le_mul_left g h
    omega
  have li : 2 ≤ i := by
    by_contra! h
    have a := Nat.mul_le_mul_left g (show i ≤ 1 by omega)
    have t : 2*i ≤ j := by omega
    have z := Nat.mul_le_mul_left g t
    rw [← Nat.mul_assoc, Nat.mul_comm g 2, Nat.mul_assoc] at z
    omega
  obtain ⟨p,q⟩ := scaled g i li (by omega)
  obtain ⟨s,t⟩ := scaled g j (by omega) uj
  rw [p,s,mul_mul_mul_comm]
  exact mul_nonneg (mul_self_nonneg _) (mul_nonneg_of_nonpos_of_nonpos q t)

theorem boundary : 35 < 2*19 ∧ 19%9 + 35%9 = 9 ∧ c 19 * c 35 = -1 := by
  refine ⟨by decide,by decide,?_⟩
  rw [show 35 = 5*7 by decide,product,if_pos (by decide)]
  unfold c
  rw [if_pos (by decide),if_pos (by decide),if_pos (by decide),
    moebius_apply_prime (by decide : Nat.Prime 19),moebius_apply_prime (by decide : Nat.Prime 5),
    moebius_apply_prime (by decide : Nat.Prime 7)]
  decide
#print axioms small
#print axioms scaled
#print axioms largeCommon
#print axioms boundary
end Sign30
