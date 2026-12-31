import ZoneAlias
open Finset CutTwin
namespace ZoneCube

theorem factor {R : Type} [CommRing R] (z : R) (a h k : ℕ) :
    z^a-z^(a+h)-z^(a+k)+z^(a+h+k) = z^a*(1-z^h)*(1-z^k) := by
  simp only [pow_add]
  ring

theorem moments {R : Type} [CommRing R] (z : R) (a h k q : ℕ)
    (hz : z^q = 1) (hh : q ∣ h) (hk : q ∣ k) (u v : R) :
    (u+v*a)*z^a - (u+v*(a+h:ℕ))*z^(a+h) - (u+v*(a+k:ℕ))*z^(a+k) +
    (u+v*(a+h+k:ℕ))*z^(a+h+k) = 0 := by
  obtain ⟨b,rfl⟩ := hh
  obtain ⟨c,rfl⟩ := hk
  simp only [pow_add,pow_mul,hz,one_pow,Nat.cast_add]
  ring

theorem second (a h k : ℤ) :
    a^2-(a+h)^2-(a+k)^2+(a+h+k)^2 = 2*h*k := by ring

theorem missLeft (n a b : ℕ) (ha : 100*a ≤ 112*n) (hb : 100*b ≤ 133*n) :
    K n a b = 1 := by
  have := Nat.mul_le_mul ha hb
  unfold K
  split <;> nlinarith

theorem missRight (n a b : ℕ) (ha : 100*a ≤ 116*n) (hb : 100*b ≤ 129*n) :
    K n a b = 1 := by
  have := Nat.mul_le_mul ha hb
  unfold K
  split <;> nlinarith

theorem hit (n a b : ℕ) (hn : 0 < n)
    (ha : 115*n ≤ 100*a ∧ 100*a ≤ 116*n) (hb : 132*n ≤ 100*b ∧ 100*b ≤ 133*n) :
    K n a b = 2 := by
  have u := Nat.mul_le_mul ha.2 hb.2
  have v := Nat.mul_le_mul ha.1 hb.1
  have t := Nat.mul_pos hn hn
  have h : 3*n*n < 2*a*b ∧ 2*a*b ≤ 4*n*n := by constructor <;> nlinarith
  simp [K,h]

theorem separated (n : ℕ) (V : Finset ℕ) (f g p q : ℕ → ℤ)
    (h : ∀ a ∈ V, ∀ b ∈ V, f a ≠ 0 → g b ≠ 0 → K n a b = 1+p a*q b) :
    (∑ i ∈ V, f i * row n g V i) =
      (∑ i ∈ V, f i)*(∑ j ∈ V, g j) + (∑ i ∈ V, f i*p i)*(∑ j ∈ V, g j*q j) := by
  simp only [row,sum_mul,mul_sum,← sum_add_distrib]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases a : f i = 0
  · simp [a]
  by_cases b : g j = 0
  · simp [b]
  rw [symmetry n j i, h i hi j hj a b]
  ring

theorem response (n : ℕ) (V : Finset ℕ) (s f g p q : ℕ → ℤ) (m k : ℤ)
    (h : ∀ a ∈ V, ∀ b ∈ V, f a ≠ 0 → g b ≠ 0 → K n a b = 1+p a*q b)
    (hf : ∑ i ∈ V, f i = 0) (hp : ∑ i ∈ V, f i*p i = 2*m)
    (hq : ∑ j ∈ V, g j*q j = 2*k) :
    W n (fun i => s i + f i + g i) V - W n (fun i => s i + f i) V -
    W n (fun i => s i + g i) V + W n s V = 8*m*k := by
  rw [ZoneAlias.polar, separated n V f g p q h,hf,hp,hq]
  ring

end ZoneCube
#print axioms ZoneCube.factor
#print axioms ZoneCube.moments
#print axioms ZoneCube.second
#print axioms ZoneCube.missLeft
#print axioms ZoneCube.missRight
#print axioms ZoneCube.hit
#print axioms ZoneCube.separated
#print axioms ZoneCube.response
