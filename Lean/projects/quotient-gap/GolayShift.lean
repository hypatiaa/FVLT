import Mathlib

set_option maxHeartbeats 4000000
namespace GolayShift
open ArithmeticFunction Finset

/- Active bits on 5,7,11,13. The two guard columns carry parity and zero. -/
def parity (a : ℕ) : ℕ := (a%2 + a/2%2 + a/4%2 + a/8%2)%2
def columns (a : ℕ) := 4*a + parity a
def blocks (k : ℕ) := (List.range 6).map fun j => (k / 2^j)%2
def weight (a : ℕ) := 4 * (blocks (columns a)).sum

theorem decode (a : ℕ) : columns a / 4 = a := by
  unfold columns parity
  omega

theorem shells :
    ((List.range 16).map weight) = [0,8,8,8,8,8,8,16,8,8,8,16,8,16,16,16] := by
  decide +kernel

theorem linear : (List.range 16).all (fun i => (List.range 16).all (fun j =>
    columns (i ^^^ j) == (columns i ^^^ columns j))) = true := by
  decide +kernel

theorem twistSquare (u : ℤ) (p : ℕ) : ((-1 : ℤ)^p*u)^2 = u^2 := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem complement (a b : ℤ) : (a-b)^2 - (a+b)^2 = -4*a*b := by
  ring

theorem signedTest (S : Finset ℕ) (a b : ℕ → ℤ) (D : ℤ) :
    (∑ i ∈ S, (a i+b i)^2) ≤ 3*D ↔
    (∑ i ∈ S, (a i-b i)^2) + 4*(∑ i ∈ S, a i*b i) ≤ 3*D := by
  have eqn : (∑ i ∈ S, (a i+b i)^2) =
      (∑ i ∈ S, (a i-b i)^2) + 4*(∑ i ∈ S, a i*b i) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by linarith [complement (a i) (b i)]
  rw [eqn]

def bins : List (List ℕ) :=
  [[149,151],[155,157,161,163],[167],[173,179,181],[185,187],[191,193,197,199],
   [203,205],[209,211,215,217],[221,223],[227,229,233,235],[239,241],[247,251]]

def address (d : ℕ) := (if 5 ∣ d then 1 else 0) + (if 7 ∣ d then 2 else 0) +
  (if 11 ∣ d then 4 else 0) + (if 13 ∣ d then 8 else 0)
def sign145 (d : ℕ) : ℤ := if address d = 0 then -1 else 1
def flipped (d : ℕ) : ℤ := (-1)^parity (address d) * sign145 d
def heights : List (List ℕ) :=
  [[10,10],[9,8,10,10],[12],[10,11,10],[10,9],[10,10,12,12],
   [13,12],[15,15,14,14],[12,12],[13,14,13,12],[12,12],[11,11]]
def row145 (d : ℕ) : ℤ := (bins.flatten.map fun e =>
  sign145 e * (if 3*145^2 < 2*d*e ∧ 2*d*e ≤ 4*145^2 then 2 else 1)).sum

theorem partition :
    251^2 ≤ 3*(145:ℕ)^2 ∧ 3*(145:ℕ)^2 < 252^2 ∧
    ((List.range 252).filter fun d => decide (145 < d ∧ Nat.Coprime d 6 ∧
      d ≠ 169 ∧ d ≠ 175 ∧ d ≠ 245)) = bins.flatten ∧ bins.flatten.Nodup ∧
    (bins.zipIdx.all fun p => p.1.all fun d => 16*(d-145)/145 == p.2) = true := by
  decide +kernel

theorem excluded : moebius 169 = 0 ∧ moebius 175 = 0 ∧ moebius 245 = 0 := by
  rw [show (169:ℕ) = 13^2 by decide, show (175:ℕ) = 5^2*7 by decide,
    show (245:ℕ) = 7^2*5 by decide,
    IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius (show Nat.Coprime (5^2) 7 by decide),
    IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius (show Nat.Coprime (7^2) 5 by decide),
    moebius_apply_prime_pow (show Nat.Prime 13 by decide) (by decide),
    moebius_apply_prime_pow (show Nat.Prime 5 by decide) (by decide),
    moebius_apply_prime_pow (show Nat.Prime 7 by decide) (by decide)]
  simp

theorem signs (d : ℕ) (hd : d ∈ bins.flatten) : moebius d = sign145 d := by
  have pair (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hc : Nat.Coprime p q) :
      moebius (p*q) = 1 := by
    rw [IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius hc, moebius_apply_prime hp,
      moebius_apply_prime hq]
    norm_num
  simp [bins] at hd
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact pair 5 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact pair 7 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact pair 5 37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hd with rfl | hd
  · exact pair 11 17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact pair 7 29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hd with rfl | hd
  · exact pair 5 41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hd with rfl | hd
  · exact pair 11 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact pair 5 43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hd with rfl | hd
  · exact pair 7 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hd with rfl | hd
  · exact pair 13 17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact pair 5 47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact moebius_apply_prime (by decide +kernel)
  rcases hd with rfl | hd
  · exact pair 13 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  subst d
  exact moebius_apply_prime (by decide +kernel)

theorem responses :
    (bins.map fun b => b.map row145) = (heights.map fun b => b.map fun h => -(h:ℤ)) ∧
    (bins.flatten.map flipped) = List.replicate 32 (-1) := by
  decide +kernel

def cutEnergy (s : ℕ → ℤ) : ℤ := ((bins.zip heights).map fun pair =>
  ((List.range 15).map fun t => (((pair.1.zip pair.2).map fun x =>
    if t < x.2 then s x.1 else 0).sum)^2).sum).sum

theorem contrast : heights.flatten.sum = 368 ∧ cutEnergy sign145 = 560 ∧
    cutEnergy flipped = 1108 ∧ cutEnergy sign145 ≤ 3 * (heights.flatten.sum : ℤ) ∧
    3 * (heights.flatten.sum : ℤ) < cutEnergy flipped := by
  decide +kernel

theorem threshold : 32*(690:ℤ)-2*560 ≥ 32*690-6*368 ∧
    32*(690:ℤ)-2*1108 < 32*690-6*368 := by
  norm_num

def addressEnergy (s : ℕ → ℤ) : ℤ :=
  ([0,1,2,4,8].map fun j => cutEnergy (fun d => if address d = j then s d else 0)).sum

theorem separate : (bins.flatten.all fun d => [0,1,2,4,8].contains (address d)) = true ∧
    addressEnergy sign145 = 690 ∧ addressEnergy flipped = 690 := by
  decide +kernel

theorem fullContrast :
    32 * addressEnergy sign145 - 2 * cutEnergy sign145 ≥
      32 * addressEnergy sign145 - 6 * (heights.flatten.sum : ℤ) ∧
    32 * addressEnergy flipped - 2 * cutEnergy flipped <
      32 * addressEnergy flipped - 6 * (heights.flatten.sum : ℤ) := by
  rw [separate.2.1, separate.2.2, contrast.1, contrast.2.1, contrast.2.2.1]
  exact threshold

end GolayShift

#print axioms GolayShift.decode
#print axioms GolayShift.shells
#print axioms GolayShift.linear
#print axioms GolayShift.twistSquare
#print axioms GolayShift.complement
#print axioms GolayShift.signedTest
#print axioms GolayShift.partition
#print axioms GolayShift.excluded
#print axioms GolayShift.signs
#print axioms GolayShift.responses
#print axioms GolayShift.contrast
#print axioms GolayShift.threshold
#print axioms GolayShift.separate
#print axioms GolayShift.fullContrast
