import Mathlib
namespace WindCap.Collision
open ArithmeticFunction
def pairs : List (ℕ × ℕ) :=
  ((List.range 4).map (· + 4)).flatMap fun d =>
    ((List.range 18).filter fun e => decide (d < e ∧ 17 < d*e ∧ Nat.Coprime (d*e) 6 ∧
      6*((17*17+2)/3)/(d*e) < e)).map fun e => (d,e)
theorem actual : pairs = [(5,11),(5,13),(5,17),(7,11),(7,13),(7,17)] := by decide
def packet (a : ℕ × ℕ) : (ℕ × ℕ) × ℤ :=
  let q := 6*((17*17+2)/3)/(a.1*a.2)
  ((a.1,q),moebius a.1 * moebius a.2)
theorem entries : pairs.map packet =
    [((5,10),1),((5,8),1),((5,6),1),((7,7),1),((7,6),1),((7,4),1)] := by
  rw [actual]
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p17 : Nat.Prime 17 := by decide
  norm_num [packet,moebius_apply_prime p5,moebius_apply_prime p7,moebius_apply_prime p11,
    moebius_apply_prime p13,moebius_apply_prime p17]
def cell (v : (ℕ × ℕ) × ℤ) : ℕ × ℤ :=
  let t := v.1.2 % 72
  (3*min t (71-t) + (if 32 < |v.2| then 0 else if 16 < |v.2| then 1 else 2),
    if t < 36 then v.2 else -v.2)
def energy (ps : List ((ℕ × ℕ) × ℤ)) : ℤ :=
  ((List.range 108).map fun i => (((ps.map cell).filter (fun v => v.1 == i)).map Prod.snd).sum ^ 2).sum
set_option maxHeartbeats 4000000 in
theorem reinforcement :
    ((pairs.map packet).map Prod.fst).Nodup ∧
    ((pairs.map packet).map (fun v => v.2^2)).sum = 6 ∧
    energy (pairs.map packet) = 8 := by
  rw [entries]
  decide +kernel
#print axioms reinforcement
end WindCap.Collision
