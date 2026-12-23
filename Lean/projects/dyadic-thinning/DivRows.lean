import TwistRows
namespace Garcia.DivRows
open Crt
def omegaCount (n : Nat) :=
  let ds := (List.range (n+1)).filter fun d => d > 1 && n % d == 0
  (ds.filter fun d => !(ds.any fun e => e < d && d%e == 0)).length
theorem signOf (e : Nat) (he : mu e ≠ 0) : mu e = (-1:Int)^omegaCount e := by
  unfold mu at *
  dsimp only at *
  split
  · rename_i h
    rw [ite_eq_left h] at he
    contradiction
  · rfl
theorem parity (e f g a b : Nat) (he : mu e ≠ 0) (hf : mu f ≠ 0)
    (ha : omegaCount e = g+a) (hb : omegaCount f = g+b) :
    mu e * mu f = (-1:Int)^(a+b) := by
  rw [signOf e he,signOf f hf,ha,hb,← Int.pow_add,
    show g+a+(g+b) = 2*g+(a+b) by omega,Int.pow_add,Int.pow_mul]
  simp [Int.one_pow]

-- Exact slice of indexed 49409 at d=17. h certified below.
def q (e : Nat) := (6*49409/(17*e))%72
def active := (List.range 386).filter fun e =>
  mu e != 0 && 17 < e && 385 < 17*e && K (q e) != 0
def position (e : Nat) := (active.filter (· < e)).length
def half (e : Nat) : Int := if position e < active.length/2 then 1 else -1
def term (e f : Nat) := opposed ⟨q e,q f,mu e * mu f * half e * half f⟩
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def composite (n : Nat) := (List.range n).any fun d => d > 1 && n%d == 0
theorem low : ∀ i : Fin 385, mu i.val = 0 ∨ composite i.val = false ∨
    mu i.val = 1 := by decide +kernel
theorem lowPair (e f : Nat) (he : e < 385) (hf : f < 385)
    (ue : mu e ≠ 0) (uf : mu f ≠ 0) (ce : composite e = true)
    (cf : composite f = true) : mu e * mu f = 1 := by
  have a := low ⟨e,he⟩
  have b := low ⟨f,hf⟩
  simp [ue,uf,ce,cf] at a b
  rw [a,b]
  decide
theorem threshold : composite 385 = true ∧ mu 385 = -1 := by decide +kernel
#print axioms lowPair
#print axioms threshold
theorem slice :
    385^2 ≤ 3*49409 ∧ 3*49409 < 386^2 ∧ mu 17 = -1 ∧
    active.length = 104 ∧ 385 ∈ active ∧ 119 ∈ active ∧ 217 ∈ active ∧ 203 ∈ active ∧
    half 385 = -1 ∧ half 217 = -1 ∧ half 119 = 1 ∧ half 203 = 1 := by decide +kernel
theorem collision :
    Nat.gcd 385 119 = 7 ∧ Nat.gcd 217 203 = 7 ∧
    385%6 = 1 ∧ 217%6 = 1 ∧ 119%6 = 5 ∧ 203%6 = 5 ∧
    orbit (385%13) ≠ orbit (119%13) ∧ orbit (217%13) ≠ orbit (203%13) ∧
    Crt.weight (q 385) = -5 ∧ Crt.weight (q 217) = -5 ∧
    Crt.weight (q 119) = 1 ∧ Crt.weight (q 203) = 1 ∧
    term 385 119 = 5 ∧ term 217 203 = -5 := by decide +kernel
#print axioms parity
#print axioms slice
#print axioms collision
end Garcia.DivRows

