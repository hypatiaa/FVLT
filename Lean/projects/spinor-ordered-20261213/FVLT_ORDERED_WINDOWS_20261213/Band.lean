import Ordered
import PrimeCrystal

/-! Robin Miller's FVLT §8.7. The incidence transform makes a clipped spinor
sum an off-diagonal entry of an idempotent. No estimates enter the proof. -/
namespace FVLT.Windows
open ClippedFaces720720 Matrix Finset
def zeta : Mat Vertex := Matrix.of fun i j => if divisor i ∣ divisor j then 1 else 0
def mob : Mat Vertex := Matrix.of fun i j =>
  if divisor i ∣ divisor j then (-1 : ℤ)^(degree i + degree j) else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem incidence : zeta * mob = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [zeta, mob, Matrix.of_apply]
  revert i j
  decide +kernel

instance (X m : ℕ) (i : Vertex) : Decidable (active X m i) := by
  unfold active
  infer_instance

def gate (X m : ℕ) : Mat Vertex :=
  Matrix.diagonal fun i => if active X m i then 1 else 0
def cut (X m : ℕ) := mob * gate X m * zeta

theorem gate_bit (X m : ℕ) : gate X m * gate X m = gate X m := by
  unfold gate
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp_all

theorem cut_bit (X m : ℕ) : cut X m * cut X m = cut X m := by
  unfold cut
  rw [← mul_assoc, ← mul_assoc, mul_assoc (mob * gate X m) zeta mob,
    incidence, mul_one, mul_assoc mob (gate X m) (gate X m), gate_bit]

theorem top_dvd : ∀ v : Vertex, divisor v ∣ divisor 15 := divisor_dvd_wheel
theorem entry (X m : ℕ) : cut X m 0 15 =
    ∑ v : Vertex, if active X m v then ArithmeticFunction.moebius (divisor v) else 0 := by
  unfold cut
  rw [Matrix.mul_apply]
  refine sum_congr rfl ?_
  intro v _
  rw [gate, Matrix.mul_diagonal, divisor_moebius]
  have h : divisor 0 ∣ divisor v := by change 1 ∣ _; exact one_dvd _
  simp only [mob, zeta, of_apply, h, top_dvd, ↓reduceIte, show degree 0 = 0 from rfl,
    zero_add, mul_one]
  split <;> simp

/-- Arithmetic core with its original cofactor and sign. -/
def core (X m : ℕ) : ℤ :=
  ∑ v : Vertex, if active X m v then ArithmeticFunction.moebius (m * divisor v) else 0

theorem core_entry (X m : ℕ) (hm : m.Coprime 5005) :
    core X m = ArithmeticFunction.moebius m * cut X m 0 15 := by
  rw [entry, mul_sum]
  refine sum_congr rfl ?_
  intro v _
  split
  · exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (Nat.Coprime.coprime_dvd_right (divisor_dvd_wheel v) hm)
  · simp

/-- The actual clipped core survives entirely in the two higher window terms. -/
theorem core_window (X m : ℕ) (hm : m.Coprime 5005) (b : ℕ)
    (hb : 2 ≤ b) (hb' : b^3 ≤ 5005) :
    core X m = ArithmeticFunction.moebius m *
      ((w2 divisor b (cut X m) * (6 * cut X m - 3)) 0 15 +
        2 * w3 divisor b (cut X m) 0 15) := by
  rw [core_entry X m hm]
  congr 1
  apply high_entry _ _ _ (cut_bit X m)
  · change b^2 * 1 ≤ 5005
    rw [mul_one]
    exact le_trans (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 3)) hb'
  · change b^3 * 1 ≤ 5005
    simpa

theorem step_commutes : ∀ (i j : Color) (v : Vertex),
    (crystalF i v).bind (crystalF j) = (crystalF j v).bind (crystalF i) := by decide

theorem step_twice : ∀ (i : Color) (v : Vertex), (crystalF i v).bind (crystalF i) = none := by
  decide

#print axioms incidence
#print axioms core_window
#print axioms step_commutes
#print axioms step_twice
end FVLT.Windows
