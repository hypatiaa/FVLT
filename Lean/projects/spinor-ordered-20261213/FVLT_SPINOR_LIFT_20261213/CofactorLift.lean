import Pad
import Probes

/-! FVLT §8.7. A cofactor lift of the active 5005 crystal.
All widths below use the original denominator, not just the vertex's divisor.
The column-mass identity keeps the projection error when the lift is not conservative. -/
namespace FVLT.CofactorLift
open ClippedFaces720720 Windows Finset Matrix
local notation "μ" => ArithmeticFunction.moebius

variable {ι : Type*}
abbrev Blocks (ι : Type*) := ι → ι → Mat Vertex

def Tight (m : ι → ℕ) : Prop := ∀ i j, m i < 2 * m j

def Narrow (m : ι → ℕ) (A : Blocks ι) : Prop :=
  ∀ i j u v, 2 * (m i * divisor u) ≤ m j * divisor v → A i j u v = 0

def Comm (A : Blocks ι) : Prop := ∀ i j c, shift c * A i j = A i j * shift c

/-- A face in common automatically confines the cofactor range. -/
theorem tight_of_active {m : ι → ℕ} {X : ℕ} {v : Vertex}
    (h : ∀ i, active X (m i) v) : Tight m := by
  intro i j
  have hi := (h i).2
  have hj := (h j).1
  by_contra! hh
  have hl := Nat.mul_le_mul_right (divisor v) hh
  rw [mul_assoc] at hl
  omega

/-- All freedom is in the cofactor matrix. The crystal part is forced to
be the identity on each block, up to the block's integral coefficient. -/
theorem blocks_scalar {m : ι → ℕ} {A : Blocks ι}
    (tight : Tight m) (hn : Narrow m A) (hc : Comm A) (i j : ι) :
    A i j = A i j 0 0 • (1 : Mat Vertex) := by
  apply narrow_pad_scalar _ (hc i j)
  intro u v h
  apply hn
  calc
    _ ≤ 2 * (2 * m j * divisor u) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (tight i j).le)
    _ = m j * (4 * divisor u) := by ring
    _ ≤ m j * divisor v := Nat.mul_le_mul_left _ (by omega)

/-- Lift an integer transfer on cofactor labels to the crystal. -/
def lift (T : ι → ι → ℤ) : Blocks ι := fun i j => T i j • (1 : Mat Vertex)

theorem lift_comm (T : ι → ι → ℤ) : Comm (lift T) := by
  intro i j c
  simp only [lift, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul]

theorem lift_narrow {m : ι → ℕ} (h : Tight m) (T : ι → ι → ℤ) : Narrow m (lift T) := by
  intro i j u v hh
  simp only [lift, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split
  · rename_i e
    subst v
    have hp : ∀ w : Vertex, 0 < divisor w := by decide
    rw [← mul_assoc] at hh
    exact False.elim ((Nat.mul_lt_mul_of_pos_right (h j i) (hp u)).not_ge hh)
  · simp

variable [Fintype ι]

def signal (X m : ℕ) := μ m • cut X m
def mixed (A : Blocks ι) (X : ℕ) (m : ι → ℕ) (i : ι) :=
  ∑ j, A i j * signal X (m j)
def observed (A : Blocks ι) (X : ℕ) (m : ι → ℕ) : ℤ :=
  ∑ i, mixed A X m i 0 15
def mass (A : Blocks ι) (j : ι) := ∑ i, A i j 0 0

theorem row_entry {m : ι → ℕ} {A : Blocks ι}
    (tight : Tight m) (hn : Narrow m A) (hc : Comm A)
    (hp : ∀ i, (m i).Coprime 5005) (X : ℕ) (i : ι) :
    mixed A X m i 0 15 = ∑ j, A i j 0 0 * core X (m j) := by
  rw [mixed, Matrix.sum_apply]
  apply sum_congr rfl
  intro j _
  conv_lhs => rw [blocks_scalar tight hn hc i j]
  rw [smul_mul_assoc, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, signal,
    Matrix.smul_apply, smul_eq_mul, core_entry X (m j) (hp j)]

/-- Exact cost of recovering the original signed sum. A missing column
has full cost, even when an auxiliary output is silent. -/
theorem recovery_defect {m : ι → ℕ} {A : Blocks ι}
    (tight : Tight m) (hn : Narrow m A) (hc : Comm A)
    (hp : ∀ i, (m i).Coprime 5005) (X : ℕ) :
    (∑ j, core X (m j)) - observed A X m =
      ∑ j, (1 - mass A j) * core X (m j) := by
  unfold observed
  simp_rw [row_entry tight hn hc hp X]
  rw [sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [mass, sub_mul, one_mul, sum_mul]

theorem conservative {m : ι → ℕ} {A : Blocks ι}
    (tight : Tight m) (hn : Narrow m A) (hc : Comm A)
    (hp : ∀ i, (m i).Coprime 5005) (h : ∀ j, mass A j = 1) (X : ℕ) :
    observed A X m = ∑ j, core X (m j) := by
  apply Eq.symm
  apply sub_eq_zero.mp
  simpa only [h, sub_self, zero_mul, sum_const_zero] using recovery_defect tight hn hc hp X

/-- A signed cell has one common entry factor. -/
theorem signed_cell {m : ι → ℕ} (hp : ∀ i, (m i).Coprime 5005)
    (X : ℕ) (q : ℤ) (hq : ∀ i, cut X (m i) 0 15 = q) :
    (∑ i, core X (m i)) = (∑ i, μ (m i)) * q := by
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by rw [core_entry X (m i) (hp i), hq i]

#print axioms tight_of_active
#print axioms blocks_scalar
#print axioms lift_narrow
#print axioms lift_comm
#print axioms row_entry
#print axioms recovery_defect
#print axioms conservative
#print axioms signed_cell
end FVLT.CofactorLift
