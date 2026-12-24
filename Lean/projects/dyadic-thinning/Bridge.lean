import Jumps
open Finset
namespace WindCap
noncomputable section

def stableAt (m t : ℕ) := Nat.gcd t (2*m) = Nat.gcd (t+m) (2*m)
instance (m t : ℕ) : Decidable (stableAt m t) := by unfold stableAt; infer_instance

theorem rowOdd (x d j n : ℕ) (hn : n ∈ layer x d j) : ¬ 2 ∣ d := by
  intro h
  have k := Nat.dvd_gcd h (by decide : 2 ∣ 6)
  rw [(rowUnit x d n j hn).gcd_eq_one] at k
  exact (by decide : ¬ 2 ∣ 1) k

theorem parityGate (m t : ℕ) (e : stableAt m t) : 2 ∣ m := by
  unfold stableAt at e
  have v (a : ℕ) : 2 ∣ Nat.gcd a (2*m) ↔ 2 ∣ a :=
    ⟨fun h => dvd_trans h (Nat.gcd_dvd_left _ _),fun h => Nat.dvd_gcd h (dvd_mul_right _ _)⟩
  have w := v t
  rw [e,v] at w
  omega

def stableCount (m : ℕ) (times : Finset ℕ) (multiplicity : ℕ → ℕ) :=
  ∑ t ∈ times, if stableAt m t then multiplicity t else 0

theorem noStable (x d j n : ℕ) (hn : n ∈ layer x d j) (times : Finset ℕ)
    (mult : ℕ → ℕ) : stableCount d times mult = 0 := by
  apply sum_eq_zero
  intro t _
  exact ite_eq_right (fun h => rowOdd x d j n hn (parityGate d t h))

theorem jumpActive (x r d : ℕ)
    (jump : classStock x 5 6 r d < classStock x 5 6 r (d+1)) :
    (layer x (d+1) 5).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  unfold classStock at jump
  have e : Icc 1 (d+1) = insert (d+1) (Icc 1 d) := by
    ext a
    simp only [mem_insert,mem_Icc]
    omega
  rw [e,sum_insert (by simp)] at jump
  simp [h] at jump

theorem jumpObstruction (x r d : ℕ)
    (jump : classStock x 5 6 r d < classStock x 5 6 r (d+1))
    (times : Finset ℕ) (mult : ℕ → ℕ) (C : ℕ) :
    ¬ 4*C < stableCount (d+1) times mult := by
  obtain ⟨n,hn⟩ := jumpActive x r d jump
  rw [noStable x (d+1) 5 n hn]
  omega

theorem indexedTransfer (x : ℕ)
    (maps : ∀ r < 6, ∀ d, d+1 ≤ ht x →
      classStock x 5 6 r d < classStock x 5 6 r (d+1) →
      ∃ S C p q : ℕ, 0 < p ∧ 0 < q ∧
        p * classStock x 5 6 r (d+1) ≤ q*C ∧ 4*C ≤ S ∧
        q*S ≤ p * classStock x 4 6 r (deadline (d+1) 3)) :
    funded x 5 6 ∧ BaseCharge x 5 := by
  apply jumpLayer x 5 3 (by decide)
  intro r hr d hd j
  obtain ⟨S,C,p,q,hp,_,a,b,c⟩ := maps r hr d hd j
  apply Nat.le_of_mul_le_mul_left _ hp
  change p * (4 * _) ≤ _
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left 4 a).trans (by rw [mul_left_comm];exact (Nat.mul_le_mul_left q b).trans c)

#print axioms jumpObstruction
#print axioms indexedTransfer
end
end WindCap

namespace Apex
noncomputable section
-- Each unit phase multiplies the local complex coordinate. Here we use
-- ordered (real,imaginary) pairs and the positive viewer convention.
abbrev V := ℝ × ℝ
def mul (u v : V) : V := (u.1*v.1-u.2*v.2,u.1*v.2+u.2*v.1)
def bead (z : V) (n : ℝ) : V := ((z.1-1)/n,z.2/n)
def defect (v : V) := v.1^2 + v.2^2
def cubic (y : ℝ) : V := (-1/2,-y)
def binary : V := (-1,0)
-- The first seat has exponent two. All other seats have exponent one.
-- The sum of the remaining seat phases is (-1,0) for a regular polygon.
theorem twelveFamily (y : ℝ) (hy : y^2 = 3/4) (rest : List V)
    (closed : rest.sum = (-1,0)) :
    defect (bead (cubic y) 3 + (rest.map (fun u => mul u (bead binary 2))).sum) = 1/3 := by
  have h (l : List V) : (l.map (fun u => mul u (bead binary 2))).sum = -l.sum := by
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.sum_cons]
      ext <;> simp [mul,bead,binary] <;> ring
  rw [h,closed]
  simp [defect,bead,cubic]
  nlinarith

def threeAxes (z : V) (y : ℝ) : V :=
  bead z 5 + mul (-1/2,y) (bead (cubic y) 3) + mul (-1/2,-y) (bead binary 2)

theorem sevenTwenty (z : V) (hz : -1 ≤ z.1) (y : ℝ) (hy : y^2 = 3/4) :
    3/5 ≤ (threeAxes z y).1 ∧ 9/25 ≤ defect (threeAxes z y) := by
  have a : 3/5 ≤ (threeAxes z y).1 := by
    simp [threeAxes,bead,cubic,mul,binary]
    nlinarith
  exact ⟨a, by unfold defect; nlinarith [sq_nonneg (threeAxes z y).2]⟩
#print axioms twelveFamily
#print axioms sevenTwenty
end
end Apex
