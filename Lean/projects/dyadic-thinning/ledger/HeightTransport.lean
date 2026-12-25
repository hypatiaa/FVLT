import SignedBalance
open Finset
namespace SignedBalance

def change (A B : Finset ℕ) (w z : ℕ → V) : V := fun i =>
  (∑ b ∈ A ∩ B, (z b i - w b i)) + (∑ b ∈ B \ A, z b i) - ∑ b ∈ A \ B, w b i

theorem transport (A B : Finset ℕ) (w z : ℕ → V) :
    readout B z = readout A w + change A B w z := by
  funext i
  change (∑ b ∈ B, z b i) = (∑ b ∈ A, w b i) + change A B w z i
  unfold change
  rw [sum_sub_distrib]
  have e := sum_inter_add_sum_sdiff A B (fun b => w b i)
  have f := sum_inter_add_sum_sdiff B A (fun b => z b i)
  rw [inter_comm B A] at f
  omega

def dot (v d : V) := ∑ i, v i * d i
def gain (v d : V) (u u' : ℤ) := u' - u - 2*dot v d - E d
theorem expansion (v d : V) : E (v+d) = E v + 2*dot v d + E d := by
  unfold E dot
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  ring

theorem step (v z d : V) (u u' : ℤ) (h : z = v+d) :
    gain v d u u' = (E v-u) - (E z-u') := by
  rw [h,expansion]
  unfold gain
  ring

theorem telescope (v d : ℕ → V) (u : ℕ → ℤ) (k : ℕ)
    (h : ∀ j < k, v (j+1) = v j + d j) :
    (∑ j ∈ range k, gain (v j) (d j) (u j) (u (j+1))) =
      (E (v 0)-u 0) - (E (v k)-u k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih (fun j hj => h j (by omega)),
      step _ _ _ _ _ (h k (by omega))]
    ring

theorem sufficient (v d : ℕ → V) (u : ℕ → ℤ) (k : ℕ)
    (h : ∀ j < k, v (j+1) = v j + d j)
    (pay : E (v 0)-u 0 ≤ ∑ j ∈ range k, gain (v j) (d j) (u j) (u (j+1))) :
    E (v k) ≤ u k := by
  rw [telescope v d u k h] at pay
  omega
#print axioms transport
#print axioms expansion
#print axioms step
#print axioms telescope
#print axioms sufficient
end SignedBalance
