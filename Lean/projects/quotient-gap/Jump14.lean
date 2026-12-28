import Mathlib

namespace Jump14

theorem unit_residue (a : ℕ) (h : Nat.Coprime a 6) :
    a % 6 = 1 ∨ a % 6 = 5 := by
  have h' : Nat.Coprime (a%6) 6 := by
    unfold Nat.Coprime at *
    rw [Nat.gcd_comm, Nat.gcd_rec] at h
    exact h
  have hlt := Nat.mod_lt a (by decide : 0 < 6)
  generalize a % 6 = r at *
  interval_cases r <;> norm_num [Nat.Coprime, Nat.gcd] at *

theorem jump_window (x D : ℕ) (hd : 6 < D) 
    (hj : 6*x/D < 6*(x+1)/D) :
    let q := 6*(x+1)/D
    q = 6*x/D + 1 ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 6 ∧ q*D = 6*x+i := by
  let q := 6*(x+1)/D
  have pos : 0 < D := by omega
  have h₁ : 6*x < q*D := (Nat.div_lt_iff_lt_mul pos).mp hj
  have h₂ : q*D ≤ 6*(x+1) := Nat.div_mul_le_self _ _
  have h₃ : (6*x/D+1)*D > 6*x :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have he : q = 6*x/D + 1 := by
    change 6*x/D < q at hj
    by_contra hn
    have hh : (6*x/D+1+1)*D ≤ q*D := Nat.mul_le_mul_right D (by omega)
    rw [Nat.succ_mul] at hh
    omega
  exact ⟨he, q*D-6*x, by omega, by omega, (Nat.add_sub_of_le h₁.le).symm⟩

theorem jump_residue (x D q i : ℕ) (hu : Nat.Coprime D 6)
    (h : q*D = 6*x+i) : q%6 = i%6 ∨ (5*q)%6 = i%6 := by
  have eq : (q%6 * (D%6))%6 = i%6 := by
    rw [← Nat.mul_mod, h]
    omega
  rcases unit_residue D hu with a | a
  · rw [a] at eq
    left
    omega
  · rw [a] at eq
    right
    omega

theorem exit_offsets (x D e i : ℕ) (hu : Nat.Coprime D 6) (he : Nat.Coprime e 6)
    (h : e*D = 6*x+i) (lo : 1 ≤ i) (hi : i ≤ 6) :
    i = 1 ∨ i = 5 := by
  have ht := jump_residue x D e i hu h
  have hr := unit_residue e he
  omega

theorem row_change (n t : ℤ) :
    (n+t)^2 - n^2 = t*(2*n+t) := by ring

theorem transfer_energy (a b w : ℤ) :
    (a-w)^2 + (b+w)^2 - (a^2+b^2) = 2*w*(b-a+w) := by ring

theorem height_release (d e K X : ℕ) (hd : 0 < d) (he : 0 < e) (h : d*e ≤ K)
    (hx : 2*K*K ≤ X) : e ≤ X / (d*e) := by
  have hle : e ≤ K := le_trans (Nat.le_mul_of_pos_left e hd) h
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hd he)).mpr
  exact le_trans (Nat.mul_le_mul (show e ≤ 2*K by omega) h) hx

theorem middle_jump :
    (7:ℕ)^2 ≤ 3*17 ∧ 3*18 < (8:ℕ)^2 ∧
    Nat.Coprime (5*7) 6 ∧ 6*17/(5*7) = (2 : ℕ) ∧ 6*18/(5*7) = (3 : ℕ) ∧
    3*(5*7) = (6*17+3 : ℕ) := by decide

theorem loss_cap (n t : ℤ) (hn : 0 ≤ n) :
    |(n+t)^2 - n^2| ≤ |t| * (2*n+|t|) := by
  rw [row_change, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := abs_add_le (2*n) t
  rwa [abs_of_nonneg (by omega : 0 ≤ 2*n)] at h

end Jump14

#print axioms Jump14.middle_jump
#print axioms Jump14.loss_cap

#print axioms Jump14.unit_residue
#print axioms Jump14.jump_window
#print axioms Jump14.jump_residue
#print axioms Jump14.exit_offsets
#print axioms Jump14.row_change
#print axioms Jump14.transfer_energy
#print axioms Jump14.height_release
