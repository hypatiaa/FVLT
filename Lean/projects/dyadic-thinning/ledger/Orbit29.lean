import Ledger28
open Finset ArithmeticFunction
namespace Balance29
def U : Finset ℕ := {1,5,7,11,13,17,19,23,25,29,31,35}
def v (X a : ℕ) := ∑ n ∈ (Paths28.active X).filter (fun n => n % 36 = a), moebius n
def mass (w : ℕ → ℤ) := ∑ a ∈ U, w a
def energy (w : ℕ → ℤ) := ∑ a ∈ U, w a ^ 2
def corr (w : ℕ → ℤ) (u : ℕ) := ∑ a ∈ U, w a * w (u*a%36)
theorem classes (X : ℕ) : mass (v X) = ∑ n ∈ Ioc (X/2) X, Disp23.c n := by
  rw [Paths28.bandSum]
  unfold mass v
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have h := (mem_filter.mp (mem_filter.mp hn).1).2
  have z : n % 6 = 1 ∨ n % 6 = 5 := by
    have aux : ∀ i : Fin 6, Nat.Coprime i.val 6 → i.val = 1 ∨ i.val = 5 := by decide
    apply aux ⟨n%6, Nat.mod_lt _ (by decide)⟩
    change (n%6).Coprime 6
    change Nat.gcd (n%6) 6 = 1
    rw [← Nat.gcd_rec 6 n, Nat.gcd_comm]
    exact h
  have ha : n%36 ∈ U := by simp [U]; omega
  simp [ha]
theorem perm (w : ℕ → ℤ) (a : ℕ) (h : a ∈ U) :
    ∑ u ∈ U, w (u*a%36) = mass w := by
  have aux : ∀ i ∈ U, (U.image (fun u => u*i%36)) = U := by decide +kernel
  have hi := aux a h
  have he := Finset.card_image_iff.mp (congrArg Finset.card hi)
  unfold mass
  exact (sum_image (f:=w) he).symm.trans (by rw [hi])
theorem orbitSquare (w : ℕ → ℤ) : ∑ u ∈ U, corr w u = mass w ^ 2 := by
  unfold corr
  rw [sum_comm,sq]
  conv_rhs => lhs; unfold mass
  rw [sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sum,perm w a ha]
theorem cross (w : ℕ → ℤ) :
    (∑ u ∈ U.erase 1, corr w u) = mass w ^ 2 - energy w := by
  have e : corr w 1 = energy w := by
    unfold corr energy
    apply sum_congr rfl
    intro a ha
    have h : a < 36 := by simp [U] at ha; omega
    rw [one_mul,Nat.mod_eq_of_lt h,sq]
  have g := orbitSquare w
  rw [← add_sum_erase _ _ (show 1 ∈ U by decide),e] at g
  omega
#print axioms classes
#print axioms perm
#print axioms orbitSquare
#print axioms cross
end Balance29
