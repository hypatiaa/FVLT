import SurvivorBand

namespace VernierFlat.Depth
open Finset
def scale (n : ℕ) := 10000*n*n
def l (n i : ℕ) := 132*n+6*i+1
def r (n i : ℕ) := 162*n+6*i+1

theorem nested {n i j : ℕ} (hi : i < n) (hj : j < n) :
    l n i % 6 = 1 ∧ r n i % 6 = 1 ∧ l n i < r n j ∧
    (i < j → l n i < l n j ∧ r n (n-1-j) < r n (n-1-i)) := by
  unfold l r
  omega

theorem geo {n i : ℕ} (hi : i < n) :
    l n i ∈ zone (scale n) ∧ r n i ∈ zone (scale n) := by
  have h (u : ℕ) (a : 132*n ≤ u) (b : u ≤ 168*n) : u ∈ zone (scale n) := by
    rw [zone, mem_Ioc, Nat.sqrt_lt, Nat.le_sqrt]
    unfold scale
    constructor
    · nlinarith [Nat.mul_le_mul a a]
    · nlinarith [Nat.mul_le_mul b b]
  unfold l r
  exact ⟨h _ (by omega) (by omega), h _ (by omega) (by omega)⟩

theorem cells {n i j : ℕ} (hi : i < n) (hj : j < n) :
    cell (scale n) (l n i) (l n j) = 2 ∧
    cell (scale n) (l n i) (r n j) = 1 ∧
    cell (scale n) (r n i) (l n j) = 1 ∧
    cell (scale n) (r n i) (r n j) = 1 := by
  have hx : 3 ≤ scale n := by unfold scale; nlinarith
  obtain ⟨a,b⟩ := geo hi
  obtain ⟨c,d⟩ := geo hj
  rw [(top _ _ _ hx a c).2, (top _ _ _ hx a d).2, (top _ _ _ hx b c).2, (top _ _ _ hx b d).2]
  have low : scale n*3 < 2*(l n i*l n j) := by
    unfold scale l
    nlinarith
  have high : l n i*l n j ≤ 2*scale n := by
    have p : l n i ≤ 138*n := by unfold l; omega
    have q : l n j ≤ 138*n := by unfold l; omega
    unfold scale
    nlinarith [Nat.mul_le_mul p q]
  have s : 2*scale n < l n i*r n j := by unfold scale l r; nlinarith
  have t : 2*scale n < r n i*l n j := by unfold scale l r; nlinarith
  have u : 2*scale n < r n i*r n j := by unfold scale r; nlinarith
  rw [Nat.mul_comm (scale n) 3] at low
  unfold cut
  split_ifs <;> first | omega | norm_num

def rect (n i j : ℕ) : ℝ :=
  cell (scale n) (l n i) (l n j) - cell (scale n) (l n i) (r n (n-1-j))
  - cell (scale n) (r n (n-1-i)) (l n j) + cell (scale n) (r n (n-1-i)) (r n (n-1-j))

def total (n : ℕ) : ℝ :=
  (∑ i ∈ range n, ∑ j ∈ range n, if i < j then rect n i j else 0)
  - ∑ i ∈ range n, cell (scale n) (l n i) (r n (n-1-i))

theorem exactTotal (n : ℕ) : 2*total n = (n:ℝ)^2-3*n := by
  have h : total n = tri (fun _ => 1) (range n) - n := by
    unfold total tri
    congr 1
    · refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      simp only [mem_range] at hi hj
      have a : n-1-i < n := by omega
      have b : n-1-j < n := by omega
      rw [rect,(cells hi hj).1,(cells hi b).2.1,(cells a hj).2.2.1,(cells a b).2.2.2]
      norm_num
    · calc
        _ = ∑ _i ∈ range n, (1:ℝ) := sum_congr rfl fun i hi =>
          (cells (mem_range.mp hi) (show n-1-i < n by simp at hi; omega)).2.1
        _ = _ := by simp
  have q := triangle (fun _ => 1) (range n)
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at q
  rw [h]
  linarith

theorem defeats (C : ℝ) (hC : 0 ≤ C) (n : ℕ) (hn : 200*C+3 < n) :
    C * Real.sqrt (scale n) < total n := by
  have p : Real.sqrt (scale n) = 100*n := by
    rw [show (scale n : ℝ) = (100*(n:ℝ))^2 by unfold scale; push_cast; ring,
      Real.sqrt_sq (by positivity)]
  rw [p]
  have m : (0:ℝ) < n := by linarith
  nlinarith [exactTotal n,mul_lt_mul_of_pos_right hn m]
end VernierFlat.Depth
namespace VernierFlat.Depth
open Finset
theorem funded {ι : Type} (nodes : Finset ι) (owners : ι → Finset ℕ)
    (x : ℕ) (charges : ι → ℝ) (C : ℝ) (pos : 0 ≤ C)
    (dis : (↑nodes : Set ι).PairwiseDisjoint owners)
    (inc : ∀ i ∈ nodes, owners i ⊆ zone x)
    (paid : ∀ i ∈ nodes, |charges i| ≤ C * (owners i).card) :
    |∑ i ∈ nodes, charges i| ≤ C * Real.sqrt (3*x) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum paid).trans ?_)
  rw [← mul_sum, ← Nat.cast_sum, ← card_biUnion dis]
  apply mul_le_mul_of_nonneg_left _ pos
  have h : nodes.biUnion owners ⊆ zone x := by
    intro d hd
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hd
    exact inc i hi he
  have k := card_le_card h
  rw [zone, Nat.card_Ioc] at k
  have u : (nodes.biUnion owners).card ≤ Nat.sqrt (3*x) := by omega
  have w := (Nat.mul_le_mul u u).trans (Nat.sqrt_le _)
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact_mod_cast w

def tail : List (ℕ × ℤ) := [(37,-1),(41,-1),(43,-1),(47,-1),(59,-1),(61,-1)]
def pair : List (ℕ × ℤ) := [(53,-1),(55,1)]
def price (u v : List (ℕ × ℤ)) (ordered : Bool) : ℤ :=
  (u.map fun i => (v.map fun j => if ordered = true ∧ j.1 ≤ i.1 then 0 else
    i.2*j.2*kernel (7776/(i.1*j.1))).sum).sum
theorem witness : price tail tail true = 21 ∧ price tail pair false = 0 ∧
    price pair pair true = -1 ∧ price (tail ++ pair) (tail ++ pair) true = 20 ∧
    2*(tail ++ pair).length < price tail tail true := by decide +kernel
end VernierFlat.Depth

#print axioms VernierFlat.Depth.nested
#print axioms VernierFlat.Depth.geo
#print axioms VernierFlat.Depth.cells
#print axioms VernierFlat.Depth.exactTotal
#print axioms VernierFlat.Depth.defeats
#print axioms VernierFlat.Depth.funded
#print axioms VernierFlat.Depth.witness
