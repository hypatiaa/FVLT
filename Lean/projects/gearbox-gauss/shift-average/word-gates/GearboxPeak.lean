import GearboxWordBounds

noncomputable section
namespace Ratioque.GearboxGauss.ShiftAverage.WordGates
open Finset Words
variable {M L r : ℕ}

lemma stripe (r d : ℕ) (w : ℝ) :
    (∑ i ∈ range r, ∑ j ∈ range r, if j = i+d then w else 0) = ((r-d : ℕ):ℝ) * w := by
  simp only [sum_ite_eq',mem_range]
  rw [← sum_filter]
  have e : (range r).filter (fun i => i+d < r) = range (r-d) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e,sum_const,card_range,nsmul_eq_mul]

theorem countCaps (M L r : ℕ) (hr : 1 ≤ r) : CountCaps M L r := by
  let a := ((M:ℝ)-1)*((L:ℝ)-1)/(M:ℝ)^2
  let f := fun k : ℕ => ((M:ℝ)-1)^2/(M:ℝ)^(k+3)
  have row (i j : ℕ) (hj : j ∈ range r) :
      cap M L i j = (if j = i+1 then a else 0) +
        ∑ k ∈ range (r-2), if j = i+(k+2) then f k else 0 := by
    have b := mem_range.mp hj
    have eq (k : ℕ) : j = i+(k+2) ↔ i+2 ≤ j ∧ k = j-i-2 := by omega
    by_cases h : i+2 ≤ j
    · have m : j-i-2 < r-2 := by omega
      have ne : j ≠ i+1 := by omega
      simp [eq,h,cap,ne,m,f,show j-i-2+3=j-i+1 by omega]
    · simp [eq,h,cap,a]
  unfold CountCaps
  calc
    _ = ∑ i ∈ range r, ∑ j ∈ range r, ((if j=i+1 then a else 0) +
          ∑ k ∈ range (r-2), if j=i+(k+2) then f k else 0) :=
      sum_congr rfl fun i _ => sum_congr rfl (row i)
    _ = ((r-1:ℕ):ℝ)*a + ∑ k ∈ range (r-2), ((r-(k+2):ℕ):ℝ)*f k := by
      simp only [sum_add_distrib]
      rw [stripe]
      congr 1
      conv_lhs =>
        arg 2
        ext i
        rw [sum_comm]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => stripe r (k+2) (f k)
    _ = B M L r := by
      unfold B
      congr 1
      · rw [Nat.cast_sub hr,Nat.cast_one]; unfold a; ring
      · apply sum_congr rfl
        intro k hk
        have := mem_range.mp hk
        rw [Nat.cast_sub (by omega : k+2 ≤ r)]
        unfold f
        ring

lemma lastMod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a*b-1)%b = b-1 := by
  have e : a*b-1 = (b-1)+(a-1)*b := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right b ha
    simp at this
    omega
  rw [e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]

lemma lastDigit (hm : 0 < M) (hp : 0 < M^r) (i : ℕ) (hi : i < r) :
    digit M (top M r hp).val i = M-1 := by
  have q : 0 < M^(r-i) := by positivity
  have e : (M^r-1)/M^i = M^(r-i)-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul,one_mul,← pow_add,Nat.sub_add_cancel hi.le]
      have : 0 < M^i := by positivity
      omega
    · rw [Nat.sub_add_cancel q,← pow_add,Nat.sub_add_cancel hi.le]
      omega
  unfold digit top
  dsimp only
  rw [e,show r-i = (r-i-1)+1 by omega,pow_succ]
  exact lastMod (by positivity) hm

theorem attains (hl : 2 ≤ L) (hs : M = L^2) (hr : 1 ≤ r) (hp : 0 < M^r) :
    Attains M L r hp := by
  have hm : 0 < M := by rw [hs]; positivity
  have a : (M-1)%L = L-1 := by rw [hs,sq]; exact lastMod (by omega) (by omega)
  unfold Attains turns pairs
  rw [← show (∑ i ∈ range r, ∑ j ∈ range r, cap M L i j) = B M L r from countCaps M L r hr]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [lastDigit hm hp i (mem_range.mp hi), lastDigit hm hp (r-1-j) (by omega)]
  unfold restored cap
  rw [a,Nat.cast_sub (by omega : 1 ≤ M),Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one,sq ((M:ℝ)-1)]

theorem peak (hl : 2 ≤ L) (hs : M = L^2) (hr : 1 ≤ r) : MaxSpec M L r := by
  have hm : 0 < M := by rw [hs]; positivity
  have hp : 0 < M^r := by positivity
  exact max_of_count_and_witness (by omega) hm hp (countCaps M L r hr) (attains hl hs hr hp)

#print axioms countCaps
#print axioms attains
#print axioms peak
end Ratioque.GearboxGauss.ShiftAverage.WordGates
