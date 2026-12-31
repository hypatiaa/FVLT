import RowShadow
open Finset
namespace PrimeRead

theorem exclude (P : Finset ℕ) (p : ℕ) (e : ℕ → ℕ)
    (hp : Nat.Prime p) (hs : ∀ r ∈ P, Nat.Prime r) (h : p ∉ P) :
    ¬ p ∣ ∏ r ∈ P, r^(e r) := by
  induction P using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert r T hr ih =>
    rw [prod_insert hr, hp.dvd_mul]
    rintro (a|a)
    · have u := hp.dvd_of_dvd_pow a
      rcases (Nat.dvd_prime (hs r (mem_insert_self r T))).mp u with b|b
      · exact hp.ne_one b
      · exact h (b.symm ▸ mem_insert_self r T)
    · exact ih (fun i hi => hs i (mem_insert_of_mem hi)) (fun he => h (mem_insert_of_mem he)) a

theorem read (P : Finset ℕ) (p : ℕ) (e f : ℕ → ℕ)
    (hs : ∀ r ∈ P, Nat.Prime r) (hi : p ∈ P)
    (h : (∏ r ∈ P, r^(e r)) = ∏ r ∈ P, r^(f r)) : e p = f p := by
  have hp := hs p hi
  have aux (u v : ℕ → ℕ) (eq : (∏ r ∈ P, r^(u r)) = ∏ r ∈ P, r^(v r)) : u p ≤ v p := by
    by_contra! z
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show v p + 1 ≤ u p by omega)
    rw [← mul_prod_erase _ _ hi,← mul_prod_erase P (fun r => r^(v r)) hi,hd,
        add_assoc,pow_add,mul_assoc] at eq
    have hh := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (v p)) eq
    apply exclude (P.erase p) p v hp (fun i j => hs i (mem_of_mem_erase j)) (notMem_erase _ _)
    rw [← hh]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : 1+d ≠ 0)) _
  exact le_antisymm (aux e f h) (aux f e h.symm)

theorem orient (n p r : ℕ) (hl : n < r*p) (hu : r*p ≤ 7*n/4)
    (hr : r = 1 ∨ 5 ≤ r) :
    (r = 1 → n < p) ∧ (r ≠ 1 → 20*p ≤ 7*n) := by
  constructor
  · intro h
    simpa [h] using hl
  · intro h
    have := Nat.mul_le_mul_right p (hr.resolve_left h)
    omega

theorem margin (n p r : ℕ) (hl : n < r*p) (hu : r*p ≤ 7*n/4)
    (hr : r = 1 ∨ 5 ≤ r) :
    3*(n:ℤ) ≤ (if r = 1 then (1:ℤ) else -1) * (20*(p:ℤ)-10*n) := by
  obtain ⟨a,b⟩ := orient n p r hl hu hr
  split <;> omega

theorem score (S : Finset ℕ) (n : ℕ) (p r : ℕ → ℕ)
    (hl : ∀ i ∈ S, n < r i*p i) (hu : ∀ i ∈ S, r i*p i ≤ 7*n/4)
    (hr : ∀ i ∈ S, r i = 1 ∨ 5 ≤ r i) :
    3*(n:ℤ)*S.card ≤ ∑ i ∈ S, (if r i = 1 then (1:ℤ) else -1) *
      (20*(p i:ℤ)-10*n) := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum (fun i hi => margin n (p i) (r i) (hl i hi) (hu i hi) (hr i hi))

theorem visible (a b q : ℕ) (h : a ≤ b) (hw : b < a+q) (e : a%q = b%q) : a=b := by
  have t := Nat.mod_add_div a q
  have u := Nat.mod_add_div b q
  rcases lt_trichotomy (a/q) (b/q) with f|f|f
  · have := Nat.mul_le_mul_left q (show a/q+1 ≤ b/q by omega)
    rw [Nat.mul_add,mul_one] at this
    omega
  · rw [f] at t
    omega
  · have := Nat.mul_le_mul_left q (show b/q+1 ≤ a/q by omega)
    rw [Nat.mul_add,mul_one] at this
    omega

def trial : List ℕ → ℕ → ℤ
  | [], x => if x = 1 then 1 else -1
  | p::ps, x => if x%p = 0 then
      if (x/p)%p = 0 then 0 else -(trial ps (x/p))
    else trial ps x

def coeff (x : ℕ) : ℤ := trial [5,7,11,13,17,19,23,29,31,37,41,43] x

def lane (a b j : ℕ) : ℤ :=
  (((List.range (b/12+1)).map (fun i => 12*i+j)).filter
    (fun x => a < x && x ≤ b)).map coeff |>.sum

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem first : lane 463 803 1 = 5 ∧ lane 463 803 5 = -2 ∧
    lane 463 803 7 = -6 ∧ lane 463 803 11 = 3 := by decide +kernel

theorem second : lane 1129 1957 1 = -1 ∧ lane 1129 1957 5 = 7 ∧
    lane 1129 1957 7 = 1 ∧ lane 1129 1957 11 = -7 := by decide +kernel

theorem foldSix : lane 1129 1957 1 + lane 1129 1957 7 = 0 ∧
    lane 1129 1957 5 + lane 1129 1957 11 = 0 ∧
    lane 1129 1957 1 - lane 1129 1957 7 = -2 ∧
    lane 1129 1957 5 - lane 1129 1957 11 = 14 := by
  obtain ⟨a,b,c,d⟩ := second
  omega

theorem foldOne : lane 463 803 1 + lane 463 803 7 = -1 ∧
    lane 463 803 5 + lane 463 803 11 = 1 := by
  obtain ⟨a,b,c,d⟩ := first
  omega

theorem sites : 928616/2003 = (463:ℕ) ∧ 2263139/2003 = (1129:ℕ) ∧
    (803*2003:ℕ)^2 ≤ 3*928616^2 ∧ 3*928616^2 < (804*2003:ℕ)^2 ∧
    (1957*2003:ℕ)^2 ≤ 3*2263139^2 ∧ 3*2263139^2 < (1958*2003:ℕ)^2 := by
  decide +kernel

end PrimeRead

#print axioms PrimeRead.exclude
#print axioms PrimeRead.read
#print axioms PrimeRead.orient
#print axioms PrimeRead.margin
#print axioms PrimeRead.score
#print axioms PrimeRead.visible
#print axioms PrimeRead.first
#print axioms PrimeRead.second
#print axioms PrimeRead.foldSix
#print axioms PrimeRead.foldOne
#print axioms PrimeRead.sites
