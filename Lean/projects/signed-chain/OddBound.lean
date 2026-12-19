import OddSieve
noncomputable section
namespace SignedCut.Scales.Sieve
open RHConnections.ArithmeticFourierInversion RHConnections.ArithmeticFourierShortBlocks
open SignedCut.Scales.Dilation

def primesTo (X : ℕ) := ((Finset.range (X+1)).filter fun p => p.Prime ∧ p^2 ≤ X).toList
def target (x h : ℕ) := oddSet (2*x) (2*h)
def survivors (x h : ℕ) := rest (primesTo (2*x+2*h)) (target x h)
def mainTerm (x h : ℕ) := lower (primesTo (2*x+2*h)) (target x h) -
  ((survivors x h).card : ℝ)

theorem remainder (x h : ℕ) (hx : 0 < x) :
    let O := inc (S 1) (2*x) (2*h) - inc (E 2) (2*x) (2*h)
    0 ≤ O - mainTerm x h ∧ O - mainTerm x h ≤ (h:ℝ)/x := by
  let X := 2*x+2*h
  have hp : ∀ p ∈ primesTo X, Nat.Prime p := by
    intro p hp
    simp only [primesTo, Finset.mem_toList, Finset.mem_filter] at hp
    exact hp.2.1
  have cover : ∀ p : ℕ, p.Prime → p^2 ≤ X → p ∈ primesTo X := by
    intro p pp sq
    simp only [primesTo, Finset.mem_toList, Finset.mem_filter, Finset.mem_range]
    exact ⟨by nlinarith [pp.two_le],pp,sq⟩
  have sub : survivors x h ⊆ Finset.Ioc (2*x) X := by
    intro n hn
    exact (Finset.mem_filter.mp ((survives _ _ _).mp hn).1).1
  have prime : ∀ n ∈ survivors x h, Nat.Prime n := by
    apply prime_rest (primesTo X) (target x h) X _ cover
    intro n hn
    obtain ⟨l,u⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    exact ⟨by omega,u⟩
  have eq : mass (survivors x h) + ((survivors x h).card:ℝ) =
      ∑ n ∈ survivors x h, (n:ℝ)⁻¹ := by
    unfold mass
    have ec : ((survivors x h).card:ℝ) = ∑ _n ∈ survivors x h, (1:ℝ) := by simp
    rw [ec,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have en := Neighbor.pp n 0 (prime n hn)
    have pos : (0:ℝ) < n := by exact_mod_cast (prime n hn).pos
    rw [show n^(0+1) = n by simp] at en
    rw [en]
    field_simp
    ring
  have size := Finset.card_le_card sub
  rw [Nat.card_Ioc] at size
  have size' : ((survivors x h).card : ℝ) ≤ 2*h := by
    exact_mod_cast show (survivors x h).card ≤ 2*h by omega
  dsimp only
  rw [odd_eq,show oddSet (2*x) (2*h) = target x h from rfl, decomposition _ hp]
  unfold mainTerm

  constructor
  · have non : 0 ≤ ∑ n ∈ survivors x h, (n:ℝ)⁻¹ := by positivity
    unfold X at *
    unfold survivors at *
    linarith
  · have bound : (∑ n ∈ survivors x h, (n:ℝ)⁻¹) ≤ (h:ℝ)/x := by
      calc
        _ ≤ ∑ _n ∈ survivors x h, (2*(x:ℝ))⁻¹ := by
          apply Finset.sum_le_sum
          intro n hn
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Finset.mem_Ioc.mp (sub hn)).1.le)
        _ = ((survivors x h).card:ℝ) / (2*x) := by simp [div_eq_mul_inv]
        _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    unfold X at *
    unfold survivors at *
    linarith
def model (x h t : ℕ) := mainTerm (2^t*x) (2^t*h)

theorem residual_cost (x h t : ℕ) (hx : 0 < x) :
    A 2 x h t * (A 2 x h (t+1) - B 2 x h (t+1) - model x h t) ≤
      (A 2 x h t)^2 / 8 + 2*((h:ℝ)/x)^2 := by
  have e := remainder (2^t*x) (2^t*h) (by positivity)
  dsimp only at e
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    mul_div_mul_left _ _ (by positivity : (2:ℝ)^t ≠ 0)] at e
  unfold A B model
  rw [pow_succ',Nat.mul_assoc,Nat.mul_assoc 2 (2^t) h]
  generalize inc (S 1) (2 * (2 ^ t * x)) (2 * (2 ^ t * h)) -
    inc (E 2) (2 * (2 ^ t * x)) (2 * (2 ^ t * h)) -
    mainTerm (2^t*x) (2^t*h) = z at *
  have sq := pow_le_pow_left₀ e.1 e.2 2
  nlinarith [sq_nonneg (inc (S 1) (2^t*x) (2^t*h) - 4*z)]

theorem scale_bound (x h n : ℕ) (hx : 0 < x) :
    (∑ t ∈ Finset.range n, A 2 x h t * A 2 x h (t+1)) ≤
      (∑ t ∈ Finset.range n, A 2 x h t * model x h t) +
      (B 2 x h 0)^2 - (B 2 x h n)^2 -
      (∑ t ∈ Finset.range n, (A 2 x h t)^2)/8 + n*(2*((h:ℝ)/x)^2) := by
  have e := compensation Nat.prime_two x h n
  rw [show c 2 = 1/2 by norm_num [c]] at e
  rw [add_sub_assoc,← e, Finset.sum_div, show (n:ℝ)*(2*((h:ℝ)/x)^2) =
    ∑ _t ∈ Finset.range n, 2*((h:ℝ)/x)^2 by simp]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun t _ => by linarith [residual_cost x h t hx]
end SignedCut.Scales.Sieve
