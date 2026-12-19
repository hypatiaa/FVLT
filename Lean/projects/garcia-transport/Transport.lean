import GarciaBalance

namespace AtlasPairs
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable section

def height (z : ℕ × ℕ) := z.2 / z.1.gcd z.2

theorem common_scale (q r d : ℕ) (hd : 0 < d)
    (hq : d.Coprime q) (hr : d.Coprime r) :
    height (d*q,d*r) = height (q,r) ∧
    pairWeight (d*q,d*r) = (μ d : ℝ)^2 * pairWeight (q,r) := by
  constructor
  · simp only [height, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hd]
  · simp only [pairWeight, isMultiplicative_moebius.map_mul_of_coprime hq,
      isMultiplicative_moebius.map_mul_of_coprime hr]
    push_cast
    ring

theorem route_flip (q t a b : ℕ) (ha : a.Coprime t) (hb : b.Coprime t)
    (h : μ a = -μ b) :
    pairWeight (q,a*t) = -pairWeight (q,b*t) := by
  simp only [pairWeight, isMultiplicative_moebius.map_mul_of_coprime ha,
    isMultiplicative_moebius.map_mul_of_coprime hb, h]
  push_cast
  ring

theorem swap35 (q t : ℕ) (ha : Nat.Coprime 35 t) (hb : Nat.Coprime 37 t) :
    pairWeight (q,35*t) = -pairWeight (q,37*t) := by
  apply route_flip q t 35 37 ha hb
  rw [show (35:ℕ) = 5*7 by decide,
    isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 5 7),
    moebius_apply_prime (by norm_num : Nat.Prime 37),
    moebius_apply_prime (by norm_num : Nat.Prime 5),
    moebius_apply_prime (by norm_num : Nat.Prime 7)]
  norm_num

theorem example_heights :
    (29,35) ∈ highPairs 37 3 ∧ (29,37) ∈ highPairs 37 3 ∧
    height (29,35) = 35 ∧ height (29,37) = 37 := by
  simp only [highPairs, denominatorBand, mem_filter, mem_product, mem_Icc, height]
  decide

/-- Unpaired mass and variation of the external route weights pay for the remainder. -/
theorem transport_bound (N Y : ℕ) (w : ℕ × ℕ → ℝ)
    (L : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × ℕ)
    (hi : Set.InjOn f ↑L) (hd : Disjoint L (L.image f))
    (hs : L ∪ L.image f ⊆ highPairs N Y)
    (hf : ∀ z ∈ L, pairWeight z = -pairWeight (f z)) :
    |∑ z ∈ highPairs N Y, w z * pairWeight z| ≤
    (∑ z ∈ highPairs N Y \ (L ∪ L.image f), |w z * pairWeight z|) +
    ∑ z ∈ L, |w z - w (f z)| * |pairWeight z| := by
  have e : (∑ z ∈ L ∪ L.image f, w z * pairWeight z) =
      ∑ z ∈ L, (w z - w (f z)) * pairWeight z := by
    rw [sum_union hd, sum_image hi, ← sum_add_distrib]
    apply sum_congr rfl
    intro z hz
    rw [hf z hz]
    ring
  conv_lhs => rw [← sum_sdiff hs, e]
  apply (abs_add_le _ _).trans
  apply add_le_add (abs_sum_le_sum_abs _ _)
  simpa only [abs_mul] using
    (abs_sum_le_sum_abs (fun z => (w z - w (f z)) * pairWeight z) L)

/-- A bounded factor exchange cannot touch a large prime, in either direction. -/
def editable (B n : ℕ) : Prop := ∃ a : ℕ, 1 < a ∧ a ≤ B ∧ a ∣ n

theorem locked_prime {B p : ℕ} (hp : Nat.Prime p) (h : B < p) : ¬ editable B p := by
  rintro ⟨a,ha,hb,hd⟩
  rcases (Nat.dvd_prime hp).mp hd with e|e <;> omega

theorem locked_pair {N Y B q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hb : B < q) (hy : Y < r) (hl : N < 2*q) (hlt : q < r) (hu : r ≤ N)
    (hc : q.Coprime 6) (hc' : r.Coprime 6) :
    (q,r) ∈ highPairs N Y ∧ pairWeight (q,r) = 2 ∧
    ¬ editable B q ∧ ¬ editable B r := by
  refine ⟨?_, ?_, locked_prime hq hb, locked_prime hr (by omega)⟩
  · have hg : Nat.gcd q r = 1 := (Nat.coprime_primes hq hr).mpr hlt.ne
    simp only [highPairs, denominatorBand, mem_filter, mem_product, mem_Icc, hg, Nat.div_one]
    exact ⟨⟨⟨⟨hq.pos,by omega⟩,hl,hc⟩,⟨⟨hr.pos,hu⟩,by omega,hc'⟩⟩,hlt,hy⟩
  · simp [pairWeight, moebius_apply_prime hq, moebius_apply_prime hr]

/-- Matched denominator signs disappear. Even an optimal matching pays the band imbalance. -/
theorem matching_cost (N : ℕ) (L : Finset ℕ) (f : ℕ → ℕ)
    (hi : Set.InjOn f ↑L) (hd : Disjoint L (L.image f))
    (hs : L ∪ L.image f ⊆ denominatorBand N)
    (hf : ∀ z ∈ L, μ z = -μ (f z)) :
    bandSum N = ∑ z ∈ denominatorBand N \ (L ∪ L.image f), (μ z : ℝ) := by
  have e : (∑ z ∈ L ∪ L.image f, (μ z : ℝ)) = 0 := by
    rw [sum_union hd, sum_image hi, ← sum_add_distrib]
    apply sum_eq_zero
    intro z hz
    simp [hf z hz]
  unfold bandSum
  conv_lhs => rw [← sum_sdiff hs, e, add_zero]

theorem matching_residual (N Y : ℕ) (L : Finset ℕ) (f : ℕ → ℕ)
    (hi : Set.InjOn f ↑L) (hd : Disjoint L (L.image f))
    (hs : L ∪ L.image f ⊆ denominatorBand N)
    (hf : ∀ z ∈ L, μ z = -μ (f z)) :
    (∑ z ∈ highPairs N Y, pairWeight z) + (N : ℝ) * pairCoefficient Y =
    (∑ z ∈ denominatorBand N \ (L ∪ L.image f), (μ z : ℝ))^2 -
      bandDiagonal N + ((N : ℝ) * pairCoefficient Y -
        ∑ z ∈ actualPairs N Y, pairWeight z) := by
  rw [← matching_cost N L f hi hd hs hf, cube_root_balance_identity]
  ring

/-- Equal external weights remove matched high pairs exactly. -/
theorem high_survivors (N Y : ℕ) (L : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ × ℕ)
    (hi : Set.InjOn f ↑L) (hd : Disjoint L (L.image f))
    (hs : L ∪ L.image f ⊆ highPairs N Y)
    (hf : ∀ z ∈ L, pairWeight z = -pairWeight (f z)) :
    (∑ z ∈ highPairs N Y, pairWeight z) =
      ∑ z ∈ highPairs N Y \ (L ∪ L.image f), pairWeight z := by
  have e : (∑ z ∈ L ∪ L.image f, pairWeight z) = 0 := by
    rw [sum_union hd, sum_image hi, ← sum_add_distrib]
    apply sum_eq_zero
    intro z hz
    rw [hf z hz, neg_add_cancel]
  conv_lhs => rw [← sum_sdiff hs, e, add_zero]

end
end AtlasPairs

