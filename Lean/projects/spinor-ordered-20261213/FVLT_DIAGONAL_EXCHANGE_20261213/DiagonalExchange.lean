import SquarePairing

/-! The diagonal of the 5,7 face. Operators and actual matching certificates
have different types. The relay below reopens a neutral pair at the root. -/
namespace FVLT.Diagonal
open ClippedFaces720720 Windows CofactorLift Matrix Finset
local notation "μ" => ArithmeticFunction.moebius

theorem forbidden (A : Mat Vertex) (h : ∀ i, shift i * A = A * shift i) :
    A 1 2 = 0 ∧ A 2 1 = 0 := by
  constructor
  · rw [← edge_row A 0 0 1 (by decide), h 0, Matrix.mul_apply]
    have hn : ∀ k : Vertex, crystalF 0 k ≠ some 2 := by decide
    simp [shift, hn]
  · rw [← edge_row A 1 0 2 (by decide), h 1, Matrix.mul_apply]
    have hn : ∀ k : Vertex, crystalF 1 k ≠ some 1 := by decide
    simp [shift, hn]

theorem relay_edges :
    crystalF 0 0 = some 1 ∧ crystalF 1 0 = some 2 ∧
    (∀ i, crystalF i 1 ≠ some 2 ∧ crystalF i 2 ≠ some 1) := by decide

/-- The contribution from a single retained input into the common readout. -/
def deposit (X m : ℕ) (d : Vertex) : ℤ :=
  ((μ (divisor d) • pull (addFace d)) * signal X m) 0 15

theorem deposit_eq {X m : ℕ} {d : Vertex} (hm : m.Coprime 5005) (hd : active X m d) :
    deposit X m d = μ (m * divisor d) := by
  rw [deposit, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, pull_top, signal,
    Matrix.smul_apply, smul_eq_mul, active_row hd,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (Nat.Coprime.coprime_dvd_right (divisor_dvd_wheel d) hm)]
  ring

/-- Four distinct terms, ordered by denominator for every positive t. -/
theorem path_order (t : ℕ) (ht : 0 < t) :
    1561*t < 1591*t ∧ 1591*t < 1601*t ∧ 1601*t < 1615*t := by omega

abbrev X₀ : ℕ := 70750000000

theorem path_active (t : ℕ) (lo : 31300000 ≤ t) (hi : t ≤ 31700000) :
    active X₀ (223*t) 2 ∧ active X₀ (1591*t) 0 ∧
    active X₀ (1601*t) 0 ∧ active X₀ (323*t) 1 := by
  simp only [active,X₀,show divisor 2 = 7 from rfl,show divisor 0 = 1 from rfl,
    show divisor 1 = 5 from rfl]
  omega

private theorem prime_mul (p t : ℕ) (hp : Nat.Prime p) (h : t.Coprime p) :
    μ (p*t) = -μ t := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h.symm,
    ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]

theorem path_signs (t : ℕ) (h₁ : t.Coprime 1561) (h₂ : t.Coprime 1591)
    (h₃ : t.Coprime 1601) (h₄ : t.Coprime 1615) :
    μ (1561*t) = μ t ∧ μ (1591*t) = μ t ∧
    μ (1601*t) = -μ t ∧ μ (1615*t) = -μ t := by
  have h (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hc : p.Coprime q) :
      μ (p*q) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
        ArithmeticFunction.moebius_apply_prime hp,ArithmeticFunction.moebius_apply_prime hq]
    norm_num
  have a : μ 1561 = 1 := h 7 223 (by decide) (by norm_num) (by decide)
  have b : μ 1591 = 1 := h 37 43 (by decide) (by decide) (by decide)
  have c : μ 323 = 1 := h 17 19 (by decide) (by decide) (by decide)
  have d : μ 1615 = -1 := by
    change μ (5*323) = -1
    rw [prime_mul 5 323 (by decide) (by decide), c]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h₁.symm,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h₂.symm,
    prime_mul 1601 t (by norm_num) h₃,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h₄.symm,a,b,d]
  simp

theorem relay (t : ℕ) (lo : 31300000 ≤ t) (hi : t ≤ 31700000)
    (ht : t.Coprime 5005) (h₁ : t.Coprime 1561) (h₂ : t.Coprime 1591)
    (h₃ : t.Coprime 1601) (h₄ : t.Coprime 1615) :
    let s7 := deposit X₀ (223*t) 2
    let rP := deposit X₀ (1591*t) 0
    let rN := deposit X₀ (1601*t) 0
    let s5 := deposit X₀ (323*t) 1
    s7 = μ t ∧ s5 = -μ t ∧ rP + rN = 0 ∧ s7 + rN = 0 ∧ rP + s5 = 0 := by
  obtain ⟨a,b,c,d⟩ := path_active t lo hi
  obtain ⟨e,f,g,h⟩ := path_signs t h₁ h₂ h₃ h₄
  dsimp only
  rw [deposit_eq (Nat.coprime_mul_iff_left.mpr ⟨by decide,ht⟩) a,
      deposit_eq (Nat.coprime_mul_iff_left.mpr ⟨by decide,ht⟩) b,
      deposit_eq (Nat.coprime_mul_iff_left.mpr ⟨by decide,ht⟩) c,
      deposit_eq (Nat.coprime_mul_iff_left.mpr ⟨by decide,ht⟩) d,
      show 223*t*divisor 2 = 1561*t by change 223*t*7 = _; omega,
      show 323*t*divisor 1 = 1615*t by change 323*t*5 = _; omega,
      show divisor 0 = 1 from rfl, mul_one, mul_one,e,f,g,h]
  simp

theorem count_relay (k : ℕ) (hk : k ≤ 5186) :
    (5912-k) + (5186-k) + 2*k = 11098 ∧
    ((5186:ℤ)-k) - (5912-k) = -726 := by omega

theorem root_destination :
    X₀ / 2 < (250007:ℕ)^2 ∧ (250007:ℕ)^2 ≤ X₀ ∧
    ((250007:ℕ)^2).Coprime 30030 ∧ μ (250007^2) = 0 := by
  refine ⟨by decide,by decide,by decide,?_⟩
  rw [← not_ne_iff, Probes.spinor]
  intro h
  have hu := h 250007 (by rw [pow_two])
  exact (by decide : ¬ IsUnit (250007 : ℕ)) hu

theorem singleton_read (m : ℕ) (v : Vertex) (ha : active X₀ m v)
    (only : ∀ w, active X₀ m w → w = v) :
    (project X₀ (250007^2) (250007^2) m * signal X₀ m) 0 15 = deposit X₀ m v := by
  rw [project, ite_eq_left rfl, carrier, sum_eq_single v]
  · simp only [ha, ↓reduceIte, deposit]
  · intro w _ hw
    rw [ite_eq_right (fun h => hw (only w h))]
  · simp

theorem corner_masks (t : ℕ) (lo : 31300000 ≤ t) (hi : t ≤ 31700000) :
    (∀ w, active X₀ (223*t) w → w = 2) ∧ (∀ w, active X₀ (323*t) w → w = 1) := by
  have types : ∀ v : Vertex, divisor v = 1 ∨ (divisor v = 5 ∧ v = 1) ∨
      (divisor v = 7 ∧ v = 2) ∨ 11 ≤ divisor v := by decide
  constructor
  · intro w hw
    unfold active X₀ at hw
    rcases types w with h | ⟨h,_⟩ | ⟨_,he⟩ | h
    · rw [h] at hw; omega
    · rw [h] at hw; omega
    · exact he
    · have := Nat.mul_le_mul_left (223*t) h
      omega
  · intro w hw
    unfold active X₀ at hw
    rcases types w with h | ⟨_,he⟩ | ⟨h,_⟩ | h
    · rw [h] at hw; omega
    · exact he
    · rw [h] at hw; omega
    · have := Nat.mul_le_mul_left (323*t) h
      omega

def atSquare (m : ℕ) : ℤ :=
  (project X₀ (250007^2) (250007^2) m * signal X₀ m) 0 15

theorem relay_at_square (t : ℕ) (lo : 31300000 ≤ t) (hi : t ≤ 31700000)
    (ht : t.Coprime 5005) (h₁ : t.Coprime 1561) (h₂ : t.Coprime 1591)
    (h₃ : t.Coprime 1601) (h₄ : t.Coprime 1615) :
    atSquare (223*t) = μ t ∧ atSquare (323*t) = -μ t ∧
    atSquare (1591*t) + atSquare (1601*t) = 0 ∧
    atSquare (223*t) + atSquare (1601*t) = 0 ∧
    atSquare (1591*t) + atSquare (323*t) = 0 := by
  obtain ⟨a,b,c,d⟩ := path_active t lo hi
  obtain ⟨e,f⟩ := corner_masks t lo hi
  have only (m : ℕ) (ha : active X₀ m 0) : ∀ w, active X₀ m w → w = 0 := by
    intro w hw
    have uniq : ∀ v : Vertex, degree v = degree 0 → v = 0 := by decide
    exact uniq w (active_same_degree hw ha)
  unfold atSquare
  rw [singleton_read _ _ a e, singleton_read _ _ b (only _ b),
      singleton_read _ _ c (only _ c), singleton_read _ _ d f]
  exact relay t lo hi ht h₁ h₂ h₃ h₄

#print axioms relay_at_square
#print axioms root_destination
#print axioms singleton_read
#print axioms corner_masks
#print axioms forbidden
#print axioms relay_edges
#print axioms deposit_eq
#print axioms path_order
#print axioms path_active
#print axioms path_signs
#print axioms relay
#print axioms count_relay
end FVLT.Diagonal
