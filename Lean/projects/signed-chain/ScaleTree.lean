import ScaleSlide
noncomputable section
namespace SignedCut.Scales
open RHConnections.ArithmeticFourierInversion RHConnections.ArithmeticFourierShortBlocks

def power (f : ℕ → ℝ) (x h : ℕ) := (inc f x h)^2 / (h:ℝ)
def loss (f : ℕ → ℝ) (x h k : ℕ) :=
  max 0 (-4 * inc f x h * inc f (x+h) k / ((h:ℝ)+k))

theorem charge (f : ℕ → ℝ) (x h k : ℕ) (hh : 0 < h) (hk : 0 < k) :
    power f x (h+k) + loss f x h k ≤ power f x h + power f (x+h) k := by
  have e : inc f x (h+k) = inc f x h + inc f (x+h) k := by
    unfold inc; rw [Nat.add_assoc]; ring
  unfold power loss
  rw [e,Nat.cast_add,add_max,max_le_iff]
  constructor
  · rw [add_zero]
    field_simp
    nlinarith [sq_nonneg ((k:ℝ)*inc f x h - (h:ℝ)*inc f (x+h) k)]
  · field_simp
    nlinarith [sq_nonneg ((k:ℝ)*inc f x h + (h:ℝ)*inc f (x+h) k)]

/-- Any finite tree of adjacent intervals, with arbitrary positive leaf lengths. -/
inductive Cost (f : ℕ → ℝ) : ℕ → ℕ → ℝ → Prop
  | leaf (x h : ℕ) (hh : 0 < h) : Cost f x h 0
  | join {x h k : ℕ} {l r : ℝ} (hh : 0 < h) (hk : 0 < k)
      (left : Cost f x h l) (right : Cost f (x+h) k r) :
      Cost f x (h+k) (l+r+loss f x h k)

theorem all_scales {f : ℕ → ℝ} (lip : ∀ x h, |inc f x h| ≤ (h:ℝ))
    {x n : ℕ} {cost : ℝ} (tr : Cost f x n cost) :
    power f x n + cost ≤ n := by
  induction tr with
  | leaf x h hh =>
    rw [power,add_zero,div_le_iff₀ (by positivity : (0:ℝ) < h)]
    have e := pow_le_pow_left₀ (abs_nonneg _) (lip x h) 2
    rwa [sq_abs,pow_two (h:ℝ)] at e
  | @join x h k l r hh hk _ _ ih ik =>
    rw [Nat.cast_add]
    linarith [charge f x h k hh hk]

theorem first_channel {x n : ℕ} {cost : ℝ} (tr : Cost (S 1) x n cost) :
    power (S 1) x n + cost ≤ n := by
  refine all_scales ?_ tr
  intro x h
  simpa [inc] using scalar_S_lipschitz 1 x (x+h) (by omega)

theorem sharp_pair (h : ℕ) (hp : 0 < h) (x : ℕ) :
    loss (S 1) x h h =
      max 0 (-(2 * inc (S 1) x h * inc (S 1) (x+h) h)) / (h:ℝ) := by
  let a := inc (S 1) x h
  let b := inc (S 1) (x+h) h
  have eq : -4*a*b/((h:ℝ)+h) = -(2*a*b)/(h:ℝ) := by field_simp; ring
  change max 0 (-4*a*b/((h:ℝ)+h)) = max 0 (-(2*a*b))/(h:ℝ)
  rw [eq]
  rcases le_total 0 (-(2*a*b)) with pos|neg
  · rw [max_eq_right pos,max_eq_right (div_nonneg pos (by positivity))]
  · rw [max_eq_left neg,max_eq_left (div_nonpos_of_nonpos_of_nonneg neg (by positivity)),zero_div]
end SignedCut.Scales
