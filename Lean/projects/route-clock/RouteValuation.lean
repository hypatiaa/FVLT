import Regeneration
namespace RouteValuation
open RouteWitness Regeneration
noncomputable section

def val (a : ℕ) := Real.log a
theorem valuation (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    val (Nat.lcm a b) + val (Nat.gcd a b) = val a + val b := by
  have hx := Nat.lcm_pos ha hb
  have hy := Nat.gcd_pos_of_pos_left b ha
  unfold val
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity),
    ← Nat.cast_mul, mul_comm (Nat.lcm a b), Nat.gcd_mul_lcm,Nat.cast_mul]

theorem strict (a b : ℕ) (ha : 0 < a) (hab : a ∣ b) (hne : a ≠ b) (hb : 0 < b) :
    val a < val b := by
  exact Real.log_lt_log (by positivity) (by exact_mod_cast (Nat.le_of_dvd hb hab).lt_of_ne hne)

theorem no_shift {L : Type*} [PartialOrder L] [OrderTop L] (v : L → ℝ)
    (h : Monotone v) (s : ℝ → L → L) (rank : ℝ)
    (hs : ∀ t a, v (s t a) = v a + t*rank) : rank = 0 := by
  have h1 := h (show s 1 ⊤ ≤ ⊤ from le_top)
  have h2 := h (show s (-1) ⊤ ≤ ⊤ from le_top)
  rw [hs] at h1 h2
  linarith

theorem two_per_prefix {u : List ℕ} (hu : primeWord u) :
    Opp (u.prod*60) (u++[2,2,3,5]) (u++[3,5,2,2]) ∧
    Opp (u.prod*60) (u++[2,3,2,5]) (u++[5,3,2,2]) :=
  ⟨lift seed.1 hu,lift seed.2 hu⟩

theorem protected_pair {u : List ℕ} (hu : primeWord u) :
    let w := [5,2,2] ++ u
    Opp (1200*u.prod) (w++[2,2,3,5]) (w++[3,5,2,2]) ∧
    |arith (clock 1 (w++[2,2,3,5])) - arith (clock 1 (w++[3,5,2,2]))| ≤ 1/2 := by
  intro w
  have hw : primeWord w := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · simp at hp
      rcases hp with rfl|rfl <;> decide
    · exact hu p hp
  have e : w.prod*60 = 1200*u.prod := by simp [w]; ring
  constructor
  · rw [← e]; exact (two_per_prefix hw).1
  · simpa only [w,List.append_assoc] using controlled (u++[2,2,3,5]) (u++[3,5,2,2])
end
end RouteValuation

