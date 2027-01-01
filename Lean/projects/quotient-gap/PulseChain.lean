import Pulse
namespace Pulse
open GramLift Finset
noncomputable section

def value (n : ℕ) (h : ℝ) := Q n (pulse n h) (pulse n h)
def bill (n : ℕ) (h : ℝ) := h * mass n (pulse n h)
variable (n : ℕ) {h k : ℝ}

theorem mixed (hh : 0 < h) (hk : 0 < k) (g : ℕ → ℝ) :
    |Q n g (pulse n h) - Q n g (pulse n k)| ≤ mass n g * (4*h+4*k) := by
  have e : Q n g (pulse n h) - Q n g (pulse n k) =
      Q n g (err n k) - Q n g (err n h) := by
    have a := splitQ n h g
    have b := splitQ n k g
    rw [symm n (pulse n h) g,symm n (err n h) g] at a
    rw [symm n (pulse n k) g,symm n (err n k) g] at b
    linarith
  rw [e]
  apply (abs_sub _ _).trans
  linarith [cross n hh g,cross n hk g]

theorem changeCost (hh : 0 < h) (hk : 0 < k) :
    |value n h - value n k| ≤
    (mass n (pulse n h) + mass n (pulse n k)) * (4*h+4*k) := by
  let u := Q n (pulse n h) (pulse n k)
  apply (abs_sub_le (value n h) u (value n k)).trans
  rw [add_mul]
  apply add_le_add (mixed n hh hk (pulse n h))
  unfold u value
  rw [symm n (pulse n h) (pulse n k)]
  exact mixed n hh hk _

theorem doubleCost (hh : 0 < h) :
    |value n h - value n (2*h)| ≤ 12*bill n h + 6*bill n (2*h) := by
  apply (changeCost n hh (show 0 < 2*h by positivity)).trans
  unfold bill
  exact le_of_eq (by ring)

theorem chain (J : ℕ) :
    |H n 1 1 - value n (2^J)| ≤ 8*mass n f +
      ∑ j ∈ range J, (12*bill n (2^j) + 6*bill n (2^(j+1))) := by
  induction J with
  | zero => simpa [value] using transfer n (show (0:ℝ) < 1 by norm_num)
  | succ j ih =>
    rw [sum_range_succ,← add_assoc,pow_succ']
    exact (abs_sub_le _ (value n (2^j)) _).trans
      (add_le_add ih (doubleCost n (by positivity)))
end
#print axioms mixed
#print axioms changeCost
#print axioms doubleCost
#print axioms chain
end Pulse
