import DensityBand

namespace CrossProbe

theorem tile (a b c d : ℝ) :
    a*c + a*d + b*c + 2*b*d = (a+b)*(c+d) + b*d := by
  ring

theorem balanced (a b c d : ℝ) (ha : a+b = 0) (hc : c+d = 0) :
    2*(a*c + a*d + b*c + 2*b*d) = 2*b*d := by
  rw [tile, ha, hc]
  ring

theorem localCost (a b c d e : ℝ) (ha : |a| ≤ e) (hb : |b| ≤ e)
    (hc : |c| ≤ e) (hd : |d| ≤ e) :
    |a*c + a*d + b*c + 2*b*d| ≤ 5*e^2 := by
  rw [tile]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have t := (abs_add_le a b).trans (add_le_add ha hb)
  have u := (abs_add_le c d).trans (add_le_add hc hd)
  have he := (abs_nonneg a).trans ha
  have h := mul_le_mul t u (abs_nonneg _) (by positivity)
  have k := mul_le_mul hb hd (abs_nonneg _) he
  nlinarith

theorem contrast (m w a b c d : ℝ) :
    (w+a+c+2*(2*m)*(2*m)) - (w+a+d+2*(2*m)*(-2*m))
    - (w+b+c+2*(-2*m)*(2*m)) + (w+b+d+2*(-2*m)*(-2*m))
    = 32*m^2 := by
  ring

theorem peak (m a b c d Z : ℝ) (h : a-b-c+d = 32*m^2)
    (ha : |a| ≤ Z) (hb : |b| ≤ Z) (hc : |c| ≤ Z) (hd : |d| ≤ Z) :
    8*m^2 ≤ Z := by
  rw [abs_le] at ha hb hc hd
  linarith

theorem transfer (m a b c d Z E : ℝ) (h : a-b-c+d = 32*m^2)
    (f g : Fin 4 → ℝ) (hf : f 0 = a ∧ f 1 = b ∧ f 2 = c ∧ f 3 = d)
    (he : ∀ i, |f i - g i| ≤ E) (hz : ∀ i, |g i| ≤ Z) :
    8*m^2 - E ≤ Z := by
  have t (i : Fin 4) : |f i| ≤ Z + E := by
    have y := (abs_add_le (g i) (f i-g i)).trans (add_le_add (hz i) (he i))
    simpa using y
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hf
  linarith [peak _ _ _ _ _ _ h (t 0) (t 1) (t 2) (t 3)]

end CrossProbe
#print axioms CrossProbe.tile
#print axioms CrossProbe.balanced
#print axioms CrossProbe.localCost
#print axioms CrossProbe.contrast
#print axioms CrossProbe.peak
#print axioms CrossProbe.transfer
