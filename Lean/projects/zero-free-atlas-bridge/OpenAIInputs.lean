import ZeroDomains
import OAI.NumberTheory.SiegelZeros.Conclusions.Theorem
import OAI.NumberTheory.DirichletL.Nonvanishing

namespace ZeroFreeAtlas

theorem upstream_real_gap : ∃ c : ℝ, 0 < c ∧ RealGap c :=
  OAI.SiegelZeros.WeightedTorusJets.exists_absolute_real_zero_gap

theorem upstream_right_strip : RightStrip := by
  intro q _ χ s hs hp
  exact OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re χ hs hp

theorem upstream_zeta_strip : ZetaStrip := by
  intro s hs
  exact OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re hs

end ZeroFreeAtlas
