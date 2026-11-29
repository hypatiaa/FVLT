import ZeroDomains
import FourCharacter

namespace ZeroFreeAtlas

open AtlasLog.ConductorFour

theorem chi4_real_zero_gap {c : ℝ} (h : RealGap c) {β : ℝ}
    (hp : 0 < β) (hlt : β < 1) (hz : chi4.LFunction (β : ℂ) = 0) :
    β ≤ 1 - c / Real.log 4 := by
  apply real_zero_distance c h (by decide : 3 ≤ 4) chi4 four_primitive chi4_ne_principal _ hp hlt hz
  intro a
  change ((weight4 a : ℤ) : ℂ).im = 0
  simp

theorem chi4_complex_right_strip (h : RightStrip) {s : ℂ} (hs : 7 / 8 < s.re) :
    chi4.LFunction s ≠ 0 :=
  h 4 chi4 s hs (fun h' => chi4_ne_principal h'.1)

#print axioms chi4_real_zero_gap
#print axioms chi4_complex_right_strip

end ZeroFreeAtlas
