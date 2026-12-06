import Sample8Compose
import Sample8ShortSum
import Sample8DirectGrid
import Sample8ReflectedGrid

/-! Translate the paired evaluator disks to the rational-anchor Riemann–Siegel sums. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.Sample8

open Complex Sample8Contour
open FirstSample (rsSum)
open FVLT.PhaseAwarePanels.FirstPanel.Sample8ShortSum

private theorem direct_ordinate_eq : ordinate false = anchor := by
  apply Complex.ext <;> norm_num [ordinate, anchor, sigma, Sample8ShortSum.height, sigmaNumerator, heightNumerator,
    denominator, Enclosure.sfrac_false_div]

private theorem reflected_ordinate_eq : ordinate true = reflectedSample := by
  apply Complex.ext <;> norm_num [ordinate, reflectedSample, sampleHeight, sigma, Sample8ShortSum.height,
    sigmaNumerator, heightNumerator, denominator, Enclosure.sfrac_false_div]

theorem actualBox_of_short_sum_disks (certs : directDisk ∧ reflectedDisk) : actualBox := by
  apply actualBox_of_four_disks
  · simpa only [directDisk, directSumDisk, sumComplex, direct_ordinate_eq, rsSum,
      directSumCenter, directCenter] using certs.1
  · simpa only [reflectedDisk, reflectedSumDisk, sumComplex, reflected_ordinate_eq, rsSum,
      reflectedSumCenter, reflectedCenter] using certs.2
  · exact Grid.direct.certifiedGridDisk
  · exact Grid.reflected.certifiedGridDisk

end FVLT.PhaseAwarePanels.FirstPanel.Sample8
