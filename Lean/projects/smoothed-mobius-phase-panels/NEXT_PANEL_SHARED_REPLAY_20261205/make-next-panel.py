"""Prepare the next half-unit panel from the documented first-panel proof pattern."""

import json
import math
import re
from pathlib import Path

WORK = Path(__file__).resolve().parent
ROOT = WORK.parent
FIRST = ROOT / "FIRST_PANEL_SHARED_REPLAY_20261205"
SAMPLE = ROOT / "FIRST_PANEL_SAMPLE8_20261205"


def read(base, filename):
    return (base / filename).read_text(encoding="utf-8")


def write(filename, content):
    (WORK / filename).write_text(content, encoding="utf-8", newline="\n")


def update_array(content, name, rows, kind="ℤ"):
    array = f"def {name} : Array ({kind} × {kind}) := #[\n"
    array += ",\n".join(f"  ({int(a)}, {int(b)})" for a, b in rows) + "\n]"
    content, count = re.subn(rf"def {name} : Array[^\n]*#\[.*?\n\]", array, content, flags=re.S)
    assert count == 1, name
    return content


def next_namespace(text):
    return text.replace("FVLT.PhaseAwarePanels.FirstPanel", "FVLT.PhaseAwarePanels.NextPanel")


def scaffold():
    write("NextPhasePanel.lean", """import SmoothedMobiusPhasePanels

/-! Geometry of the next half-unit phase panel. -/

noncomputable section
namespace FVLT.PhaseAwarePanels.NextPanel

def height : ℝ := 3000175332800
def center : ℂ := ⟨19 / 20, height - 5 / 4⟩
def scaled (s : ℂ) : ℂ := ((100 / 27 : ℝ) : ℂ) * (s - center)
def q : ℝ := 3 / 8
def folded (a : ℕ → ℂ) (k : ℕ) : ℂ := a k + aliasTail a 36 k
def samplePoint (j : Fin 36) : ℂ :=
  center + (27 / 100 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j.val / 36)

end FVLT.PhaseAwarePanels.NextPanel
""")
    cauchy = next_namespace(read(SAMPLE, "FirstPanelCauchyEnvelope.lean")).replace(
        "import FirstPhasePanel", "import NextPhasePanel").replace(
        "principalThree_firstPanel_outer_norm", "principalThree_nextPanel_outer_norm")
    cauchy = cauchy[:cauchy.index("/-- The first-panel bound")]
    cauchy = cauchy.replace("(hs : ‖s - center‖ ≤ (27 / 100 : ℝ))",
                            "(hs : ‖s - center‖ ≤ (2 / 5 : ℝ))").replace(
        "(by norm_num : (27 / 100 : ℝ) < 18 / 25)", "(by norm_num : (2 / 5 : ℝ) < 18 / 25)")
    write("NextPanelCauchyEnvelope.lean", cauchy + """
#print axioms panelCauchyCoeff_series
end FVLT.PhaseAwarePanels.NextPanel
""")
    dft = next_namespace(read(SAMPLE, "FirstPanelDFT.lean")).replace(
        "import FirstPanelCauchyEnvelope", "import NextPanelCauchyEnvelope").replace(
        "rw [panelCauchyCoeff_series (sample_radius j), sample_scaled]",
        "rw [panelCauchyCoeff_series ((sample_radius j).trans (by norm_num)), sample_scaled]")
    write("NextPanelDFT.lean", dft)
    anchors = next_namespace(read(FIRST, "PanelSampleAnchors.lean")).replace(
        "FirstPanelCauchyEnvelope", "NextPanelCauchyEnvelope").replace(
        "principalThree_firstPanel_outer_norm", "principalThree_nextPanel_outer_norm").replace(
        "panelCosNear%", "nextPanelCosNear%").replace("panelSinNear%", "nextPanelSinNear%")
    old = json.loads(read(FIRST, "PANEL_ANCHOR_REFERENCE.json"))
    rows = [(int(r["anchor"][0]), int(r["anchor"][1]) + 10**48 // 2) for r in old["rows"]]
    write("NextPanelSampleAnchors.lean", update_array(anchors, "coordinates", rows, "ℕ"))
    return rows


def numerical(anchors, data):
    centers = next_namespace(read(FIRST, "PanelReferenceCenters.lean")).replace(
        "import PanelSampleAnchors", "import NextPanelSampleAnchors")
    pairs = {
        "directSumNumerators": "direct_sum", "reflectedSumNumerators": "reflected_sum",
        "eulerNumerators": "euler", "chiNumerators": "chi", "principalNumerators": "principal",
        "directGridNumerators": "direct_grid", "reflectedGridNumerators": "reflected_grid",
    }
    for name, key in pairs.items():
        centers = update_array(centers, name, [r[key] for r in data["rows"]])
    write("NextPanelReferenceCenters.lean", centers)
    chi = next_namespace(read(FIRST, "PanelChiStirling.lean")).replace(
        "import PanelReferenceCenters", "import NextPanelReferenceCenters")
    write("NextPanelChiStirling.lean", chi)
    factors = next_namespace(read(FIRST, "PanelComplexFactors.lean")).replace(
        "import PanelChiStirling", "import NextPanelChiStirling")
    factors = re.sub(r"((?:eulerDiskRow|chiDiskRow) (\d+) )\d+ \d+",
                     lambda m: m[1] + "%d %d" % anchors[int(m[2])], factors)
    write("NextPanelComplexFactors.lean", factors)

    transform = next_namespace(read(SAMPLE, "FirstPanelSampleTransfer.lean")).replace(
        "import FirstPanelDFT", "import NextPanelDFT").replace("19 / 20", "63 / 50")
    transform = transform[:transform.index("private theorem absolute_damped_bound")]
    write("NextPanelSampleTransfer.lean", transform + "end FVLT.PhaseAwarePanels.NextPanel\n")

    budget = next_namespace(read(SAMPLE, "FirstPanelRecordedBudget.lean")).replace(
        "FirstPanelSampleTransfer", "NextPanelSampleTransfer").replace(
        "phaseCosNear%", "nextPhaseCosNear%").replace("phaseSinNear%", "nextPhaseSinNear%")
    principal = [tuple(map(int, r["principal"])) for r in data["rows"]]
    mids = [tuple((a + 25 * 10**9) // (50 * 10**9) for a in row) for row in principal]
    budget = update_array(budget, "sampleNumerators", mids)
    a = budget.index("theorem recordedSampleCenter_zero")
    b = budget.index("private def phaseCenter", a)
    budget = budget[:a] + budget[b:]
    phases = [tuple(map(int, m)) for m in re.findall(r"\((-?\d+), (-?\d+)\)",
              budget.split("def phaseNumerators", 1)[1].split("private def modeCaps", 1)[0])]
    dscale = 36 * 2 * 10**10 * 10**18
    caps = []
    for k in range(1, 36):
        entries = [(a, b, *phases[j*k % 36]) for j, (a, b) in enumerate(mids)]
        x = sum(a*c-b*d for a,b,c,d in entries)
        y = sum(a*d+b*c for a,b,c,d in entries)
        caps.append(math.isqrt((x*x+y*y)*63**(2*k)*10**20 // (dscale**2*50**(2*k)))+1)
    budget = re.sub(r"private def modeCaps : Array ℤ := #\[.*?\n\]", 
                    "private def modeCaps : Array ℤ := #[\n  " + ", ".join(map(str, caps)) + "\n]",
                    budget, flags=re.S)
    budget = budget[:budget.index("/-- The actual recorded midpoints")].replace(
        "72552", "72270").replace("1374408091", str(sum(caps)))
    budget = budget.replace("19 ^ (2*(j.val+1))", "63 ^ (2*(j.val+1))").replace(
        "20 ^ (2*(j.val+1))", "50 ^ (2*(j.val+1))").replace("19 / 20", "63 / 50").replace(
        "19^(2*k)/20^(2*k)", "63^(2*k)/50^(2*k)").replace("19 ^ (2*k)", "63 ^ (2*k)").replace(
        "20 ^ (2*k)", "50 ^ (2*k)").replace("≤ 19/20", "≤ 63/50")
    budget += f"""
theorem actual_modes_bound
    (h : ∀ j, ‖principalThree (samplePoint j) - recordedSampleCenter j‖ ≤ (5/10^6 : ℝ)) :
    (72/100 : ℝ) ≤ ‖sampleDFT 0‖ ∧ ∑ j : Fin 35, ‖dampedMode sampleDFT j‖ ≤ (44/100 : ℝ) := by
  have hcompare (k : Fin 36) : ‖sampleDFT k - modelDFT k‖ ≤ (5/10^6 + 4/10^18 : ℝ) := by
    rw [show sampleDFT k - modelDFT k = (sampleDFT k - candidateDFT recordedSampleCenter k) +
      (candidateDFT recordedSampleCenter k - modelDFT k) by ring]
    exact (norm_add_le _ _).trans (add_le_add (sampleDFT_disk h k) (candidate_model_disk k))
  constructor
  · have hi := norm_sub_norm_le (modelDFT 0) (sampleDFT 0)
    rw [norm_sub_rev] at hi
    linarith [model_anchor_lower, hcompare 0]
  · have hrow (j : Fin 35) : ‖dampedMode sampleDFT j‖ ≤ (caps j : ℝ) / 10^10 +
        (5/10^6 + 4/10^18 : ℝ) * (63/50 : ℝ)^(j.val+1) := by
      have hd : ‖dampedMode sampleDFT j - dampedMode modelDFT j‖ ≤
          (5/10^6 + 4/10^18 : ℝ) * (63/50 : ℝ)^(j.val+1) := by
        rw [dampedMode, dampedMode, ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : 0 ≤ (63/50 : ℝ)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hcompare j.succ) (by positivity)
      linarith [norm_sub_norm_le (dampedMode sampleDFT j) (dampedMode modelDFT j), model_mode_cap j]
    refine (Finset.sum_le_sum (fun j _ => hrow j)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Int.cast_sum, int_cap_total, ← Finset.mul_sum]
    have hweights : ∑ j : Fin 35, (63/50 : ℝ)^(j.val+1) ≤ 15800 := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (63/50 : ℝ)^(j+1)) 35]
      simp_rw [pow_succ]
      rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (63/50 : ℝ) ≠ 1)]
      norm_num
    nlinarith

end FVLT.PhaseAwarePanels.NextPanel
"""
    write("NextPanelRecordedBudget.lean", budget)

    assembly = next_namespace(read(FIRST, "PanelBatchAssembly.lean")).replace(
        "import PanelComplexFactors", "import NextPanelComplexFactors").replace(
        "import FirstPanelRecordedBudget", "import NextPanelRecordedBudget")
    assembly = assembly[:assembly.index("theorem panel_of_shared_disks")]
    assembly = assembly.replace("(1/10^12 : ℝ)", "(1/10^6 : ℝ)").replace(
        "(2/10^12 : ℝ)", "(10001/10^10 : ℝ)").replace(
        "(45/10^13 : ℝ)", "(21/10^7 : ℝ)").replace(
        "(1/10^13 : ℝ)", "(2/10^9 : ℝ)").replace(
        "(1/10^11 : ℝ)", "(49/10^7 : ℝ)").replace(
        "(1/10^10 : ℝ)", "(5/10^6 : ℝ)").replace("‖reflectedDifference j‖ ≤ 10000", "‖reflectedDifference j‖ ≤ 13000").replace(
        "‖zetaModel j‖ ≤ 10000", "‖zetaModel j‖ ≤ 2")
    a = assembly.index("private def recordedNumerators")
    b = assembly.index("private theorem recorded_center", a)
    array = "private def recordedNumerators : Array (ℤ × ℤ) := #[\n"
    array += ",\n".join(f"  ({a}, {b})" for a,b in mids) + "\n]\n\n"
    assembly = assembly[:a] + array + assembly[b:]
    write("NextPanelBatchAssembly.lean", assembly + "end FVLT.PhaseAwarePanels.NextPanel.PanelBatch\n")


if __name__ == "__main__":
    anchors = scaffold()
    data_file = WORK / "NEXT_PANEL_REFERENCE.json"
    if data_file.exists():
        numerical(anchors, json.loads(data_file.read_text(encoding="utf-8")))
