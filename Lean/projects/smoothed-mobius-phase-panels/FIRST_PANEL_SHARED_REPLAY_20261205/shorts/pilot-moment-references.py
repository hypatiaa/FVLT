"""Generate exact rational targets for aligned early and late Scout pilot shards."""

from sage.all import ComplexBallField, QQ, RealBallField


def moment_centers(lo, hi):
    real = RealBallField(192)
    complex_ball = ComplexBallField(192)
    time = real(QQ(12000701331193) / 4)
    scale = 10**25
    results = [[complex_ball(0) for _ in range(46)] for _ in range(2)]
    for n in range(lo, hi):
        logarithm = real(n).log()
        phase = complex_ball(0, -time * logarithm).exp()
        step = (QQ(7) / 25) * logarithm
        for reflected in range(2):
            sigma = QQ(1 if reflected else 19) / 20
            term = phase * (-sigma * logarithm).exp()
            for k in range(46):
                results[reflected][k] += term
                term *= step / (k + 1)

    def rounded(value):
        shifted = scale * value + QQ(1) / 2
        lower = shifted.lower().floor()
        upper = shifted.upper().floor()
        if lower != upper:
            raise ValueError(f"pilot centre does not round uniquely: {shifted}")
        return int(lower)

    return [[(rounded(z.real()), rounded(z.imag())) for z in row] for row in results]


def lean_array(name, values):
    print(f"private def {name} : Array (ℤ × ℤ) := #[")
    for re, im in values:
        print(f"  ({re}, {im}),")
    print("]")


def main():
    print("""module

public import PanelMomentDisks
public import PanelMoment000001To000513
public import PanelMoment690177To690689
meta import PanelMomentBuilder

set_option maxHeartbeats 0
set_option maxRecDepth 100000

@[expose] public section

open FVLT.PhaseAwarePanels.FirstPanel.SharedShorts
""")
    for label, bounds in (("early", (1, 513)), ("late", (690177, 690689))):
        direct, reflected = moment_centers(*bounds)
        lean_array(label + "Direct", direct)
        lean_array(label + "Reflected", reflected)
    print("""
private def pilotCenter (late reflected imag : Bool) (k : Fin 46) : ℚ :=
  let row := if late then (if reflected then lateReflected else lateDirect)
             else if reflected then earlyReflected else earlyDirect
  let value := row[k.val]!
  ((if imag then value.2 else value.1 : ℤ) : ℚ) / (10^25 : ℚ)

private def earlyPayload : Packed := panelMomentPayload% panelMoment1To513
private def latePayload : Packed := panelMomentPayload% panelMoment690177To690689

private theorem pilotNumericCenters :
    ∀ late r i (k : Fin 46),
      |(if late then latePayload else earlyPayload).rationalMidpoint r i k.val -
        pilotCenter late r i k| ≤ (1/10^22 : ℚ) := by
  intro late r i k
  cases late <;> cases r <;> cases i <;> fin_cases k <;> decide +kernel

#print axioms pilotNumericCenters
""")


if __name__ == "__main__":
    main()
