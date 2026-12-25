# From signed blocks to certified clock signs

Pairing packets inside each block and phase preserves the width calculation. A global signed sum alone loses that information. Row parity reverses on odd edits, but packet signs also depend on the clock and inner sum. Opposite signs can still have unequal magnitudes. These results leave positive slot allocation and uniform cancellation open.

## Lean modules and kernel replay

In reading order, with Lean 4.35.0 replay logs from Nucleus.

- [BlockGrid](BlockGrid.lean) · [replay](BlockGrid.log)
- [PacketParity](PacketParity.lean) · [replay](PacketParity.log)
- [DirectGrid](DirectGrid.lean) · [replay](DirectGrid.log)
- [PhaseCut](PhaseCut.lean) · [replay](PhaseCut.log)
- [ClockSign](ClockSign.lean) · [replay](ClockSign.log)
- [SignLimits](SignLimits.lean) · [replay](SignLimits.log)
- [PartialOccupation](PartialOccupation.lean) · [replay](PartialOccupation.log)
- [MobiusMode](MobiusMode.lean) · [replay](MobiusMode.log)
- [StopRule](StopRule.lean) · [replay](StopRule.log)
- [CapacityPool](CapacityPool.lean) · [replay](CapacityPool.log)

## Partial sieve and finite comparison

Use X = ceil(h²/3), squarefree rows coprime to 6 in [h/20,h/8] with residues 1 through 8 modulo 101 and clocks 12 through 96. No magnitude filter. Retain empty clocks. Resolve by stripping through 41 as in Occupation. For b=a r with r unresolved, μ(a) is known. Repeated small primes give zero. For each represented a count p q with a p q in the interval, p prime at least 43, q at least p coprime to 6. The quotient counts use floor differences. No primality test on q. Every composite r contributes at least its least-factor witness. Squares are allowed and duplicate candidates only enlarge the bound.

Old limits are S ± U. Count all stripped unresolved originals as possible composites plus the a=1 capacity for C. The improved upper endpoint is S−U+2 min(C,U). For stripped-sign populations P,N and their respective pooled capacities cp,cn center at B=S−P+N. Use [B−2 min(cn,N), B+2 min(cp,P)]. Require strict separation from zero.

| h | clocks | empty | zero incl empty | old | composite | parity | extra negative | extra positive | parity abstain |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|30011|4505|586|793|124|413|417|289|4|4088|
|90001|13855|1949|2290|0|2|4|2|2|13851|
|210011|32130|4503|5079|0|1|1|1|0|32129|

Every old certificate also passed composite, every composite also passed parity. Zero wrong signs. Both stripped signs occurred together on 2804, 11903 and 27626 clocks. These finite samples do not give a uniform estimate.

The stratified rule certified 422 of 50,490 clocks against 124 for the original interval and 416 for the composite bound. It abstained on 50,068. Coverage fell sharply with height. Computing all intervals took longer than a full sieve in these runs.

The Lean proofs cover the least-factor injection, candidate enumeration, interval arithmetic and strict sign tests under their stated hypotheses. The numerical rows, partition implementation and optimized counts are external computational checks. No uniform cancellation estimate follows.
