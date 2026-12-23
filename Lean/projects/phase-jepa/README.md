# Signed rows, masking and cancellation

Run Lean 4.35.0 with LEAN_PATH set to this directory. Compile each module with `lean -o Name.olean Name.lean` in the order Ergo, Phase, Gap43, Sieve43, Same43, Short43. The logs record selected axiom checks from compilation. The [JEPA tool](../../../tools/fvlt-fourier/phase-jepa) generates finite obligations separately.

For x ≥ 1 use h = ⌊√(3x)⌋, d < e ≤ h and de > h. Weight d and e by Möbius values restricted to numbers coprime to six. Multiply by K(⌊6x/de⌋) as defined in Same43. Remove zeros, take the first floor(m/2) of the remaining m entries in increasing e, and call the two signed half sums L and R. Write Q for the row sum of squares.

* Ergo bounds each coefficient and counts ordered pairs. Phase controls the positive part of B = (L+R)² − Q by the positive part of A = 2L² + 2R² − Q, with empty and singleton rows skipped. Gap43 explains the gap and improves the bound when LR ≤ 0.
* Sieve43 proves simultaneous avoidance of large square factors. Same43 gives recurring fully reinforcing rows under the three explicit weight laws. The identification with restricted Möbius weights is an informal step. It also bounds signed mass given valid lower estimates for the imbalance.
* Short43 proves period 72, |K| ≤ 5 and a 75x budget for at most h rows of entries bounded by five and width m with m² ≤ h. The remaining long rows require a uniform estimate. Independent cancellation remains open.

## Finite trials

[Median split](phase43.json) · [sign refinement](sign43.json) · [same-sign bounds](same_receipt.json) · [independent recount](same.csv)

Each JSON file contains a curated mathematical summary and event hashes. No private ledger is included, so the original chain cannot be rebuilt from these summaries alone. In the same-sign trial LR > 0. The target is the signed sum before clipping. Subtract the squares of the lower endpoints 0, 1, 2, 4, 8, 16 of the observed absolute imbalance bins from the total A, counting each row once. Four predictions were negative. Six observed totals were negative and two were positive. These finite observations, arithmetic input generation and assignment to bins are outside the formal proofs.

## Original Hermes proof modules

[ErgoClip.lean](ErgoClip.lean) proves that clipping loses exactly the smaller of the prediction and the squared difference of the half sums. [ErgoMass.lean](ErgoMass.lean) proves the aggregate signed bound and a sufficient condition for negative mass. The row credits must be bounded above by the squared differences. Both are standalone Lean 4.35.0 modules exported from Ergo's mathematical artifacts with axiom checks appended. The separate [Gap43](Gap43.lean) and [Same43](Same43.lean) developments connect the arguments to lists and hypotheses. No uniform exponent is claimed.
