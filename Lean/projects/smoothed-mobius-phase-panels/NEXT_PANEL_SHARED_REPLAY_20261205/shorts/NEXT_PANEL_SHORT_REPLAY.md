# Next-panel short sums from the first moment certificate

Scout compiled `FVLT.PhaseAwarePanels.NextPanel.PanelBatch.next_short_sum_disk` and independently replayed all 34 declarations in its target module. The theorem certifies the direct and reflected short sums at all 36 anchors. It uses the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The next centre is `19/20+i(H−5/4)`. The distance from either of the first moment centres to its corresponding next-panel anchor is at most `39/50`. The two centres differ vertically by one half-unit, and reflection preserves the offset norm. The short-sum cutoff remains 691,008.

The old coefficient disks have a uniform radius of `1e−17`. Evaluating all 46 monomials at offset `.77` and scale `.28` would amplify this error bound to about 925. The new proof instead uses a Chebyshev polynomial of degree 22 on the real logarithm interval. It needs only the first 23 old moment disks for each centre. The same prior moment archive supplies both sides.

For `ℓ=log n`, put `x=4ℓ/27−1` and `z=−27δ/4`. The proof shows `0≤ℓ≤27/2`, hence `|x|≤1`. Let `S` be the 46-term exponential polynomial. The next power is obtained from the old power by multiplying by `exp(z·(1+x))`. The proof expands `S(z x)` in Chebyshev polynomials and retains degrees 0 through 22. The replacement of `exp(z·(1+x))` by `S(z)S(z x)` costs at most `1e−20` per term. For the discarded modes, each Chebyshev polynomial has absolute value at most one. The remaining polynomial is evaluated in the original scaled logarithm variable using the verified integer coefficient recurrence.

The exact Gaussian-integer check gives a combined error of at most `9e−7` at each of the 72 short sums. This includes the omitted Chebyshev modes, old moment uncertainty, and distance to the existing next-panel reference centre. Adding the analytic exponential error gives a short-sum disk of radius `1e−6`. The rational centres are the original next-panel constants.

The same sample circle of radius `27/100` geometrically covers the half-unit rectangle with left edge `σ=.85`. The left edge permitted by circle coverage alone is `19/20−√(13/1250)`, approximately `.8480196`. A proposed larger rectangle needs its own projected lower-bound certificate. Going further left at this height width also requires a larger sampling disk or an argument valid beyond the current radius.

## Reproduction

The proof sources in this directory compile against the existing compact next-panel anchor/reference modules and the independently replayed first-panel moment module. The arithmetic driver generates twelve three-anchor blocks to bound kernel memory, then assembles their exact budget theorem.

```bash
stage=/home/saphir/next_panel_shorts_20261205.4lzh2ffn
next=/home/saphir/next_panel_shared_replay_20261205.ZFEhZ2SO.compact
first=/home/saphir/first_panel_shared_replay_20261205.eSZI5IkN.compact
moments=/home/saphir/first_panel_moments_20261205.MGZDlM0p
first_base=/home/saphir/first_sample_compact_bridge_20261205.ywENSUuV
legacy=/home/saphir/first_sample_contour_20261205.6XEjl6VR/olean
library="$HOME/rule30_theorem_library/v36"
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
cd "$stage"
export PATH="$bin:$PATH"
export LEAN_PATH="$stage:$next:$first:$moments:$first_base:$legacy:$(find "$library/.lake/packages" -type d -path '*/.lake/build/lib/lean' -printf '%p:' | sed 's/:$//')"
for m in NextPanelChebCos NextPanelChebData NextPanelChebApprox NextPanelChebCast NextPanelChebShifted NextPanelChebMomentModel; do
  lean -j1 -o "$m.olean" "$m.lean"
done
python3 build-next-panel-cheb-budget.py --dir "$PWD" --lean "$bin/lean" --size 3
lean -j1 -o NextPanelShortFinal.olean NextPanelShortFinal.lean
for m in NextPanelChebBudget NextPanelChebMomentModel NextPanelShortFinal; do
  lean -j1 --run ReplayCompactTarget.lean "$m"
done
```

The independent Python model in `next-panel-cheb-centers.py` reports Gaussian-integer model centres and budgets. The Lean check uses the original expected sum centres and verifies all inequalities in the kernel.

The replay receipt is `replay/NextPanelShortFinal.replay.log`. It records 2.35 seconds and 2,913,224 KiB peak RSS for the final target. The exact compiled source SHA-256 is `fc12b7fdd381931c3fa0f4e08689f541ee406521a65ef94de13fc535bbc2792e`. The public and private compiled interfaces have hashes `e832037e4eb287f23a18b4db67b60087369e96284bb7d26c171fa9801e7d4a36` and `fc306651540b840590297e2b44890b326c5baa272cb1f157d9d6fd9b5ca86e57`.
