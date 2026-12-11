# LongCoreHallCharge

The default saved-ledger replay at $X=259{,}573{,}633$, with $R=1.151\sqrt X$, has three fixed cores. In Hall shell units their charge is

$$
S-H_{246}+(N_H^{\mathrm{inside}}-M_H)+C_L+C_R
=6{,}430-3{,}335-93+17+10=3{,}029.
$$

$S$ counts positive minus negative shells of all ranks inside the core. $H_{246}$ counts low-rank halo negatives outside the core. $N_H^{\mathrm{inside}}$ counts high-rank negatives inside the core, and $M_H$ is the matching size for the three groups 8/10, 12, and 14. $C_L$ and $C_R$ are the rank-6 exterior collar prefix maxima. The separately stored full-graph charge for the saved Hall subset is 3,031, with 3,001 from the saved interior and 30 from its joint exterior selection.

| Mode | Readout |
| --- | --- |
| `saved` | Reconciles sourced integer counts and checks exact geometric separation for eight archived cutoffs. The archive hashes and evidence locations travel with the result. |
| `check` | Regenerates the actual Möbius band, saturates rank-2/4/6 positives between each pair of rank-4 endpoints, and optimizes the higher ranks and rank-6 collars. The direct witness recounts exact policy-3 neighbors for each core and computes the joint charge on their union. |
| `search` | Scans all eligible closing endpoints for one saturated rank-2/4/6 core, using the same two-radius band buffer as the source scan. It reports both the best core-only charge and the best charge after rank-6 collars, over strict widths above `minimumWidthOverRadius` times $R$. |

Positive charge measures a Hall deficiency for the stated selected family. The source stream pairs adjacent squarefree coprime-six denominators globally before restricting to $X/2<q\le X$. Same-sign pairs supply $+2$ or $-2$ Möbius units and opposite signs cancel. The raw band boundary payment is reported separately in Möbius units. Endpoint products and the exact ratio for $R^2$ carry enough information to compare centers without floating-point rounding.

`check` accepts cutoff through 1,000,000 and 1 to 64 distinct cores, including overlapping intervals. Each pair of endpoints must be positive rank-4 shell products, and consecutive rank-4 anchors inside a core may be at most $2R$ apart. Endpoint products are returned as decimal strings. For cutoffs through 50,000, `includeCertificate` emits the canonical shell identities `[q,r,rank]`, and `certificate` rechecks an emitted witness against regenerated data for the same inputs. Each high-rank witness pairs a matching with a Hall subset attaining its deficit. For one million and minimum width $8R$, `search` reproduces the archived low-rank result of 72 at products 858011311517 and 985066175021.

`totals` adds the individual core ledgers. Use `joint.fixedCoreCharge` for the cut formed by the union. Each occurrence of a neighbor beyond its first adds one to the sum of the core charges, and each repeated demand shell subtracts one. The exact correction uses `joint.neighborOverlapExcess` and `joint.selectedOverlapExcess`.

Uniform control of signed interior mass and the sum of positive charges over arbitrary intervals remains open. Narrow gaps, deep demand, band-end collars, and exterior higher ranks are outside the fixed-core optimization. The cutoff scans and the saved ledgers are exact finite evidence and use no RH or GRH assumptions.

## Replay

Run these commands in the Fourier toolkit directory.

```powershell
python long_core_charge_tests.py
python long_core_charge_rebuild.py /path/to/workspace --verify
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true LongCoreCharge.lean
```

The standalone Lean checker covers arithmetic ledger consistency, policy/radius edge admissibility, identity-level neighbor unions and overlap, core anchor runs, and the matching/deficit equality. It checks strict separation for separated replays and the exact joint correction for fresh certificate exports. Its count-level tight fixture certifies the arithmetic and rejects 3,031 as that ledger's fixed-core total. The checker takes its finite shell universes as data. The Python replay regenerates the full actual band, verifies the supplied canonical certificate, and exports a standalone Lean file for up to 200 actual band vertices.

```powershell
python -c "import json; from long_core_charge import long_core_charge as f; print(json.dumps(f(mode='check',cutoff=2000,cores=[dict(startProduct='1454435',endProduct='1830605')],includeCertificate=True)))" > hall-certificate.json
python long_core_charge_lean_replay.py hall-certificate.json HallCertificate.lean
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true HallCertificate.lean
```

The bundled ledger was rebuilt from the Scout long-core and joint-charge records. See the [ledger](long_core_charge_ledgers.json) and [rebuild script](long_core_charge_rebuild.py) for the archived input names and checksums. The earlier Lean prefix and exclusive supply results are available in the [Proof Atlas](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/mobius-interval-union/#joint-hall-collars).
