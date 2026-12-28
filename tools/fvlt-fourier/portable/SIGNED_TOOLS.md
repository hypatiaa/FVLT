# Signed energy and proof accounting

FVLT Fourier 0.28.0. The server works over standard MCP stdio. From this directory run `python -B check_install.py`, `python -B test_signed.py` and `python -B test_candidate.py`. Configure the client with Python as the command and `-B` followed by the absolute path to `mcp_server.py` as arguments. Python 3.11+ and NumPy suffice. These three tools read arguments only. No saved data, profile or remote host is required.

Each example below gives the arguments to tools/call for the named tool. Results use JSON integers and reduced rational strings. Inputs accept integers of absolute value at most 10^12 or strings such as "-3/7" with at most 12 numerator digits and a positive denominator of at most 9 digits. Series and matrix inputs have a 192-bit common-denominator limit. Use short public identifiers (1–48 ASCII letters, digits, underscore, colon, plus or minus). Label values may also be nonnegative integers or ordered lists of up to 12 such integers. Each record accepts up to 8 labels. Exceeding a limit rejects the call. No partial result is silently substituted.

## MultiscaleSignedEnergy

```json
{"operation":"series","start":3,"values":["1/2",-2,0,3,1],"intervals":[[3,8,2],[4,8,5],[4,7,3]],"detail":true}
```

The dyadic tree starts at the first sample. Right padding has zero mass. Detail clips the last interval to the data. At every merge the child sums L,R give parent L+R and energy change 2LR. Gain and loss are nonnegative parts of the change and its negative. Each level reports the new energy and cumulative signed change from the leaves. The example gives root energy 25/4. Up to 4096 samples. Optional labels parallel the samples and enable records for matrix input. Detail or records require at most 512 samples.

Optional intervals [lo,hi,n] are half open, with positive integer weight n. Up to 128 intervals, including repeated and overlapping entries. Their separate transfer uses globally aligned dyadic blocks. With k blocks of sums b, Cauchy gives n(sum b)² ≤ nk sum b². Each multiplicity row is [lo,hi,uses,sum n,sum nk]. The final cost uses sum nk, including every occurrence. This example has interval energy 71/2. The transfer bound need not be sharp.

```json
{"operation":"band","Y":4096,"policy":"mobius"}
```

For 1 ≤ Y ≤ 65536 the default samples are μ(e) on sites coprime to six, zero elsewhere, on [Y,2Y). Compare the following energies around Y^(1/4) = 8.

|Policy|4|8|16|
|---|---:|---:|---:|
|mobius|1246|1240|1320|
|positive (absolute value)|1818|3240|6232|
|ones (all sites)|16384|32768|65536|
|alternating (all sites)|0|0|0|
|zero|0|0|0|

```json
{"operation":"windcap","x":62,"row":7,"detail":true}
```

Follow [WindCap.supp, vec and ClockCore.S](https://github.com/hypatiaa/FVLT/tree/c3f1172d3b2a9366988dd804997f08a2b29ffe44/Lean/projects/dyadic-thinning) and the energy convention in Signed.lean. Put h = floor(sqrt(3x)). Both d and e are squarefree and coprime to six, with 1 ≤ d < e ≤ h and de > h. There is no e | x requirement. A specified row returns its full support. Only slow endpoints with n = floor(6x/de) < e enter the energy. Group by (d,n), including light clocks. Within a group m counts endpoints and s sums μ(e). The reflected component includes μ(d) and flips for n mod 72 ≥ 36. Reflection never changes the weight.

The example has support [11,13], n=4, s=−2 and E=16. Across all rows at x=61, E=sum n s²=29, D=sum n m=21, excess E−D=8. Positive excess takes the positive part after summing. Packet trees index ordered eligible endpoints starting at zero. Their unweighted merges contribute with weight n to weightedLevels. Transfer rows instead cover the actual integer intervals, with zeros off support. Exchange isolation tests the restricted a·p·q ↔ a·r move of Locked.Swap against other slow endpoints in the same packet. It says nothing about arbitrary matchings. The restricted unmatched cost obstruction in Growth.lean leaves signed cancellation open.

Use x from 1 through 10^8. Above height 1024 specify one row from 1 through h. At most 50000 nonempty packets and 512 detailed slow endpoints. A zero-energy empty family has no interaction records.

## ArithmeticInteractionSpectrum

```json
{"records":[{"value":2,"members":["a","b"]},{"value":-1,"members":["b"]}],"memberships":true}
```

Alternatively copy records from the previous tool and supply e.g. `"groupBy":["rank","exchange"]` for clocks or `"groupBy":["occupation","conductor"]` for user-labeled data. Occupation lists are ordered keys. Use 1–4 fields and up to 32 groups over 1–512 records. A record has a value, optional packet ID (default all), optional positive weight (default 1, identical within packet), and labels. In memberships mode provide 1–8 distinct scalar members instead of groupBy. Split value equally across those groups before squaring. The example has energy 1 and one overlapping record.

For packet p and group i let v[p,i] be assigned mass. Matrix entry i,j sums weight[p] v[p,i] v[p,j] over p. Trace plus signed positiveCross and negativeCross equals energy. Both ordered off-diagonal directions count. The two sign matrices separate terms before packet cancellation. EndpointDiagonal sums weighted input squares before grouping. With overlap, withinGroupResidual includes the split's change to the diagonal. Merged records and extra memberships quantify aggregation. Individual phases, identities and order cannot be recovered in general. Normalization options none, weight (sum of distinct packet weights), diagonal (endpointDiagonal) require a positive divisor. Raw results remain available. All entries are exact. No numerical eigensolver is used.

For operation vernier, call VernierCrossSpectrum with `{"x":1418,"w":2,"detail":"blocks","limit":40}`. Pass its conductors and detail fields unchanged. Only a complete page with up to 42 blocks fits. This uses G, with one packet per block and unit weight. All 144 cells reproduce C, energy 2756 and twice C(36,72) = −3655/4. This is a separate block statistic from the slow clock sum.

## ProofBudget

```json
{"target":"goal","nodes":[{"id":"base","standing":"verified","uniform":"yes","evidence":"finite-check","power":"1/4","cost":2},{"id":"goal","deps":["base"],"op":"transfer","standing":"verified","uniform":"yes","evidence":"fixture","power":"1/4","log":1,"cost":"3/2"}]}
```

For x ≥ e each node contributes cost × x^power × log(x)^log (defaults 1, 0, 0). Input has no parents. Transfer multiplies one parent by this factor. Multiply combines all parent factors. Sum adds parent constants and takes separate maximum exponents, a safe possibly loose envelope. The example returns cost 3, power 1/2 and log 1. Up to 64 nodes, 8 dependencies, 12 assumptions per node and 1024-bit output rational components. Only target ancestry enters the calculation.

Standing is declared. Verified means arithmetic relative to supplied evidence IDs and declared uniformity. No evidence ID is authenticated. Unknown provenance or uniformity propagates unknown. Uniform no or explicit assumptions give conditional status. Each reachable node retains its original standing and uniformity in declarations. The joint uniform flag reports no if any input says no. Separately, uniformityObligations lists node IDs for both no and unknown. Any unknown uniformity keeps the standing at least unknown, even in the presence of no. Diagnostic has highest precedence, followed by unknown, conditional and verified. Missing dependencies or direct cycles block arithmetic. Explicitly evidenced equivalences collapse related vertices for a second cycle check across all target branches. An equivalence cycle marks affected results at least conditional and appears in equivalenceCycles. Diagnostic status persists even with missing evidence. Use explicit assumptions RH, GRH or principal-window to flag sensitive inputs. An equivalentTo reference requires a supplied evidence ID and records only a declared relation. Names and graph shape never establish equivalence. JEPA observations belong under diagnostic. Comparator checks cover only their specified statements. No result establishes uniform cancellation.

Operation scalar delegates to ScaleBudgetProbe with the same parameters, constraints, precision and derive syntax (16 KiB request budget and 32 names per list). Try `{"operation":"scalar","parameters":{},"constraints":["p7_10"]}`. A scalar box check cannot certify proof dependencies. See test_candidate.py for cycles, missing evidence, controls and end-to-end MCP calls.
