# Signed cancellation and payment on the residue-1 ledger

The original payment problem fails at all four heights. A different certificate works at each height. Pair opposite heavy packets of equal magnitude and folded phase inside each dyadic row block, then pay only the surviving bills. Reserve separate layer-4 packets to close the original heavy vector globally. No principal-window estimate enters these checks.

## Frozen comparison

After the raw invariance proof, Ergo froze four all-height claims with FVLT JEPA. The comparator checked scalar controls (transportCost and crtMixed) only. The claims in order were original shortage, row reduction sufficient in aggregate, block reduction sufficient in aggregate, and block reduction payable on the Duet graph with one use per ordered slot. Forecast 1010, baseline 1111, observed 1011. Each missed one claim. Hermes reported a valid audit chain. The disjoint closure check was a follow-up.

| Height | Original shortage | Shortage after row repricing | Block pairs | Block bills paid | Closure packets |
|---:|---:|---:|---:|---:|---:|
|420013|3102537|2975881|188800|1549932|11542|
|458021|4976623|4775135|218386|1820092|12776|
|610031|17041673|16464329|367411|2834440|15669|
|780041|28210626|26848754|540269|4035664|21027|

## What transfers

For row d count n_k packets with 2^k < |z| ≤ 2^(k+1). Sum n_4² over rows for stock A and sum 4^(k−4)n_k² over rows and heavy layers k≥5 for demand B. Pairing on an unchanged ledger preserves both. Deleting r from one row and layer removes 4^(k−4)r(2n_k−r) units. Those include interactions with surviving packets. No new slots appear.

R pairs within a row, J within equal bit length of d, F across the entire population. Matching uses exact opposite values in the same folded phase with ordered packet identities. J preserves each block vector but can change individual row totals. The selected packets close the 36 coordinates globally. The flow checks use at most (n_4−selected)² ordered slots per donor after reservation.

The next proof must show that the actual downstream inequality can use the block vector and survivor costs. In particular, test whether the coefficient of each pair agrees at both endpoints. If it differs, the residual is z times the coefficient difference and must be bounded. Neither a uniform estimate nor payment of the original bills follows.

## Proofs and evidence

[Ledger](Ledger.lean) proves invariance and the repricing identity. [Lift](Lift.lean) separates the block sum from row costs. [SignedLift](SignedLift.lean) transfers closure for a covering collection of blocks. The three [ledger](Ledger.log), [lift](Lift.log) and [signed transfer](SignedLift.log) logs record Lean 4.35.0 replay. [Counts and flow totals](results.txt) and [closure checks](closing.txt) are computational summaries. The raw ledgers, selections and generators are outside this publication. The Lean arithmetic checks use supplied constants and do not verify the sieve or flow files.

Use the parent project's prebuilt Family and Potential dependencies. Build RowTransport, MinimumExcess, LayerTransport, CutBounds, Collision, Grouping, Opposition, Gram, Overlap, Shared, Diagonal, Coarsen and Boundary from the parent directory. Then use a separate module directory here with this directory first on LEAN_PATH for Bridge, Tables, Pool, Joint, Absorb, Witness, Ledger, Lift and SignedLift. The parent Bridge is an older module used by Paths. Keep the two builds separate. Compile each module with lean -o Name.olean Name.lean and run leanchecker Name. Each source has a matching .log.

The transport lemmas require their stated cut or flow data. The weighted energy estimates need arithmetic bounds. Neither family establishes a uniform Hall or cancellation theorem.

[Signed blocks, parity and the composite stopping rule](STOPPING.md)

[Signed transport and matching bounds](BALANCE.md)

[Directional energy bounds across heights](FLUX.md)

[Square-root displacement](DISPLACEMENT.md)

[Primitive four-site products](PRIMITIVE.md)

[Layerwise displacement bounds](LAYERS.md)

[Primitive inversion and signed responses](INVERSION.md)

[Small divisors and the Fourier cross term](FOURIER27.md)

[Pairing neighboring prime counts](PATHS28.md)

[Signed surpluses modulo 36](MOD36.md)

[Fold the unit classes modulo 36](FOLD29.md)

[Joint constant and cubic modes](Joint30.md) · [Cubic witness and limits of the constant-one bound](Cert31/README.md)

[Cubic witness · Kernel repair and analytic bridge](Cert31/PriorityA/README.md)
