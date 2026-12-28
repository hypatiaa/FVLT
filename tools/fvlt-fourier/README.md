# FVLT Fourier MCP tools

[Combined Fourier Instrument](portable/COMBINED.md) · [OrbitGuard](portable/ORBIT_GUARD.md) · [Typed JEPA](portable/TYPED.md)

[Signed energy, interaction matrices and proof budgets](portable/SIGNED_TOOLS.md)

[Rule 30 ternary derivative pen](portable/RULE30.md) · [Open the viewer](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/rule30.html)

[Structured JEPA, 17 challenges and optional SageBatch](portable/JEPA.md)

Discovery mode lets you freeze before the answer exists. See the [JEPA guide](portable/JEPA.md) for the evidence requirements.

[50-tool guide with JEPA and Comparator](portable/JEPA.md) | [Lean and experiment records](../../Lean/projects/phase-jepa/)

## Stable release · v0.29.0

Start with the [installation guide](portable/README.md). Run `python -B check_install.py` in the extracted folder. Both editions include the same 50 tools. SageBatch is optional and requires trusted callers on Linux.

[Definition fidelity](portable/JEPA.md) checks the declared reading before JEPA or Comparator can freeze. The cutoff example rejects an incorrect divisor restriction. Complete ongoing trials in their original process and version.

[Download the standard MCP or Hermes edition](https://github.com/hypatiaa/FVLT/releases/tag/fvlt-fourier-v0.29.0) · [Install the 50-tool server](portable/README.md) · [All 50 names](portable/catalog.json)

Run the server from [portable/mcp_server.py](portable/mcp_server.py). Both editions include PairedFourier, KnotPhase, JEPA, Comparator, LICENSE.txt, NOTICE.txt, VernierCrossSpectrum, CrystalClip, MinimumRouting, StageReplay, FormulaAudit, and DagExport. The Hermes ZIP also includes the profile skill and YAML example.

The earlier 34-tool source and browser instructions follow for compatibility.

## Previous release · v0.22.1

Thirty-four read-only instruments for exploring signals, measurements, divisor lattices, and Lean theorems. Use the same computations from an MCP client or the command line. Conductor transfer follows a signal between Fourier sectors. Dual Fock measures products and sums on coprime shells. Gram pairing compares an actual change with the change visible through a chosen set of probes.

Robin Miller made the original Factorial Oracle in GeoGebra. The Factorial Vernier Lattice Transform grew out of conversations with Gemini, Claude, and ChatGPT. Gemini authored the toolkit as part of that collaboration.

## Square-root cancellation diagnostics

All three tools report finite evidence. The uniform bound for the independent arithmetic argument remains open.

| MCP tool | What it returns | Example arguments |
|---|---|---|
| `RankShellTransport` | Rank-constrained matching, Hall deficiency, and the unpaid weight including the band boundary. Policy 3 adds positive rank 10 to negative rank 8. | `{"cutoff":259573633,"policy":3,"operation":"scaled_sqrt_cutoff"}` |
| `LongCoreCharge` | The signed interior, low-rank halo, higher-rank matching correction, and two collar charges for the same fixed cores. | `{"mode":"saved","cutoff":259573633}` |
| `SignedCofactorReadout` | Enclosures of the short, long, and combined signed cofactor sums for both centerings, alongside the logarithm-weighted Möbius band. | `{"x":73791943,"mode":"fixture"}` |

The tight policy 3 replay has Hall deficiency 3,031 and absolute unpaid weight 12,530. The fixed-core charge is 3,029 for the same cutoff. These outputs cover different selections. Each tool identifies the result's source.

For `LongCoreCharge`, `check` regenerates the actual shell stream for the supplied cores through one million. The `joint` result counts each selected shell and neighbor once, including for overlapping cores. The tool can emit or recheck identity-level witnesses through 50,000. `search` tests saturated rank-2/4/6 endpoints through one million. The saved mode replays the count ledgers from the larger Scout cuts. The Lean checker verifies finite certificates against the supplied shell streams. [Checker and replay instructions](LONG_CORE_CHARGE.md)

For `SignedCofactorReadout`, `fresh` works through 100,000, and `fixture` uses thirteen archived cutoffs through 100 million. Interval endpoints are exact rational strings. The midpoint is a display approximation.

[Hall reductions and Lean evidence](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/mobius-interval-union/#joint-hall-collars) · [Signed cofactor identity and scan](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/principal-window/#cofactor-scan)

## Translate a Lean library into theorem prose

Call `LeanVectorTranslator` with `{"operation":"catalog"}` for the bundled Init and FVLT Dice theorem names. Translate one theorem or omit its name to translate the selected corpus.

```json
{"operation":"translate","corpus":"dice","theorem":"FVLT.DiceExactV1.fair_pick_exact","register":"est"}
```

EST is the default. It states the variables, assumptions, and conclusion in order and retains the formal expression and any Lean replay receipt alongside the English. Set `"register":"ste"` for short, line-separated sentences and a separate list for equivalent conditions. This view borrows Simplified Technical English writing conventions. It has no ASD-STE100 compliance certification.

For another compiled Lean library, export its declarations with the v0.2.2 translator and pass the resulting JSON objects as `packets`. Use the source names from the library. One call takes up to 16 packets and 20,000 vector coordinates. Send smaller batches for larger libraries.

```sh
leanVectorV2 export-closure MyLibrary.MyModule MyLibrary.myTheorem
```

The tool decodes the packets with the v0.2.2 Python translator. Caller-supplied packets report structural provenance. The two shipped corpora also carry Lean 4.35.0 replay metadata and transitive axiom lists. `output: "proof_ir"` includes the extracted steps, and `output: "canonical"` returns the fixed walkthrough. `operation: "audit"` checks an exposition for one theorem. The verifier reserves `GROUNDED_PASS` for the exact canonical walkthrough backed by an accepted Lean receipt. Free-form wording requires review. `operation: "export_packet"` returns the selected bundled theorem's exact vector packet.

Use `python -B cli.py lean_vector_translator --json` with the same argument object for CLI calls. The MCP uses the vendored standard-library Python code. Its request accepts vectors, and theorem elaboration happens in the external Lean build. [Upstream file hashes](lean_vector_core/UPSTREAM.json)

## Rank-constrained transport

`RankShellTransport` measures how far cancellation must travel in the actual coprime-six Möbius band. Ask the MCP server for the least center distance that brings the absolute unpaid weight, including the boundary, within √X.

```json
{"name":"RankShellTransport","arguments":{"cutoff":73791943,"policy":1,"operation":"critical"}}
```

Use `radius` to compute the optimum at a specified integer distance, `sqrt_cutoff` to test the exact algebraic radius √X, and `unrestricted` for the rank-capacity baseline. Every policy allows equal-rank matches. Policy 0 also allows positive rank 4 to pay negative ranks 2 and 6. Policy 1 adds 8 → 6, policy 2 adds 8 → 10, and policy 3 adds 10 → 8. A radius applies to every match, including equal-rank matches. The solver can reroute previous matches to free a scarce partner.

At the −2,739 excursion peak under policy 1, radius 9,000 leaves 8,727 absolute units. The exact critical distance is √1,631,719,508,124,295 − √1,630,982,471,659,751, slightly above 9,124. Allowing equality gives 1,398,954 disjoint matches and weight 8,587. Requiring strictly smaller distances gives at most 1,398,953 matches and weight 8,591. The integer budget is 8,590. The tool returns both certificates and the two shell addresses for a threshold edge. The two control cutoffs at 1,000,000 and 6,494,029 have minimum integer radii of 721 and 2,620. These are individual finite optima.

For each radius, adding one opposite pair reduces absolute weight by four and preserves the signed sum. The solver finds a maximum matching through shortest augmenting paths on primitive-rank lists. Sorted center intervals let it skip inadmissible edges. It verifies disjoint partners, allowed ranks, and the distance bound. The positive vertices outside the final alternating search and negative vertices inside it form a vertex cover; the solver checks coverage and equality with the matching count. `hall_by_rank` counts the reachable positive set and its negative neighbors by rank. `matching_by_rank` records one optimal allocation. Different optimal allocations can have the same cardinality.

Critical search first brackets the answer by consecutive integers, orders the eligible radical differences in that bracket by exact arithmetic, and checks the first passing event with both strict and inclusive inequalities. `unattainable` means even unlimited distance misses the budget. The numerical radius is for display. `exact_radius` is authoritative.

The MCP server runs with `python -B mcp_server.py`. The Node.js solver supports cutoffs through 80,000,000. The policy 3 `scaled_sqrt_cutoff` operation extends through 500,000,000 and uses the rational multiple specified by `radius_numerator` and `radius_denominator`, which default to 1151 and 1000. Shipped checkpoints return immediately. `recompute=true` requests a fresh run. Fresh runs above 80 million require a compatible GNU-style C++20 compiler and may take minutes. Run `node rank_transport_tests.js` for small-band comparisons against independent explicit-graph matching. [Native point replay](rank_transport_replay.md)

## Even-shell imbalance

Open the [local viewer](even_shell.html) to scrub the Möbius excursion or inspect paired and unpaid shell centers. The viewer runs the same integer matching engine as MCP in a browser worker. It works offline. The MCP and CLI entry points require Node.js on PATH for this instrument.

For both shell tools, a seat can also point to its Node executable with the `FVLT_NODE` environment variable or a one-line `~/.config/fvlt-fourier/node-path` file.

Call `EvenShellImbalance` with `{"cutoff":73791943,"radius":9000,"mode":"fixed","include_scan":true}`. At this cutoff the signed remainder is −2,739 and the absolute unpaid weight is 7,479. The recorded scan option independently decodes the saved fixed trace for radius 8,192 or 9,000 inside the excursion, checks its SHA-256, and compares it to the live fixed result. Use `"mode":"optimal","radius_mode":"sqrt_cutoff"` for the exact algebraic radius at the same cutoff. It returns 7,751 absolute units. At the opening the same optimal rule leaves 8,440, above √68,226,537. Scan summaries count finite cutoffs. A uniform bound is open.

Choose a cutoff from 1 to 80,000,000. The integer radius can range from zero to 80,000,000. The two active shell populations and their signed boundary determine the signed remainder. Each opposite pair removes four units of absolute shell weight. A center is exactly the square root of the returned integer `center_squared`. Choose `gcd_value`, `gap`, `kernel`, or `rank` to inspect pairs and unpaid shells; all filters must hold on the same shell. Use `offset` and `limit` for pagination. Each sign has its own unpaid list. The optional `stratum` computes the minimum absolute payment when matching must stay inside that arithmetic group and distance is unrestricted. The recorded grouped-radius summaries apply both restrictions on the finite scan.

Replay the matching checks with `node even_shell_tests.js`. Rebuild the viewer's full-range envelopes from the two lossless traces with `node even_shell_data/build_overview.js`. [Scout fixture manifest](even_shell_data/EXCURSION_FIXTURES.json) · [Independent small-range Sage checks](even_shell_data/SCOUT_SAGE_RECHECK.json) · [Earlier scale controls](even_shell_data/SCOUT_SCALE_CONTROLS.tsv).

## Dirichlet L-function and the twisted Möbius sums

Call `DirichletLFunction` with `{"character":"chi4","s_re":2,"s_im":0,"cutoffs":[10,100,1000]}`. The primitive character of conductor 4 has values 0, 1, 0, −1 on residues 0, 1, 2, 3. Sage evaluates its L-function (Dirichlet beta) with PARI at the requested complex point. For comparison, `L(1,χ₄)=π/4` and `L(2,χ₄)` is Catalan’s constant.

For each X the tool returns the exact integer `M_chi` = Σ μ(n)χ₄(n) over 1 ≤ n ≤ X, its value at ⌊X/2⌋, and their difference `betaMertensIncrement`. The weighted sum uses those same signed coefficients multiplied by n^(−s). For Re(s)>1 it tends to **1/L(s,χ₄)**. The absolute truncation error is at most X^(1−Re(s))/(Re(s)−1), by the integral bound for Σ n^(−Re(s)) over n>X. The formula bounds truncation; numerical values use finite precision. The tool returns real and imaginary parts as decimal strings.

At Re(s) ≤ 1 the tool reports the continued L-value, finite sum, and finite product defect |1−L·sum|. The defect at one cutoff supplies no convergence or zero-free estimate. Inputs support 1–16 cutoffs up to 100,000, 0 ≤ Re(s) ≤ 8, |Im(s)| ≤ 100, and 53–256 bits. Defaults are s=2, cutoffs 10, 100, 1000, and 96 bits.

Run `sage -python cli.py dirichlet_l_function` for the example above. For a standard Python MCP server, put `sage` on PATH or set the server environment variable `FVLT_SAGE_PYTHON` to an executable Python in a Sage installation. Only this tool starts a Sage worker. [Sage Dirichlet character L-functions](https://doc.sagemath.org/html/en/reference/modfrm/sage/modular/dirichlet.html)

A client without local Sage can use a trusted SSH host. Put its SSH alias on one line in `~/.config/fvlt-fourier/sage-ssh-host`. Install an executable `~/.local/bin/fvlt-chi4-sage` on that host that runs its Sage Python on this release’s `dirichlet_l_worker.py`. Configure key-based SSH first. The request sends the character, spectral point, cutoffs, precision, and optional smoothing scales as JSON on standard input.

### Principal character modulo three

Use `{"character":"principal3","s_re":2,"cutoffs":[100,1000,5000],"smooth_scales":[100,1000,5000]}`.
This character has modulus 3, conductor 1, and residue values [0,1,1]. Its L-function is (1−3^(−s))ζ(s).
At s=1 the result reports a simple pole with residue 2/3. L, the reciprocal comparison, and the product defect are null there; the finite sums remain available. The absolute Dirichlet-series comparison applies only for Re(s)>1.

For this selector, `M_chi` equals `coprime_six_band_V`, the sum of μ(n) over X/2<n≤X with gcd(n,6)=1. Each even squarefree term in the prefix cancels its odd half. The separate `dyadic_increment` subtracts the half-prefix from the full prefix.

Each optional smoothing scale X gives a finite prefix through N=48X of Σ μ(n)1_(3∤n) exp(−n/X). The returned `finite_prefix_interval` includes numerical rounding, `geometric_tail_upper` bounds the omitted terms by exp(−(N+1)/X)/(1−exp(−1/X)), and `W_interval` includes both. These decimal strings are outward-rounded endpoints. Smoothing is independent of the spectral point s. All these bounds are unconditional.

## Local norm fibres


Call `LocalNormFibre` to measure how much of an integral vector box lands at each value of a Hermitian norm modulo successive powers of a prime. For example, the Gaussian model at 2 uses the norm (x²+y²). Follow the target 1 through moduli 2, 4, and 8 with this call.

```json
{"p":2,"depth":3,"algebra":"gaussian","beta":1}
```

| Modulus | Mass above the residue 1 | Finite density | Mass at inputs with zero gradient mod 2 |
|---:|---:|---:|---:|
| 2 | 1/2 | 1 | 1/2 |
| 4 | 1/2 | 2 | 1/2 |
| 8 | 1/4 | 2 | 1/4 |

At depth two every solution above 1 modulo 2 lands at 1 modulo 4. At depth three half of that mass moves to 5 modulo 8. Omit `beta` to see all occupied children and their `parent` residues. With a target selected, an empty fibre appears explicitly with zero mass. For the CLI use `python -B cli.py local_norm_fibre --json '{"p":2,"depth":3,"algebra":"gaussian","beta":1}'`.

**Measures.** The base is the rational local field with integer ring Z_p. The additive character has conductor Z_p, which is also the inverse different of the base. Set `vector_box_mass` to the mass of the **entire rank-r integral vector lattice** and `frequency_box_mass` to the mass of the integral frequency lattice. Both default to 1 and accept positive integers or exact rational strings. With these masses V and U, a vector residue at the finest modulus m has mass V/m^(2r). At each output modulus t, the frequency cutoff has mass tU, its dual value cylinder has mass 1/(tU), and the reported density is the weighted pushforward mass multiplied by tU. Doubling U doubles density while preserving pushforward mass. A change of vector Haar scales both. Rank-r vector Haar supplied per coordinate must first be raised to the r-th power.

**Forms.** `split` uses pairs with norm xy. `unramified` uses the nonsplit unramified quadratic order (at 2, x²+xy+y²). `gaussian` uses x²+y². For `quadratic_order` give the integral `trace` and `norm` of a generator w with w²=trace·w−norm. Computation uses the supplied order, including nonmaximal orders. The generic split type describes its algebra over Q_p. The output prints the binary norm polynomial. The default diagonal is [1]. To specify a Hermitian matrix, give its integer diagonal and optional upper entries [i,j,u,v] with zero-based i<j. Here (u,v) means u+vw in the generator basis or an ordered pair in the split algebra. The lower entry is its conjugate. Each vector is encoded [x0,y0,x1,y1,…]. For a Gaussian check with `GramPairing`, use the same matrix, zero marked column, and the vector as both image and probe. Reduce the real pairing defect modulo the output modulus.

**Tests and refinement.** The default test is the whole lattice with weight one. A compact-open test is a list of disjoint residue boxes at a common `test_depth` between 0 and the requested depth, with e.g. `"boxes":[{"centre":[1,0],"weight":"3/2"}]`. Outside these boxes the test is zero. Signed weights are supported. Regularity means at least one integral partial derivative of the given norm polynomial is a unit. Singular and regular masses add separately under refinement, including for signed tests. Counts refer to supported **finest-grid** cells even on coarser output levels. This lets a test defined at depth two push back to depth one exactly.

The implementation accepts p^depth up to 256 and rank through 12, subject to a work bound. Diagonal forms use coordinate convolution. Mixed Gram entries use direct enumeration. Output includes finite residue masses and densities. Passing from them to a limiting fibre measure, treating general base-field completions, assembling adelic Haar, and constructing the theta kernel require further mathematics.

## Degreewise Fock projection

Call `FockDegreewiseProjection` on a finite array of ordered primitive Fourier tuples. The length of each tuple is its particle degree. Its amplitude can have rational real and imaginary parts. Include every simultaneous permutation with the same amplitude. An empty tuple represents the vacuum.

For the two-particle state A on periods 720 and 1001, supply:

```json
{"n1":720,"n2":1001,"terms":[{"labels":[1721,9167],"re":1},{"labels":[9167,1721],"re":1}],"omitted_norm":"1/10"}
```

The result has one orbit with local labels [1,7] and [1,3]. Its four ordered tuples each receive amplitude 1/2. The input, projected, and removed squared norms are 2, 1, and 1. The optional omitted norm bounds the error in the projected **norm** by 1/10 provided the true input lies within that distance of the supplied state. The tool uses ordered-tuple norms and stores the output by independent permutation orbits. It can mix input degrees in one request while keeping their outputs separate.

The completed projection acts degree by degree on square-summable simultaneous states. The executable readout computes a finite input exactly. [Lean source and kernel receipts](https://github.com/hypatiaa/FVLT/tree/de3eb33e2eb9fe8c04872e907202dcb492f8be8d/Lean/projects/one-particle-fock/degreewise-projection) · [Proof Atlas](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#fock-degreewise)

## The full Virasoro commutator

Call `VirasoroReadout` with `{"mode":"hilbert_example","cutoff":7}` for the normalized geometric one-particle state. It returns exact squared norms for the omitted input and bracket output, the multipliers on the retained energies, and the domain used for the infinite state. The polynomial and ladder modes take their own independent inputs.

Call `VirasoroReadout` with the request below. From the command line, run
`python -B cli.py virasoro_readout --json '{"mode":"polynomial"}'` to start with bin 7.

```json
{"mode":"polynomial","m":1,"n":-1,"N":720,
 "state":[{"coefficient":1,"labels":[7]},{"coefficient":1,"labels":[3,4]}]}
```

This applies both orders to the state $X_7+X_3 X_4$. The ambient commutator
returns $14X_7+14X_3 X_4$. The final conductor readout sees coefficient 14
in bin 7. It reads only single-oscillator terms, so the second term contributes zero.

`L_m_after_L_n` and `L_n_after_L_m` show the two ordered polynomials.
`commutator` subtracts the second from the first. `virasoro_rhs` evaluates
$(m-n)L_{m+n}v$ and adds $((m^3-m)/12)v$ when $m+n=0$.
`agrees` compares the complete polynomials using exact rational coefficients.
The computation applies mixed terms at the occupied labels and needs no cutoff.
The proof covers all rational polynomial states. Completed Hilbert-space
superpositions require separate domain results. [Lean theorem and replay](../../Lean/projects/virasoro-polynomial/README.md)

Use `"coefficient":"2/3"` for a fraction, repeated labels for powers, and
`"labels":[]` for a constant. An empty state is the zero polynomial.
Label zero represents the spectator variable $X_0$. The shell modulus affects
only the final readout. The documented Lean readout is for shell 720.
The tool accepts $m,n$ from −32 to 32, up to 16 input terms, and up to
12 labels per term (each from 0 to 1,000,000). Each displayed polynomial
can contain at most 512 nonzero terms. Oversized traces return an error.

For infinite superpositions, check the energy moments before applying a mode or a product. The [Virasoro readout skill](skills/fvlt-virasoro-readout/SKILL.md) gives the domain criteria, a normalized infinite-state example, and the scope of the Nucleus Lean replay.

For energy-dependent one-particle moves, use `VirasoroReadout` with `{"mode":"parity_ladder","cutoff":6,"even":"1/4","odd":"1/8"}`. The [parity ladder report](PARITY_LADDER.md) gives the four-cycle contrast, single-operator selector polynomials, and the cutoff-independent leakage bound.

Use `{"mode":"raised_ladder","cutoff":21,"raising":1}` to add the weighted adjoint, test the 2-to-3 pairing, inspect an exact odd-cutoff witness, and bound Split error across consecutive slots. [Raised ladder and Lean verification](RAISED_LADDER.md)

Use `{"mode":"directed_ladder","cutoff":21,"shortcut":1}` to compare a one-way two-step move in the first triple with the same move repeated at every energy. The readout tests the old odd row, cyclicity from energy 2, and endpoint Split bounds. [Directed ladder results and Lean scope](DIRECTED_LADDER.md)

## Virasoro vacuum and conductor readouts

Run `python -B cli.py virasoro_readout` or call `VirasoroReadout`. The default
vacuum example uses shell 720 and mode 8. The ordered pairs (1,7) and (7,1)
survive because both labels are coprime to 720. Each contributes 7 before the
factor of one half. The filtered constant coefficient is 7 and the ambient
coefficient is 42. The mixed-term cutoff can be changed without changing either
vacuum value. For every even shell the filtered mode-2 coefficient is 1/2 and
the mode-3 coefficient is zero. A single central charge cannot fit both to
the ambient cubic. The general ambient coefficient is (m³ − m)/12.

Call `VirasoroReadout` with `{"mode":"first_modes","N":720,"label":7,"cutoff":8}`.
On a single input oscillator, the ambient first modes go up to label 8 or down
to label 6. Returning through 8 gives 56, and returning through 6 gives 42.
Reading the bracket at the end gives coefficient 14 in bin 7. Applying the
coprime mask between operators erases both paths and gives zero. Each path
reports its contribution through the complement. Subtract the upward-path
contribution from the projected bracket and add the downward-path contribution
to recover the compressed bracket. These numbers are polynomial coefficients.

Labels are positive oscillator indices. First-mode edges connect i and i+1
when 0 < i < cutoff. The two steps use those labels throughout, and the final
label gives a display bin modulo N. The shell-720 construction is
the reference for this readout. The tool also computes the same finite rule
at other supplied moduli.

The Lean declarations for the vacuum values are `ambient_vacuum_commutator`
and `coprime_vacuum_commutator` in `VirasoroVacuumBridge.lean`. The bin-7
example holds for every cutoff greater than 7 by `seven_leaves_and_returns`
in `ReadoutExamples.lean`. The projection formula is `compression_bracket`
in `ConductorReadout.lean`. [Pinned Lean sources and replay receipt](https://github.com/hypatiaa/FVLT/tree/ea8e345b7de62d1e1246776997483ddc0548780c/Lean/projects/virasoro-conductor-readout)

## The rosette and the next step

Open the [rosette section of the toolkit](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/#rosette) or [step the clock in the Proof Atlas](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/#rosette). With a cutoff of 6, the prime-power wheels have periods 4, 3, and 5. At tick 11 the capped exponents are (0, 0, 0). At tick 12 they are (2, 1, 0). The full clock phase determines the next state. A single displayed vector can recur at different phases.

Call `RosettePickerAutomaton` with `{"W":6,"S":12}` to inspect the ring contacts and valuation laws. In the atlas, follow a proposed next step to its source and check which hypotheses and dependencies it uses. The route labels identify the standing of each step.

## Index calculus, signed fibres, and the dual shell

The signed residue balances depend only on the primes dividing a shell. Lean verifies this for every positive shell and every wheel, including a cutoff on the divisors. The mod-29 examples give unmatched weights of 24, 36, and 36 for 55440, 720720, and 1441440. [Read the family theorem and kernel replay](../../Lean/projects/mobius-residue-shells/)

Run `python -B cli.py index_calculus --json '{"mode":"dual"}'` in a shell that passes the JSON as one argument, or call the MCP tool `IndexCalculus` with `{"mode":"dual"}`. The default pair is 720 and 1001. Each divisor of 720720 has one factor from each shell. Their residues multiply modulo the selected prime, their unit-wheel indices add modulo its group order, and their Möbius values multiply. The tool convolves both signed tables and independently compares every residue's count and sign masses with direct enumeration. Set `X` to also measure just the divisors at or below a cutoff.

For the Fourier signal, the same call runs `DualFockCRT` with the supplied normalized modes. With the default unit waves the tensor product occupies bin 1721 at conductor 720720; the additive lift occupies bins 1001 and 720. The signed divisor table and the Fourier energies have different domains and units. To sum over **all integers** through a cutoff, use `{"mode":"mertens","X":720720}`.

| Input | Readout |
|---|---|
| `{"N":720,"p":29,"compare":[[2,1,0],[3,2,1]]}` | Smooth modular relations, prime-step logs, residue fibres, and the 12-to-360 address displacement. |
| `{"factors":[[3,50],[7,5]],"start":51,"limit":20}` | Inspect part of any supplied prime-exponent box in its own seat order. Each page reports its own mass. |
| `{"mode":"lift","samples":[{"label":"one","u":0,"v":0},{"label":"two","u":"1/2","v":"1/2"}]}` | Two distinct points on the Clifford torus share a Hopf base point. Each phase is in turns. |
| `{"mode":"lift","spinors":[{"label":"a","z1":[3,4],"z2":[1,0]}]}` | Normalize nonzero rational complex pairs to S³ and compute their exact Cartesian Hopf images. Positive rescaling preserves the S³ point. |
| `{"mode":"mertens","X":200,"harmonic":true}` | Integer Mertens sum and the exact rational remainder Σ μ(n) H⌊X/n⌋, with opposite signs matched within each residue. |

**Atom calibration.** Use a prime modulus from 2 through 4093. Supply a primitive root or let the tool select the least one. For each unit seat, factor its least positive residue. These primes form the relation base. Scan powers of the generator for smooth representatives, use invertible pivots separately modulo each prime power dividing p−1, then combine the solutions by CRT. Returned certificate rows state the coefficient vector and the exponent. Independent modular exponentiation checks every calibrated seat. Shorten the scan with `relation_steps` to expose insufficient rank. Residue zero has its own fibre and no group logarithm. This finite instrument can scan a complete small wheel.

Direct integer factorization accepts N through 10¹². Factored input accepts up to 64 distinct prime seats, exponent caps up to one million, and decimal primes up to 128 digits. Above 2³²−1 supply the complete Lucas primality certificate in `prime_certificates`. For each such prime q give a witness of order q−1 and the prime-power factorization of q−1, recursively certifying large prime factors. Each call returns at most 512 divisor addresses. A large divisor is exactly specified by its address even when decimal expansion is omitted. `compare` can inspect two addresses anywhere in the box.

**Clifford and sphere maps.** Supply rational phase pairs in turns and optionally a rational height h = |z₁|²−|z₂|² per sample. S³ keeps each noncollapsed coordinate's phase. Hopf keeps h and the relative phase u−v away from the poles. The zero-major-radius torus map uses (cos(2πv) cos(2πu), cos(2πv) sin(2πu), sin(2πv)); its fibre labels account for poles and reflected latitudes. It acts on the supplied phase pair separately. For the comb viewer, pass the complete lift export as `lift_export`: the tool reads its labelled carrier and offset in units of π and converts to turns. The recorded common radius distinguishes a collapsed leaf from an interior leaf; no exact numerical latitude is inferred from a rounded export. For an atom use `phase_steps` (one pair per prime seat), optional `phase_origin` and `height` to specify your lift. For another squeeze with known fibre labels, pass `{"mode":"fibres","samples":[{"label":"source A","key":"image B","weight":1}]}`. The caller supplies the equivalence relation in this last mode.

**What survives a squeeze.** For a projection π and signed weights w, the fibre mass is b(y) = Σ_{π(x)=y} w(x). The report computes the exact signed total and the finite bound |Σ w| ≤ Σ |b(y)|. Sum magnitudes only after opposite signs in a fibre have had a chance to cancel. In Mertens mode each ring contributes μ(n) by the primitive-root sum identity. All n, including multiples of p, enter the sum. Ordinary cutoffs run through one million; the optional exact harmonic readout runs through 2048. To obtain a uniform square-root estimate one would still need a bound on the residual signed mass as the cutoff grows.

## Prop 5.2 tuple inspector

For Liu's actual first-arrow route, call `Prop5_2TupleInspector` with
`{"mode":"liu_first_arrow"}`. This prints the open inputs from §44.1 (p. 530)
and the conditional Lean theorem. No ambient coordinate matrix is required.
For each ordered pair of vectors with known evaluations, supply
`target_pair = ⟨Aᵢx,Aᵢy⟩`, `comparison_pair = ⟨x,Vᵢy⟩`, and optionally
`return_pair = ⟨x,Bᵢy⟩`. Preserve the order of the inner products and use the
same tuple, base identification, twist, metric, and coefficient embedding.
The inspector cross-multiplies by the supplied normalizations and reports
the first disagreement. A batch can contain up to 256 pairs from a space of
any rank. Its scope is those pairs.

This **synthetic control** exercises exact multiplication in Q(√2):

```json
{"mode":"liu_first_arrow","context":{"tuple":"control-Y","arrow":"A0","twist":"trivial","embedding":"T = positive sqrt(2)","source":"synthetic arithmetic control"},"minpoly":[-2,0,1],"scale":{"w0":1,"B_xi":1,"C":[0,1]},"pairs":[{"x":"x1","y":"y1","target_pair":2,"comparison_pair":[0,1],"return_pair":2}]}
```

The default field is Q(i). To use another algebraic field, install `sympy`
in the server interpreter and provide a monic irreducible polynomial over Q
(degree at most 32). List its coefficients and each field element's power-basis
coordinates in ascending order. Integers and quoted rational fractions work as
scalars. The caller identifies the embedding and supplies the evaluated pairings.
For abstract complex spaces, the coordinate-free Lean theorem has no number-field
restriction. Given the adjoint identity it identifies precisely the scaled return
needed at a marked vector. In §44.1 Liu deduces that return from the Gram identity,
so deriving Gram in the other direction requires independent evidence.
[Coordinate-free Lean test](LiuFirstArrowPairing.lean) · [Liu v1, §44.1](https://arxiv.org/pdf/2611.38136v1#page=530)

Use `Prop5_2TupleInspector` to follow the same ordered marked columns through the first arrow in Liu v1 §44.1. From this directory on PowerShell, try the included synthetic example:

```powershell
python -B cli.py prop5_2_tuple_inspector --json (Get-Content -Raw prop5_2_example.json)
```

Start with just `marked`. Every matrix carries ordered row and column basis labels and a rectangular `values` array. Entries are integers, rational strings such as `"2/3"`, or exact Gaussian pairs such as `[0,"1/2"]`. Each input axis has one to eight coordinates. Source and target labels must match their corresponding axes in order. Supply the maps in those bases, including the paper’s base identifications. Basis labels express the caller’s identification. They cannot detect an incorrectly labelled matrix.

Add `completion_candidates` to extend the tuple in input order with rank-increasing vectors. Add `arrow` and `return_map` to inspect their images and injectivity on the marked span. With the two Hermitian forms, `comparison`, and `normalization`, the weighted check tests **all source rows** against the marked columns. Using the convention ⟨x,y⟩ = x* H y, the identities are

- weighted Gram: w₀ A* G A Y = (C / Bξ) H V Y,
- adjoint return: A* G A Y = H B Y, with B supplied separately,
- GC2 kernel implication: ker(X Y) ⊆ ker(X′ B Y), for the two supplied chain maps.

Each failed matrix identity returns its first unequal labelled entry. A failed kernel inclusion gives exact coefficients in the original marked-column order. Missing inputs are named. The tool evaluates supplied finite coordinates over ℚ(i). Identifying them with Liu’s Petersson data, proving the normalization and colength estimates, and covering every twist and cutoff remain mathematical inputs. The example uses synthetic matrices.

## García phase torus

Rotate the 3D address torus, tap a sample, and compare its labelled arrows with their sum. The viewer works offline and reads JSON from the MCP or CLI. Start with `q=7, generator=2, a=b=1` to see the two arrows on tooth 6. Try `q=11, generator=3` for a five-arrow orbit. [Open the 3D viewer](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/garcia_torus.html).

Run `python -B cli.py garcia_phase_torus` or call `GarciaPhaseTorus`. Set `b=0` for the cyclic Gaussian period. The result includes the labelled phase addresses, multiplicities in the exact root sum, and a numerical complex endpoint. The distinct-tuple count refers to labelled vectors across all input pairs. Several vectors can share a sum.

### GENESIS flat views and Gaussian periods

Open the [GENESIS gallery](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/garcia_torus.html#genesis) to use the original direct and per-orbit García sums, the Kloosterman value, density and parameter planes, Ramanujan gcd shells, and both Fourier Paths versions. The [48-panel index](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/garcia_torus.html#gaussian-figures) covers every lettered panel in Figures 1–9 of Duke, García, and Lutz. Both Gaussian-period viewers use the same caption parameters. The separate Menagerie gallery follows García, Hyde and Lutz. Choose a frequency to see the common-origin phasors whose sum places that point in the flat image.

## Start here in your browser

Imagine four lights in a row, all shining equally brightly. Move each light's value one place to the right, put zero in the first slot, and turn the brightness down to one quarter. You started with `[1, 1, 1, 1]` and ended with `[0, ¼, ¼, ¼]`. A pattern that was perfectly constant now has a dip. Which waves do you need to describe it? [Open the Conductor Transfer viewer](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/conductor_transfer.html).

1. Under **Dataset**, choose **Invariant subspaces · four linked slots**. Set **Source conductor** to **1**. This isolates the constant input. Here a *conductor* means the number of steps a Fourier wave takes to repeat. On four slots, the possible repeat lengths are 1, 2, and 4.
2. Switch **Output conductor** between **1**, **2**, and **4**. The right-hand plot shows the part of the output with that repeat length. Its energy reads **9/64**, **1/64**, and **1/32**, respectively. The dip takes all three sectors to describe.
3. Check the result by hand. Here *energy* means adding the squared magnitudes of the four slots. The answer is `0² + (¼)² + (¼)² + (¼)² = 3/16`. The three Fourier energies add to exactly the same number. The graph gives you a picture, and the fractions let you check it.

**Try one change.** Choose **Cancellation · opposite phases** and select the transfer from conductor **8** to **4**. Two input waves reach the same output bin with amplitudes +1 and −1. Together they give zero. This is why the panel adds contributions to each bin *before* squaring. A transfer can exist even when a particular input makes it silent.

## What the controls mean

| Term in the viewer | How to read it |
|---|---|
| Period or shell `N` | The signal repeats after `N` sample positions. One complete turn through the samples is enough to describe it. |
| Fourier bin `k` | A wave that makes `k` turns in those `N` positions. Bin 0 is constant. A bin's conductor is `N / gcd(N,k)`. For example, on four slots bin 2 alternates and repeats every two steps. |
| Coefficient | The amount of one wave and where it starts in its cycle. The row `[k, real, imaginary]` stores both parts. `[1,1,0]` puts a unit wave in bin 1. The toolkit divides the forward Fourier transform by `N` to get these amplitudes. |
| Source → output | A cell answers “if I keep only this source conductor, how much reaches that output conductor?” Several sources can reinforce or cancel when played together. |
| Invariant sector | Every signal starting in this sector stays there under this operator. A single nonzero matrix entry going outside the sector shows it can leak. The `sector_invariance` readout checks the whole finite operator. |

The v0.4.0 transfer examples also include **Alpöge · normalized subgroup average**. On a 12-slot circle it averages over three positions spaced four slots apart. Bins 0, 3, 6, and 9 survive that averaging. The separate **character identities and phases** example keeps the *sum* before dividing by three and lets you inspect the phase of a surviving bin. These examples isolate finite steps readers can replay. [Four-slot companion paper](https://hypatiaa.github.io/FVLT/papers/isp-reply.html)

## Run the tools

To work through the built-in examples on a phone, the browser link above is enough. To calculate with your own inputs, download the toolkit ZIP from the release, extract it, and open a terminal in the folder containing `cli.py`. With Python 3.10 or newer, run the following commands. The first installs NumPy, the second lists the instruments, and the third repeats the four-slot experiment. On systems where Python is named `python3`, use that spelling throughout. [Toolkit download and setup](https://github.com/hypatiaa/FVLT/releases)

```sh
python -m pip install numpy
python -B cli.py list
python -B cli.py conductor_transfer --json '{"N":4,"modes":[[0,1,0]],"operator":"isp_link"}'
```

In the JSON result, find `cells`. The three rows with `source` equal to 1 and `status` equal to `witnessed` contain the fractions from the browser example. In `output_modes`, a row such as `[0,"3/16","0"]` gives the output bin and its exact real and imaginary coefficients.

If your terminal changes the quotation marks in the JSON, run `python -B cli.py panel`, open the address it prints, and choose **Edit request**. Edit the numbers in the window and press **Run transfer**. On the public web page, **Import result** lets you open a JSON result you already saved.

## Connect an MCP client

Choose a **stdio** server. Set the command to the Python interpreter with NumPy installed and the arguments to `-B` and the path to the downloaded `mcp_server.py`. The client launches the process and communicates through standard input and output. Use `tools/list` to inspect the tool names and their input schemas.

MCP stands for *Model Context Protocol*. It lets an AI application ask one of these tools to do the arithmetic and return the result. Once connected, try asking: “Use `ConductorTransfer` on four slots with a constant unit input and the `isp_link` operator. Show me the three output energies and add them.” You can compare the answer with the browser example above.

## Dual Fock on coprime shells

The first example tracks one signal through an operator. This new example starts with **two repeating signals**. One repeats every 720 steps and the other every 1001. Those numbers are *coprime*, meaning they share no factor greater than 1. At each step you can read both signals and either multiply or add their values. The combined circle has 720 × 1001 = 720720 positions. Here “top conductor” means the waves that need that entire circle to repeat.

In the [dual Fock viewer](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/conductor_transfer.html#dual-fock), each signal starts with a single wave in its own bin 1. Switch **Combine the two signals** between **Multiply** and **Add**. To read the bin numbers, notice that during one trip around the combined circle, the 720-step wave makes 1001 turns and the 1001-step wave makes 720 turns.

| What you do at each position | What appears on the combined circle | Total energy | Top-conductor energy |
|---|---|---:|---:|
| Multiply the two complex waves | Their phases add. The new wave makes 1001 + 720 = **1721** turns and needs the full circle to repeat. | 720720 | **720720** |
| Add the two waves | Both original waves remain, in bins **1001** and **720**. Each repeats over a shorter distance. | 1441440 | **0** |

The zero in the last cell has a specific meaning: the sum still has plenty of energy, all of it in shorter-period waves. In this toolkit the *one-particle Fock* description gives each Fourier bin its own variable. Selecting the variables for the top conductor keeps those waves, including their phases. Lean verifies this selection rule and proves that top-conductor energies multiply for product signals on coprime periods. [Lean proofs and replay](https://github.com/hypatiaa/FVLT/tree/297f3c64b3486bff06988be27bb267bfeea60ce1/Lean/projects/one-particle-fock)

Call `DualFockCRT` in MCP or run the following example.

```sh
python -B cli.py dual_fock_crt --json '{"n1":720,"n2":1001,"modes1":[[1,1,0]],"modes2":[[1,1,0]]}'
```

Each input row is a Fourier bin and the real and imaginary parts of its normalized coefficient. Use integers or rational strings such as `"1/3"`. Read `product.top_energy` and `additive.top_energy` for the two highlighted values in the table. In the mode list, `i` and `j` are the input bins and `k` is the bin on the combined circle.

The output includes exact total and top-conductor energies and a sample of the nonzero combined modes. Set `mode_limit` from 0 to 64 to change the sample size. Each input period can range from 1 to 1000000 and the periods must be coprime. The additive zero theorem requires both periods to exceed one.

## Which tool should I use?

See [Gram pairing](#gram-pairing) for a first example of a measurement that can miss a change.

These names are the ones your MCP client sees. Use `python -B cli.py list` for their command-line spellings, such as `factor_oracle_walk` for `FactorOracleWalk`.

| MCP tool | A question to start with |
|---|---|
| `VirasoroReadout` | What does the commutator return on my polynomial, on the worked infinite state, or on a finite ladder? |
| `RandomPick` | Draw a uniform integer with `{"mode":"int","low":1,"high":100,"rosette":true}`, or sample distinct positions using `{"mode":"sample","items":["a","b","c"],"k":2}`. Also accepts dice, coins, choices, and shuffles. |
| `ScaleBudgetProbe` | Can one shared parameter assignment satisfy the selected Liu bounds, and which comparison rules it out? |
| `OperatorSymmetry` | How do shift, chirality, scale, unit multiplication, and spectral tilt change the full conductor and its Ramanujan line? |
| `PadicCartanCosetProbe` | Which local isometries preserve a residue flag, how much weight hits a conjugacy test, and how does a Cartan diagonal change divisibility? |
| `GramPairing` | Which changes can my probes detect, and which directions could they miss? |
| `ConductorTransfer` | Which repeat lengths receive energy when I apply this operator to my signal? |
| `DualFockCRT` | What happens to two waves when I multiply or add them on coprime periods? |
| `AlpogeCharacterProjection` | Which waves survive a subgroup sum, and what phase do they acquire? |
| `RamanujanSpectrum` | How much of a complete signal's energy lies at each repeat length? |
| `FourierComb` | At this spin, does a tooth of the comb line up exactly? |
| `FactorOracleWalk` | At which factorial step does the phase order first drop for my integer? |
| `DivisorCAT0` | How are the divisors of an integer arranged when I change one prime exponent at a time? |
| `KashiwaraCrystal` | How do those divisors break into chains, and where does a chosen divisor sit? |
| `ArithmeticFourierEnergy` | Which terms contribute most to this finite arithmetic energy sum? |
| `FareyFordOrbit` | Which neighboring fractions and tangent Ford circles does this path visit? |
| `CayleyHorocycleDisk` | Where do the circles touch after mapping them into a disk? |
| `FractionLink` | Which fractions come from these divisor exponents, and which are Farey neighbors? |
| `MertensPen` | Where does the pen land after adding the Möbius signs up to my cutoff? |
| `GaussPen` | Where does the weighted sum of roots of unity land at my chosen frequency? |
| `RosettePickerAutomaton` | How often does each choice occur during one cycle of the picker? |
| `VirasoroReadout` | What does the ambient bracket return on a polynomial, and which coefficients reach the conductor readout? |
| `AtomCoxeterWalk` | When a drawing returns to a vertex, has the underlying walk also returned? |
| `CurvatureSpherePen` | How does the same sequence of turns behave on a sphere, a flat tiling, or a hyperbolic tiling? |

**Reading an exact result.** The transfer tool gives exact rational real and imaginary components and energies for its supported inputs. Wave plots and phase angles are numerical displays. In `FourierComb`, use the rational address and the alignment flag to decide whether a tooth landed. In `RamanujanSpectrum`, a complete period gives both coefficients and conductor energies, with a check against the total energy. A partial period gives coefficients only.

## Explore and replay

### Gram pairing

Imagine tracking a point in a plane with a sensor that measures horizontal position. The point moves from (0,0) to (0,3). It moved three units, yet the sensor reads zero change. **GramPairing** reports the movement, its measured effect, and a basis for all directions invisible to those probes. [Open the instrument](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/gram_pairing.html)

```sh
python -B cli.py gram_pairing --json '{"gram":[[1,0],[0,1]],"marked":[[0],[0]],"image":[[0],[3]],"probes":[[1],[0]]}'
```

The result gives a residual column (0,3), a measured change of zero, and an invisible direction (0,1). Add a second probe for vertical position by changing `probes` to `[[1,0],[0,1]]`. Now the measured change is (0,3) and the invisible space has dimension zero.

| Input | Meaning |
|---|---|
| `gram` | Hermitian form H. Use the identity for the ordinary complex inner product. Indefinite and degenerate forms are supported. |
| `marked` | Matrix F of initial vectors. Each column is one vector. |
| `image` or `transporter` | Supply exactly one. Provide final columns Y directly, or a square matrix g that gives Y = gF. With g supplied, the tool checks both preservation of H and invertibility. |
| `probes` | Independent choice of test vectors P, supplied as columns. Omit to use F itself. |
| `directions` | A basis S for the displacements you want to test, supplied as linearly independent columns. Omit to test the whole ambient space. |

Use row-major matrices up to 8 rows and 8 columns. An entry can be an integer, a rational string like `"2/3"`, or a pair like `["1/2","-2/3"]` for a complex number. The output writes each scalar as a pair of exact rational strings. A zero-width basis is written as an empty row for each ambient coordinate, for example `[[],[]]` in the plane.

Read `residual` for D = Y − F and `pairing_defect` for P*HD, where * means conjugate transpose. The columns of `ambient_kernel_basis` span exactly the directions in S that the probes miss. A zero reading certifies that all marked vectors stayed fixed when `separates_directions` and `residual_in_directions` both hold. The tool checks the supplied data. Applying that conclusion to a whole family also requires a proof that every admissible displacement belongs to the stated directions. [General Lean statements and replay](https://github.com/hypatiaa/FVLT/tree/main/Lean/projects/gram-pairing)

**Witt example.** Take the hyperbolic form `[[0,1],[1,0]]` and mark the first coordinate vector. The isometry `diag(2,1/2)` doubles that vector. Using the vector itself as probe yields zero, because it pairs to zero with itself. Switching the probe to the second coordinate detects the change exactly. Liu’s glued basis gives one use for this distinction. The tool does not establish the integrality, proximity, or descending-coordinate argument for an orbital family.

## Shared scale budgets

Call `ScaleBudgetProbe` over MCP, or `scale_budget_probe` through the CLI. Supply a single `parameters` object and an optional list of constraint IDs or block names. With just `{"parameters":{}}`, the tool lists all rows, input names, definitions, and missing values. The catalog follows Liu’s November 27 preprint (v1) and the corresponding Lean interfaces. [Paper](https://arxiv.org/abs/2611.38136v1) · [Source map and quantifiers](liu_budget_constraints.py)

```json
{"parameters":{"b_p":16,"D":64,"n_d":63,"card_t":8,"dimS":8},"constraints":["p5_1.rank","p16_2.rank","p16_2.cost"]}
```

This tuple meets both rank floors exactly and passes the cost check. Changing `n_d` to 62 fails both rank rows. Omitting `constraints` selects 180 source comparisons across 12 blocks and a consequence of two shared log bounds. Including both parent rows also includes that consequence.

Give fractions and decimals as strings, or use two endpoints for a closed interval. `derive` opts into named identities on this same assignment, for example `["x","a","B","E0","L"]` with $x=\lfloor y\rfloor$ for positive $y$, $a=xb_p$, and $B=\log b_p$. This lets the checker bind an irrational value such as $B$ exactly by its defining expression. Independent boxes around two equal quantities generally cannot certify equality. The optional `phi` binding requires $q_0=18480$ explicitly.

- **certified** means every selected scalar comparison holds throughout the supplied box under those bindings.
- **excluded** means a specific comparison fails on the entire box. Read its ID, relation, bounds, and comparison scale. Exponential bounds may use the equivalent logarithmic comparison.
- **incomplete** lists missing inputs. **undetermined** covers unresolved overlap, domain issues, and resource limits. Nonalgebraic evaluations have outward rational bounds at a selectable 12–120 digits. Large displayed endpoints use a coefficient and a binary exponent.

**Where a shared scale can start.** The interface demands both $128\le\log b_p$ and $\log b_p\le2\lfloor y\rfloor^\varepsilon$. Taking $\varepsilon=1/200$ forces $\lfloor y\rfloor\ge 2^{1200}$. The `coupled.log_floor` row checks even adjacent integer cutoffs without supplying $b_p$.

**A full scalar replay.** The bundled example supplies one assignment with $x=y=10^{500}$, $\varepsilon=99/10000$, $f=3840$, $m=10^{250}$, and $b_p=10^{50000}$. All 181 rows pass. Lowering only $b_p$ to $10^{48000}$ and recomputing the named definitions fails only the §7.10 archimedean allowance. With $b_p=10^k$ and the other independent parameters fixed, the §7.10 allowance and the §47 interface upper scale hold together exactly for integer exponents $48977\le k\le77413$. For the lower endpoint, substitute $a=xb_p$ and divide the allowance by $b_p$: $fxB^3(B-4)\ge2+x^{99}/b_p$. For $B>4$ the left side increases and the right side decreases. For $0<B\le4$ the inequality fails. The upper scale is monotone in $B=k\log 10$. The tests check both sides of each threshold with outward bounds. [Replay the assignment and boundary tests](scale_budget_tests.py)

The observations in this example are synthetic, including its dimensions, local charges, and zero signed remainders. The paper requires actual common vectors, clearing matrices, and arithmetic remainders at every sufficiently large cutoff after the strip parameters have been fixed. The signatures and scope notes in each response distinguish those obligations from the finite scalar checks.

## Operator symmetry

Call `OperatorSymmetry` from an MCP client, or run `python -B cli.py operator_symmetry --json` followed by one request object. In signal mode, supply one complete period. The tool returns exact rational mean-square energies for each conductor before and after the chosen operation. An array entry can be an integer, a quoted rational, or a pair of rational real and imaginary parts. Addresses start at one. In walk mode, it computes the Walk Explorer's two readings from the raw complex envelope increments at zero and selected tilt. The numerical endpoint includes the display amplitude.

| Request JSON | Result to check |
|---|---|
| `{"mode":"signal","signal":[2,0,-2,0],"operation":"shift","shift":1}` | Full conductor-4 energy stays 2. The Ramanujan line changes from 0 to 2 with the viewer’s sample origin. |
| `{"mode":"walk","N":4,"steps":4,"tilt":1,"conductor":4}` | At spin zero, increments change from [2,2,2,2] to [2,4,6,8]. The full reading rises to 4 and the line reading rises to 2. |
| `{"mode":"walk","N":720,"phi1":-24}` | The effective shell is 696 and the frequency labels are 695 and 697. At the default 200 steps, the full reading at conductor 696 is 6.5792. Setting `phi1` to 24 gives shell 744 and a reading of 6.8352. Both are finite-window scores. |

The `tools/list` schema gives the operation names and arguments. A walk request uses `N` as the focused shell before offsets, `N - phi3 + phi1` as the operating shell, and its absolute value as the default conductor. A zero shell or chirality returns an empty walk; the viewer needs at least two steps for a spectrum.

## Local Witt cosets and Cartan shifts

Start with a line in a two-dimensional space. Change coordinates in every way that preserves its Hermitian form. How often does the line stay put? How often does the conjugate of a *particular operator* satisfy your test? These are different counts. The default operator is the projector onto the first coordinate. Supply a group element to test an actual group conjugacy class. [Explore the six experiments](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/padic_cartan.html)

```sh
python -B cli.py padic_cartan_coset_probe --json '{"p":2,"k":2,"discriminant":-4}'
python -B cli.py padic_cartan_coset_probe --json '{"p":5,"operator":[[1,[0,1]],[0,1]],"test_kind":"pro_unipotent"}'
python -B cli.py padic_cartan_coset_probe --json '{"mode":"split_gl","p":5,"depth":2,"exponents":[1,0]}'
```

**Finite Hermitian calculation.** The default form is the hyperbolic plane with Gram matrix `[[0,1],[1,0]]` and flag `[1,0]`. Supply a nonsingular two-by-two form and a primitive residue-isotropic flag to change them. An entry `[a,b]` means $a+bw$ in the integral basis of the specified negative fundamental discriminant. The response gives the trace and norm of $w$. For −4, $w=i$. The algorithm enumerates the isometries over the full ring modulo $p^k$, with $p^k\le 11$. At a split prime, choose `split_component` 0 or 1 for the congruence tests. At a ramified prime there are two uniformizer steps per rational $p$-step. The depth fields `flag_depth` and `test_depth` count uniformizer steps. A larger flag depth fixes a line to higher precision.

Read the finite group size from `group_order`, and the stabilizer orders from `iwahori_order` and `pro_unipotent_order`. At a ramified place these names describe the specified finite flag model. For `test_kind` choose `matrix_target`, `iwahori`, or `pro_unipotent`. Each `orbital` row gives the number of accepted conjugators, the averaging subgroup's order, and their exact ratio. Each `flag_cosets` row gives its share of hits as a count, so the total can be reconstructed. In the second example the nonidentity unipotent fixes exactly one of six residue lines. The full-group acceptance probability is 1/6.

| Field discriminant | Rational modulus | Group size | Residue-line stabilizer | Stabilizer share |
|---:|---:|---:|---:|---:|
| −4 | 2 | 48 | 16 | 1/3 |
| −4 | 4 | 768 | 256 | 1/3 |
| −4 | 3 | 96 | 24 | 1/4 |
| −3 | 3 | 108 | 54 | 1/2 |
| −9239 | 11 | 13200 | 1100 | 1/12 |

**What goes wrong with lifting at 2?** The first column $(1,1)$ has hyperbolic norm zero modulo 2. Every lift $(1+2a,1+2b)$ has norm $2\bmod 4$. Thus the lower shear with this column is an isometry modulo 2 and has no isometric lift modulo 4. Only 12 of the 48 matrices lift, with 64 lifts apiece. At the inert prime 3, all 96 lift from modulus 3 to 9. The script `padic_lift_tests.py` computes both images independently. The equality of the first two stabilizer shares alone would miss this distinction.

**Split Cartan calculation.** Use `mode="split_gl"` for the standard complete flag of $K=\mathrm{GL}_r(\mathbb Z_p)$, with $K$ of volume one. Reduction onto the finite general linear group is surjective, and every residue matrix has the same number of lifts. The Iwahori subgroup $I$ is the preimage of the upper triangular matrices. Its pro-unipotent subgroup also requires all diagonal entries to be 1 in the residue field. For $t=\operatorname{diag}(p^{e_i})$, conjugation $tut^{-1}$ shifts the valuation of entry $(a,b)$ by $e_a-e_b$. Indices in JSON start at zero. The opposite root receives the opposite shift, which can move an entry outside the integers.

Write $L=\sum_{a<b}(e_a-e_b)$ for decreasing exponents. In Iwahori triangular coordinates each positive shift costs a factor $p^{e_a-e_b}$ in the index of $I\cap tIt^{-1}$ inside $I$. Thus $ItI$ has $p^L$ right cosets of $I$. For `[1,0]` at 5, their combined volume is 5/6, the intersection has volume 1/30, and the pro-unipotent subgroup has volume 1/96. These compact Haar formulas apply at every supported depth. Finite Hermitian averaging uses uniform counting on the chosen finite group. Identifying a count with a particular orbital integral from Liu additionally requires the correct integral model, liftable classes, test function, centralizer measure, and quotient measure.

**Which local field?** Liu's modulus $18480=2^4\cdot3\cdot5\cdot7\cdot11$ selects a progression. Its prime divisors split in his quadratic base field because $d\equiv9239\pmod{18480}$ makes $-d\equiv1\pmod8$ and $-d\equiv1$ at the odd factors. The Gaussian example at 2 and the odd ramified example of discriminant −3 test how other integral models behave. The paper also uses a larger relative extension and auxiliary split places. [Liu, pp. 24–26, 70, and 246](https://arxiv.org/pdf/2611.38136v1#page=246) · [Lean statements and replay](https://github.com/hypatiaa/FVLT/tree/main/Lean/projects/local-cartan-probe)

### Fourier transfer

To build your own finite operator in `ConductorTransfer`, choose `"operator":"sparse"` and enter rows in the order `[source bin, target bin, real, imaginary]`. Each row says how much of one input bin to send to one output bin. Repeated entries add. Unlisted entries are zero. The default operator is the identity, which passes each bin through unchanged. The transfer tool accepts periods from 1 through 1024.

The **Witt bracket · modes 1 and 7** dataset gives a signed example. Generator 1 sends mode 7 to bin 8 with amplitude −6. On the 720 shell that bin's conductor is 720 / gcd(8,720) = 90. The negative sign belongs to the amplitude. Squaring its magnitude gives a positive energy contribution.

Open `conductor_transfer.html` in a browser to explore the built-in examples or import a result. For interactive calculations, run `python -B cli.py panel`. To replay the included tests, run

```sh
python -B -m unittest scale_budget_tests budget_interval_tests operator_symmetry_tests walk_symmetry_tests padic_cartan_tests padic_lift_tests split_iwahori_tests gram_pairing_tests dual_fock_tests paper_tests transfer_tests regression_tests
```

The [four-slot operator paper](https://hypatiaa.github.io/FVLT/papers/isp-reply.html) walks through a finite example from Anthropic’s invariant-subspace construction. The [Fock kernel review](https://hypatiaa.github.io/FVLT/papers/fock-review.html) explains the Lean-verified degree-one projector and energy identity on the 720 shell.
