# Same-cut policy-3 core-cluster census

Policy 3 at radius \(R=1.151\sqrt X\) fails the **unit** square-root matching
budget at finite cutoffs. The matching and its verified vertex cover have
equal size at the point checks. The resulting obstruction concerns the
matching certificate at that radius. At 50 million the actual signed
Möbius band has magnitude at most 611, from the population difference and
the one-unit boundary.

## Tight Scout cut

At \(X=259{,}573{,}633\), LongCoreCharge and RankShellTransport replay
the archived counts. The distinct-neighbor count for the saved interior
is used for the collar reservation. The low-rank interior earns 9,599
shells of credit. The saved higher ranks add 12,600, giving 3,001.
The reserved rank-6 collar maxima sum to 38. The three other-rank outside
demands have 11 fresh neighbors, giving \(3{,}001+38+3-11=3{,}031\).
The reverse defect is 3,233. The full residual is 12,530 against 16,111,
or 3,031 positive shells against the policy-3 allowance of 3,926.
The fresh Nucleus solve reproduces this cut, with cluster charges
747, 395, and 1,889. The canonical regions have zero supply overlap
and zero selected deep demand there.

Optimizing higher-rank choices on the three fixed cores and then only
rank-6 collars gives \(6{,}430-3{,}335-93+27=3{,}029\). This is the
fixed-core objective. The full saved cut also charges the other-rank
exterior.

## Fresh finite failures

The census contains 40 fresh exact checkpoints through the tight cut,
alongside the eight archived Scout checks through 500 million. There
are 133 Hall-selected cores across the fresh points and at most five
at any of them. The largest observed across-region supply overlap is
105 at 4,950,000, and the largest selected deep demand is 57 at one
million. The larger archived points were kept as archive replays
after the fresh tight-cut verification.

The core column keeps all selected interior ranks and their distinct
supply together. The next column also counts the selected cluster
collars. The outside charge counts only neighbors fresh to the cluster
union. All charges are in shells. The last column is in Möbius-weight
units and includes the boundary.

| Cutoff | Interior low + high | Interior + cluster collars | Outside | Positive allowance | Optimal weight / unit budget |
|---:|---:|---:|---:|---:|---:|
| 4,500,000 | 220 + 280 = 500 | 506 | 5 | 504 | 2,147 / 2,121 |
| 5,001,000 | 183 + 227 = 410 | 427 | 0 | 421 | 2,259 / 2,236 |
| 50,000,000 | −321 + 2,088 = 1,767 | 1,817 | 0 | 1,615 | 7,879 / 7,071 |

At the first two cutoffs the interior clears the allowance, and the collars
push the combined cut above it. At 50 million the interior already exceeds
the allowance by 152 shells. The exact 321-shell lower-rank credit permits
a high-rank charge of at most 1,936 before paying the collars. The measured
high-rank charge is 2,088. None of these three point failures comes from a
rank-4-only deficiency or a rank-relaxed deficit with unlimited distance.

The three surrounding windows have **1,283 certified failures**, with no
undecided cutoffs, at radius \(1.151\sqrt X\). At radius \(1.25\sqrt X\),
the same 1,025 cutoffs around 50 million all pass. The exact 50-million
optimum falls from 7,879 to 7,375 at radius \(1.20\sqrt X\), to 6,975 at
\(1.25\sqrt X\), and to 5,139 at \(1.50\sqrt X\).

## Matching and overlap

At 50 million the returned optimal matching leaves 1,817 positives.
Of these, 1,507 are rank 4, 303 are rank 8, and seven are rank 10.
They lie in the five selected core interiors. Of the 2,122 unmatched
negatives, 1,901 are rank 6 in the deep exterior under the same
partition. These are properties of the returned matching, whose
unmatched positions need not be unique. The straightforward
same-rank-first greedy rule leaves 61,595 units at the original radius
and 59,283 even at the wider \(1.25\sqrt X\). The optimum needs
reassignments across the permitted exchanges.

The released FVLT Fourier 0.22.1 tool independently checked two genuinely
overlapping cores at 50,000. The sum of individual charges is −13,
with 13 repeated neighbor counts and four repeated selected demands.
The exact joint charge is −4. The canonical native census partitions
selected demands into disjoint regions. Its selected overlap is zero
by construction, and its supply overlap counts repeated exposure
across the cluster, band-edge, and deep groups.

The connected tool rejected overlapping cores. I used the released
0.22.1 stdio implementation from the FVLT checkout for the overlap
check. One fresh million-cutoff request exposed a neighbor checker
ordering issue. Sorting its rank source lists before binary search made
that same request pass in an isolated replay. The finite full-graph
claims come from the native solver and its cover checks.

## Shifted prefixes and the proof frontier

The archived Scout streams replay all 15,732 candidate prefixes after
the actual interior reservation and the same cut's other-rank payments.
Of these, 3,623 have positive deficit. At the tight cutoff the first
right collar changes from 36 positive prefixes to 113 out of 259 after
the added reservation, with maximum rising from 5 to 16. Every full
collar there has negative charge. Full-collar surplus therefore cannot
bound the positive prefix maximum.
The fresh checkpoints give a separate 4,627 positive reserved
prefixes out of 18,782, counting only the selected core hulls'
outward collars.

The joint expression needs signed core credit, high-rank supply, and
reserved collar peaks on the same selected family. A finite count of
the clusters in the sampled extremal cuts supplies no bound on the
cluster count at arbitrary \(X\). The exact accounting and the
conditional Hall-to-band implication have already passed Lean. The
remaining arithmetic estimates need to bound the signed clustered
charge, coupled with exclusive outside and deep supply, by a constant
times \(X^{1/2+\varepsilon}\). The wider radius removes the unit
counterexamples in its tested window. The uniform injection with that
asymptotic spare-slot bound remains open. No RH or GRH hypothesis
enters these tests.

## Evidence

- [Machine-readable census, both sign defects, ranks, and core ledgers](CENSUS.json)
- [Certified failure windows and wider-radius control](FAILURE-WINDOWS.tsv)
- [Radius and greedy controls](RADIUS-CONTROLS.tsv)
- [Archived MCP responses](ARCHIVED_MCP.json)
- [Fresh overlapping-core MCP checks](FRESH_LONG_CORES.json)
- [Exact Scout prefix replay](SCOUT-PREFIXES.json)
- [Core and collar code](census.cpp) · [Nucleus runner](run_nucleus.py) · [Local audit](audit.py)

To repeat the native census, pass an output filename and the cutoffs to
run_nucleus.py. The raw point rows list the exact fresh cutoffs. The
failure-window replay uses replay_sweeps.py. Run audit.py after the raw
records are present to reconstruct CENSUS.json and verify its arithmetic.
