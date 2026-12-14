# CrystalClip and MinimumRouting

Start the local server with `python -B mcp_server.py` in this directory.
Use these objects as MCP tools/call parameters. 

## CrystalClip

~~~json
{"name":"CrystalClip","arguments":{"primes":[5,7,11,101],"x":101,"m":1,"cells":true,"band":true}}
~~~

For each divisor d of the squarefree wheel, the face includes d exactly
when x/2 < md ≤ x. At 101 the active divisors 55, 77, and 101 have signs
+1, +1, and −1. The face loses two units of absolute mass. The output
distinguishes parity loss from actual Möbius loss when a factor repeats.
Adjacent close divisors with distinct labels witness failures of global
rank or parity rigidity. A ratio of exactly two excludes coactivity.

Each cell [a,b,E,O] encodes a < m/x ≤ b with even and odd counts E and O.
A integrates E+O, J integrates twice the smaller count, and eta = J/A.
These exact fractions measure fixed-wheel geometry. The optional band
enumerates squarefree integers coprime to six in the dyadic interval,
groups by core n/gcd(n,wheel), and reports total mass, retained absolute
core mass, loss, and signed sum.

Use up to ten distinct primes ≤ 1,000,000. Omit x for geometry only.
The face accepts 0 ≤ x ≤ 2^53−1 and 1 ≤ m ≤ 10^9. Band enumeration
requires x ≤ 500,000 and primes ≥ 5.

## MinimumRouting

~~~json
{"name":"MinimumRouting","arguments":{"policy":"free"}}
{"name":"MinimumRouting","arguments":{"policy":"fixed"}}
{"name":"MinimumRouting","arguments":{"primes":[5,7],"balances":[3,0,0,-3],"reserves":[0,1,1,0]}}
~~~

The defaults use the supplied December 13 row balances at X = 70,750,000,000
and reserves 7,135 at row 1 and 1,223 at row 5. Free routing minimizes
reopenings while allowing survivors on any original negative row.
Fixed routing places all 6,307 survivors on row 65. These are row-level
calculations. Reconstructing individual denominators requires the original
exchange ledger.

For custom runs supply up to five distinct prime axes, signed balances,
and nonnegative reserve counts. Index i is the product of primes selected
by its bits, first prime least significant. Each vector has 2^k entries,
each bounded in magnitude by 10^9. A fixed policy requires a survivors
vector contained in the original negative population. Each opposite-sign
pair across adjacent rows is admissible. Each internal path visit reopens
one pair. Links list source row, destination row, and multiplicity.
The third example routes two units out of three and certifies infeasibility.

Certificate arcs list [u,v,capacity,cost,flow]. Row i has input 2i and
output 2i+1. The final two vertices are source and sink. Check capacities
and conservation. On every unsaturated arc check cost + potential[u] −
potential[v] ≥ 0. On every positive flow arc check the same expression ≤ 0.
These inequalities rule out a cheaper circulation. For infeasible runs,
sum capacities leaving source_side and compare with routed and required.

The instruments measure finite cancellation and transport costs. A uniform
bound on signed residuals remains open.
