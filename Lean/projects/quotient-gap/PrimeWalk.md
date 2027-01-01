# Prime reversals at the stopping threshold

[Original GeoGebra pair](OraclePath.md) · [Pulse construction](Pulse.md) · [Exact walk](prime201.py) · [Table](prime201.csv) · [Independent sieve](owner201.py) · [Owner comparison](owner201.csv) · [Complex readings](prime_sky201.csv)

**Uniform linear energy remains open.** At h = ceil(n^(1/3)), the argument below gives, on paper, p(h) ≪ n^(2/3) exp(−(log n)^(1/6)/3). This saves more than any fixed power of log n over the elementary count. It still has exponent 2/3 rather than the required 1/3. The input is an external short-interval theorem. No principal window, RH, GRH or original cancellation estimate is used.

| Lean on Nucleus | Replay | Checked scope |
|---|---|---|
| [PrimeWalk](PrimeWalk.lean) | [6](PrimeWalk.log) | Prime parent, energy account and one-sided condition |
| [PrimeWindow](PrimeWindow.lean) | [5](PrimeWindow.log) | Adaptive height to fixed windows |
| [PrimeMoment](PrimeMoment.lean) | [3](PrimeMoment.log) | Mean-square transfer with explicit constants |
| [PrimeVote](PrimeVote.lean) | [10](PrimeVote.log) | Next-hit signs and absorption at a fixed fraction of the threshold |
| [PrimeHits](PrimeHits.lean) | [6](PrimeHits.log) | Exact integer hits and parent location |
| [PrimeOwner](PrimeOwner.lean) | [4](PrimeOwner.log) | Assignment invariance and reverse implication |
| [PrimeSky](PrimeSky.lean) | [8](PrimeSky.log) | Complex pen, prime transport and signed square |

## Where a prime enters the walk

Take n ≥ 1 and the integers n < x ≤ T = floor(√3 n). Let f(x) equal μ(x) on integers coprime to six and zero elsewhere. Starting at r(n)=0, add f(x) to the current height. Reset to zero when the absolute height reaches the positive integer h. Let p count the completed runs and D = Σ f(x)².

Choose exactly one prime divisor q of each x. On eligible sites write x = qm and take b(x) = μ(m) if q does not divide m, zero otherwise. Set b(x)=0 on excluded sites. Then f(x)=−b(x) even at nonsquarefree sites. The parent m is below the band for eligible x. We use its sign and spend no matching capacity at m. Expanding the squared height before each reset gives

    P = Σ b(x) r(x−1)
    p h² + r(T)² = D − 2P.

This identity retains order. Positive P suppresses hits. Negative P reinforces them. A one-sided lower bound P ≥ −Cn suffices. Conversely p h² ≤ Cn gives P ≥ −(C+4)n/2 when h² ≤ 4n, as at the specified threshold. This is an equivalent test. The same P is obtained with any single prime divisor assignment. The proof partitions sites, never treats distinct factorizations as additional endpoints.

## The imaginary channel

Evaluate the signed GeoGebra pen z(x) = f(x) exp(π i x/3) in the original s convention at s = 1/3. For fresh q coprime to six and q not dividing m, PrimeSky.transport proves

    q ≡ 1 (mod 6)    z(qm) = −z(m)
    q ≡ 5 (mod 6)    z(qm) = −conj(z(m)).

The second case preserves the imaginary coordinate. On a run let S be its ordinary sum, Y the signed sum on residue 1 minus that on residue 5, and Z the total ink. Then

    2Z = S + i√3 Y
    4 |Z|² = S² + 3Y²
    2 (|Z|² + Re(Z²)) = S².

Summing the last identity over the actual disjoint completed runs gives p h². The general Lean runRead lemma assumes the supplied run sums hit h, while PrimeHits proves exact hitting for the walk independently. The identity measures both orientations. It does not estimate the joint signed sum. Using only magnitudes would include the extra 3Y².

## A quantitative gain from short intervals

Let B(J) = Σᵢ |Σ_{0≤d<J} f(i+d)| with i in the band, using the true arithmetic sequence beyond the top. Define M(J) by summing the squares of those window sums. The pre-step sequence has total variation at most 2n since the mass of the pulses is bounded by the input mass. Moving the signal by one site against these heights costs at most 2n+h, including the upper boundary. Averaging J translates, PrimeWalk.window proves

    J p h² ≤ J n + 2 h B(J) + 2 J² (2n+h).

This is an average of translates, with the multiplicity divided out by J. There is no selection of independent copies of an endpoint. For 0<h≤n, 1≤J≤hρ and M(J)≤n(Jρ)², PrimeWalk.hits gives p≤9nρ/h. The result holds for the adaptive resets without assuming that the starts of completed runs are typical.

There is also a transfer at larger J. Assign to each site the sign of the next hit including that site, or zero if none remains. This is a proof device with access to future hits. It is constant between resets. Its pairing with f is exactly ph by a telescoping potential. Its variation is at most 2p. Each shift therefore costs at most 1+2p including the boundary. Summing shifts gives Jph ≤ B(J)+J²(1+2p). If 4J≤h, move the p term to the left. PrimeVote proves Jph ≤ 2B(J)+2J², and ph ≤ 2nρ+2J under the same moment hypothesis, now without the condition J≤hρ. Each site belongs to a single run. Translated reads are averaged, not counted as matching capacity.

### External analytic step, hand proof for review

Use K. Ramachandra, [Some problems of analytic number theory](https://matwbn.icm.edu.pl/ksiazki/aa/aa31/aa3142.pdf#page=2), Acta Arithmetica 31 (1976), pp. 313–324, [DOI](https://doi.org/10.4064/aa-31-4-313-324). See the printed main theorem (8)–(11) on page 315 and Remark 5 on page 316. Use the scan of (11), including both squares. The file checked had SHA256 f4a3ee006211ffb885cc6a716a45e04d4a747e16ae7f3507ce27f19651d42fa0.

In (8) take P₁=ζ⁻¹, P₂=P₃=1 and F₀=[(1−2^(−s))(1−3^(−s))]⁻¹. The latter has coefficients 1 on the 2,3-smooth numbers and zero elsewhere, absolutely summable with weight m^(−σ) for every σ>0. The product has coefficients f. It is holomorphic near 1, so the small contour contribution vanishes. Remark 5 gives φ′=1/6+ε. Use ε=1/48, X=n and J=floor(n^(1/4)). For almost every real x in [i−1,i), the increment over (x,x+J] is exactly the window starting at i. Those unit cells are disjoint inside [n,2n], so (11) gives

    M(J) ≪ n (J² exp(−(log n)^(1/6)) + n^(3/8)).

Put ρ=exp(−(log n)^(1/6)/3). After division by nJ² the right hand side is O(exp(−(log n)^(1/6)) + n^(−1/8)) = o(ρ²). Also J/h ≤ n^(−1/12) = o(ρ). Thus the Lean hypotheses hold eventually. Enlarge the implied constant for small n. This transfers an external theorem to the hit count. The analytic theorem and asymptotic absorption have not been checked in Lean.

The available bound still permits p h² of order n^(4/3) times a subpower factor. Reaching O(n) requires a further arithmetic gain. In particular the absolute shift cost in this proof grows with J. The [earlier benchmark for the full quadratic sum](ScaleTone.md) is unchanged.

## Reproduction and controls

Run python prime201.py > prime201.csv then python owner201.py > owner201.csv in a UTF-8 shell with NumPy available. The second script also writes prime_sky201.csv. It uses a separate sieve, checks both prime assignments, and tests the window inequalities at J=floor(h/4). This finite test uses a different width from the asymptotic proof.

At n=8,000,000, h=200 there are 1,780,137 occupied sites, 32 hits, final height −75 and P=247,256. The energy check gives 1,280,000+5,625=1,780,137−494,512. With least prime assignment the contributions from q≤200 and q>200 are −575,938 and 823,194. With greatest prime assignment they are −41,267 and 288,523. The split is conventional, the total is invariant. Removing the sign reversal for 5 gives 35 hits, removing those for 5,7,11 gives 42, and all positive signs give 8,900. Each control uses the same support and recomputes its own resets. These are finite comparisons, not monotonicity claims.

The runs ending at 8,114,687 and 9,016,681 both have S=200. Their Y readings are −22 and −352. Their complex sums are 100−11√3 i and 100−176√3 i. All 32 completed runs together have Σ S²=1,280,000 and Σ Y²=1,467,992. [Contribution table](prime_runs201.csv) gives signed sums S,Y for residue and owner partitions and a separate overlapping diagnostic on multiples of 11. At S=200, the coefficients of i√3 include −11, −22 and −176 but omit −44 and −88. The −22 reading occurs after −176. At S=−200 the list includes +1, +8 and +16 but omits +2 and +4. These are the only two same-S pairs at signed ratio 16 = 2⁴ among the 32 runs. The multiples of 11 alone give Y=−11 and −76 on the first pair. The dyadic ratio is an observation about aggregate amplitudes. There is no observed four-step orbit, and multiplying a site by two removes it from this support.

The two components can be read on the same endpoints without taking another copy of the population.

The two readings 100 - 11 sqrt(-3) and 100 - 176 sqrt(-3) generate the same quadratic field. Indeed sqrt(-3) = 1 + 2 exp(2 pi i / 3). Multiplying the imaginary coefficient by 16 changes no field generator. The pen uses sixth roots of unity while the imaginary direction already belongs to the third cyclotomic field.
