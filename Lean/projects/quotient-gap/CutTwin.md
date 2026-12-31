# Isolated sites can disappear at complementary cuts

[Lean](CutTwin.lean) · [Nucleus replay](CutTwin.log) · [Exact experiment](cut142.py) · [Local inheritance](OmegaLocal.md) · [Correlated correction](LiftCost.md)

For current squarefree sites coprime to six in (n,√3 n], use K(a,b)=1+[3n²<2ab≤4n²] and W the ordered quadratic form of their Möbius signs. An interval can contain no possible local partner and still have a distant exact cancellation.

## The test

Take a site a whose upper cutoff includes all current rows and a site c whose lower cutoff excludes none. When the counts of rows up to 3n²/(2a) and 2n²/c agree, the two initial segments are identical. Then K(a,b)+K(c,b)=3 at every current b. This compares the two edges at ratio 4/3 using occupied ranks. Exact equality of real cutoffs is unnecessary.

Take two such pairs with signs (−,−) and (+,+). Require four distinct sites and adjacent Ω levels between the two low sites and between the two high sites. Their combined signed row is zero, even against themselves. Symmetry eliminates the other mixed term as well. CutTwin.erase proves W is unchanged on the disjoint remainder. The same identities survive any deletion of other rows. A disjoint family can therefore be erased sequentially. This is a null direction of the actual kernel, stronger here than paying for a positive correction.

## Two forms of isolation at n=100000

* On the full band, (115073,153427) has levels (3,1) and (113423,151223) has levels (2,2). All four are isolated at radius two. The only possible mismatches prime to six are 130355, 132251 and 132253, excluded by squares of 29, 7 and 11 respectively. Their removal as a quartet costs exactly zero. The search found one such quartet among 1994 isolated sites. It found none using only radius-four or only radius-six isolated sites. These are greedy searches, not impossibility claims.
* A different experiment starts with radius six. The only radius-six isolated site is 113731. The signed quartet (113731,151639,113249,150995) has levels (1,3,2,4). Its pair sums differ by one at row 131891 and agree elsewhere. Matching 131891 with 131897 in the first pass removes the obstruction. Among 6132 remaining sites, the low and high cuts coincide at ranks 2679 for one pair and 2712 for the other. The four endpoints now disappear exactly. The cost of the first pass remains in the ledger.

At n=900 the pairs (1019,1361) and (1037,1379) already complement on the full band. No radius-six isolated site occurs there.

## Nested replay

Run python -B cut142.py next to [omegaLocal.py](omegaLocal.py). The independent full-band and all-isolated searches start over and do not contribute to the nested ledger. At each radius 6,12,24,48,96,192,384,768 match adjacent levels on survivors only, then erase a disjoint batch of quartets. The script asserts no repeated site, rechecks W by integer prefix sums and preserves total signed mass. An isolated site has no distinct eligible neighbor within the specified radius, regardless of orientation. An unmatched site need not be isolated.

    n        initial W    final W    signed change    sum |changes|   survivors
    900          254          181          73                73           11
    2000         252           61         191               193            7
    5000        −488          −54        −434               450           19
    10000       1346         1092         254               838           80
    100000     15929        13481        2448              3236          674

At 100000, the successive changes are −174, −56, −164, 428, 491, 515, 467, 941. The 58 quartets across this history contribute zero. Separately, the unrestricted full-band scan at one million found 2239 disjoint quartets among 222518 sites. No extrapolation to positive density follows.

## Scope

The Nucleus log includes OmegaLocal and CutTwin. Lean checks the finite row identities, isolation implications, disjoint deletion, telescoping and the after-pass implication under the stated sign and support hypotheses. Python checks the population, factorizations via sieve, actual matches and counts. The rank interpretation is elementary. The experiments are on physical product rows, not a new conductor estimate. Neither the number of null quartets nor telescoping controls the size of the preserved mass square, remaining strip, or cumulative signed changes uniformly. The uniform O(n) target remains open without using the original bound, principal window, RH or GRH.
