# How early can layer 4 pay layer 5?

Use full signed clocks. Each residue modulo 6 has its own supply. At each row d require all demand through d to fit in supply through d − floor(d/q). For q = 3 this is ceil(2d/3). Smaller q is stricter. This question is independent of the principal window.

## Lean and the limit of the claim

Advance.lean imports Band. Given adequate supply by d, let s be the first row providing that much cumulative supply. The least positive integer q is floor(d/(d−s+1))+1. Theorems sharpDelay and earliest prove the test. The deadline is monotone, so only jumps in cumulative demand need checking. jumpLayer transfers the resulting inequalities to ordered funding and BaseCharge. No uniform arithmetic inequality is assumed proved. The numerical scan and the sieve are outside Lean. The all-layer independent cancellation estimate remains open.

## Finite interval calculation

At every height from 8000 through 16000 inclusive, the two-thirds deadline passed for layer 5. The range covers all 64,010,667 integer cutoffs from 21,333,334 through 85,344,000 inclusive. Twenty separately selected larger heights added 9,436,622 cutoffs. Total 73,447,289, not a contiguous range beyond height 16000. At 1821 of the first 8001 heights there was no possible demand. Each height starts with the full fixed-height interval. Use the packet envelopes of Band to count certain supply and possible demand. Maxima of q for these conservative quantities are upper bounds on the q needed by actual cutoffs. Twenty-five bands needed splitting for q=3. The resulting 8090 leaves all passed. The q=3 test was exploratory after the original seven-eighths forecast.

Halfway fails. At x=33017419, height 9952, residue 5, cumulative demand at row 8357 is 864. Supply through ceiling half (4179, last eligible residue row 4175) is 860. Supply reaches 864 at 4211. This is verified by separate direct enumeration in witness.py. It rules out q=2, not all real fractions below two thirds. No uniform claim for q=3 follows.

## Reproduction

Run these commands in [experiments/advance](experiments/advance). See [Lean](Advance.lean) and the [compiler receipt](Advance.log).

Compile Advance.cpp and Refine.cpp separately with g++ -O3 -ftrapv to advance and refine. Run ./advance $(seq 8000 16000) >scan.csv and ./advance 18001 22003 26009 30011 34001 38003 40111 55001 75011 99991 125003 150001 300293 381007 537911 977033 1285373 2000003 2837159 5123011 >extra.csv. Run ./refine $(cat retry) >parts.csv and EXACT=1 ./advance $(cat tight) >exact.csv. Run python3 verify.py to check the subdivision and reported threshold arithmetic, and python3 witness.py to independently check the half failure. The files retry and tight list scan heights with a conservative q above 3 and 4 respectively. The scan only records the worst row for each band and residue. q=1 denotes empty demand.

## Supporting layers

[Five](Five.lean) · [receipt](Five.log) · [row tests](experiments/five). A packet with more than 32 units of magnitude needs at least 33 endpoints. Only two residues in every six qualify. Layer 5 disappears through height 289. The clipped test passed all 48 sampled layer 5 cutoffs. The stronger two-term certificate can fail higher up even when enough stock exists.

[Cross](Cross.lean) · [receipt](Cross.log) · [transport tests](experiments/cross). Primes p with 5p ≥ h are isolated among eligible rows strictly below h. The remaining vertices connect through multiples of five. Moving to ordered residue classes gives a different test. Prefix capacity is necessary and sufficient for the stated rank injections. Each donor slot is used at most once per source layer. The same slot may be used again by another layer.

[Band](Band.lean) · [receipt](Band.log) · [interval tests](experiments/interval). Independent prefix ranges bound the magnitude of a difference. Valid packet bounds and sufficient guaranteed supply against all possible demand imply capacity for each cutoff in the interval. The C++ counts, support implementation and their agreement with the formal packet model remain external checks.
