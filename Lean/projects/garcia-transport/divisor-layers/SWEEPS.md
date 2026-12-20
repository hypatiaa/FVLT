# Successive prime swaps and their obstruction

Test population: all squarefree integers in (X/2, X] with every prime factor greater than 19. Each is a singleton order at y=19. Other orders and the full Möbius band remain outside this census.

## What Lean checks

Swap a shared base d times a prime r for d times two primes p,q, with d>0, d<r, dp<q, gcd(d,p)=1 and all factors coprime to 6. The endpoints n=dr and m=dpq have opposite Möbius values (flip). For the same large-prime convention as Fresh, lift_price proves

    |W(n,d) + W(m,dp)| ≤ 3|m−n|/max(n,m) + 1/r + 3/p.

The inner sum restricted to indices coprime to d is common. Keeping that restriction throughout the proof avoids paying separately for each prime of d. The RHS is available before scoring. batch_bound sums absolute residuals across any list of passes if the total price fits 19t. The planner enforces this premise with upward integer rounding at 10⁻⁹ per component and t=floor(√X). It checks endpoint uniqueness. Lean verifies the inequality under its hypotheses, while Python supplies the matches and costs. There is no unconditional claim that every family fits the budget.

Both endpoints must have a prime factor larger than their square root. locked_excluded rules out every other integer. forced_block gives a family abc with primes a≤b≤c≤ab. Example 20677 = 23×29×31. For O odd-rank and E even-rank entries with blocked counts u and v, respectively, unavoidable bounds the remainder below by u+v+|(O−u)−(E−v)| given that each pair uses one eligible entry of each parity.

## Finite results

| X | Population | Pairs | Left | Lower bound | Rounded cost / floor(√X) |
|---:|---:|---:|---:|---:|---:|
|65536|5548|2450|648|648|0.661|
|131072|11092|5090|912|912|0.835|
|262144|22171|10444|1283|1189|1.068|
|524288|44371|20371|3629|3553|1.228|
|1048576|88748|38979|10790|10790|1.286|
|2097152|177511|75259|26993|26993|1.467|
|4194304|354984|146274|62436|62436|1.762|

At the previous cutoff 2097152 the first pass reproduces 24770 balanced pairs. The original prime and semiprime population has 12053 unmatched after all passes. The enlarged population also has 14854 blocked triples and 86 blocked quadruples. At the final cutoff there are 32972 blocked odd and 497 blocked even entries. The eligible imbalance is 28967. Both schedules reach the lower bound there. More passes of this type cannot improve that coverage. The underused budget does not control unmatched mass.

## Masked experiment

From [proof/sweeps](proof/sweeps), run python sweeps.py, python priority.py and python census.py with NumPy. The first two freeze disjoint pair lists for all cutoffs before constructing any wire values. The first scans shared bases in increasing order, loosening the p threshold and finally widening the allowed gap. The second prioritizes nontrivial shared bases. Rows of sweeps give pass name, new pairs, entries left and cumulative normalized cost. census.py independently counts by parity and largest prime. Its columns are X, even and odd totals, blocked even and odd counts, lower bound and actual remainder from results.json.

Predict the second fresh wire by negating the first, compared with seed-900 shuffling. This deterministic JEPA-inspired output mask shares inner data and uses no learned model. At 4194304 relative squared error was 0.05106 versus 1.50626 shuffled, with absolute residual fraction 0.12231. On the 5938 pairs with d>1 it was 0.08213 versus 0.83985. These scores describe selected pairs only. Prioritizing shared bases left the same count at higher cost (1.950).

## Replay

From the [proof directory](proof) after building Fresh, run python3 replay.py Sweeps on Nucleus. sweeps.log contains the compiler hash and 16 theorem audits. The experiment, census and coverage numbers are outside Lean. Independent cancellation remains open.
