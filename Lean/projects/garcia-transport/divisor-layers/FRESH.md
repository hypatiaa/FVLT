# Fresh mass across distinct orders

Take a prime n and a product m=pq of primes p<q, all greater than y≥3, both in (X/2,X]. They give different singleton orders. Their unweighted order masses are exactly −1 and +1 by distinct_orders. At their first large-prime step their fresh García terms are A(n)=W(n,1) and A(m)=W(m,p). These are different observables.

## Uniform estimate without observing the inner signs

Fresh.lean imports Orders. Theorem fresh_pair proves

    |A(n)+A(m)| ≤ 3|m−n|/max(n,m) + 1/n + 3/p.

The positive part of 2/n−1/a lets us write W(n,1) as the signed Euler weight times a common inner sum. The inner sum has magnitude at most one. Moving the endpoint costs at most three times the relative displacement by core_move. Replacing the two Euler weights by opposite unit signs costs at most 1/n+2/p. Removing multiples of p from the second sum costs at most 1/p. No principal window estimate enters.

Set t=√X≥2. Require |m−n|≤t and p≥t/4. Each pair costs at most 19/t, so at most X such pairs cost at most 19√X even summing absolute residuals. The theorem matched_budget indexes by distinct n. Applying it to a population requires using each m at most once, as the experiment does. This gives no lower bound on how much can be paired. The constant is conservative. The proof forces small additive error, even if both terms are small with the same sign.

## Masked prediction

Run python fresh.py with NumPy. For y=19 scan semiprimes in ascending order and take the earliest unused eligible nearby prime, skipping primes already too small. The balanced run restricts p before matching. The comparison run removes only that restriction. Pair selection sees factor metadata and positions. Predict the hidden fresh semiprime value by negating the prime value. Both values share inner arithmetic data. This deterministic JEPA-inspired test masks outputs, without a trained encoder or independent underlying signals. The shuffle permutes revealed values with seed 900. Squared errors divide by the sum of squared target values. L1 fraction is sum of absolute pair residuals divided by the combined absolute input mass of those pairs.

| X | Balanced pairs | Opposite signs | L1 fraction |
|---:|---:|---:|---:|
|65536|1283|1241|0.1248|
|131072|2251|2076|0.1617|
|262144|4142|3978|0.1232|
|524288|7291|6712|0.1258|
|1048576|13657|12739|0.1126|
|2097152|24770|22944|0.0989|

At the last height the balanced relative squared error was 0.03848 versus 1.35024 shuffled. Of 160898 prime and eligible semiprime inputs, 111358 remained unmatched in this run. They carried 7.427 of 10.589 absolute fresh mass and signed mass −1.649. The paired signed residual was −0.206. Without balance, 73586 pairs left 13726 inputs. Neither population includes all other denominator types. No asymptotic coverage or independent band cancellation follows.

## A reinforcing pair

At X=65536, 47041 and 47239=97×487 satisfy the balanced conditions. Both fresh terms are negative. Run python check.py to reproduce enclosing rational intervals by direct trial division and outward rounding each edge. This check is separate from Lean, as are all measured statistics.

Nucleus replayed 11 theorems with Lean 4.35.0. See fresh.log for the hash and axiom checks. After building Orders in the same pinned project, run python3 replay.py Fresh.

Run all commands above from the proof directory.
