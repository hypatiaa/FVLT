# Shared divisors and the cost of restricting cancellation

Partners.lean builds on Signed.lean. For an ordered pair of distinct endpoints e,f in the same row d and clock n, the sign is (−1) raised to the sum of their distinct prime counts. The common row and reflection factors cancel (sameClockSign). Opposite charges within a packet have equal weight n. Matching the first min(P,N) positive and negative ranks uses each at most once and is optimal (noReuse).

At x=3334, d=35 and n=6, the endpoints are 83, 85, 89, 91, 95. The only ordered pairs with a common prime are (85,95) and its reverse. Their net is +2 and the coprime net is −6. Restricting payment to each class leaves 12 units of positive charge. Pooling leaves zero. At x=49409, d=77 and n=10, (355,365) and (365,385) have gcd 5 and opposite products. Lean verifies both examples. This rules out an automatic local partner, leaving a uniform aggregate bound open.

For shared and coprime net counts s,c in a packet, the cost of separate matching minus pooled matching is n(|s|+|c|−|s+c|)/2. The identity exactLoss sums this formula. costOrder compares the global positive excess, pooled positive charge and separated positive charge in ascending order. A uniform power bound on the last suffices (separateTransfer).

## An unconditional family

For e < f set g=gcd(e,f), a=e/g and k=(f−e)/g. The triple (g,a,k) determines the pair (ga,g(a+k)). For k ≤ K, bound n by 6x/(dga), sum over d,g,a up to h and count both orientations. With H_h the harmonic number, the full unsigned weight is at most 12x K H_h³. The argument allows every sign to reinforce and includes coprime pairs. For each fixed K this is within the required power budget. reducedTransfer leaves the positive part of the excess after subtracting these signed contributions as a sufficient open estimate. No uniform claim for unbounded K or assumption of a principal window enters.

## Reproduction

Build divisor.cpp with g++ -O3 -ftrapv divisor.cpp -o divisor and run ./divisor 13 61 2049 4097 4099 8193 8209 16393 32779 65543 131101 to reproduce split.csv. Arguments are heights h, with cutoff x=ceil(h²/3). For every divisor g>1, let v be its signed endpoint sum and m its count inside a packet. The shared net is the sum of −μ(g)(v²−m). This uses inclusion-exclusion so multiple shared primes do not duplicate a pair. The shared mass uses m²−m instead. Entries are weighted by n. localPositive and restrictedPositive are pooled and separated costs. The programs and tables are finite external checks, distinct from the Lean proofs. The table includes repeats of earlier heights.
