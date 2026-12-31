# Two twisted factors from one Möbius estimate

[Lean](PartnerBand.lean) · [Kernel replay](PartnerBand.log) · [Analytic hand argument and sources](PartnerSource.md)

For either mod-six character, take the weight χ(d) exp(−it log d)/d. Suppose each lane 1 and 5 modulo six has twisted Möbius sum of norm at most V on every (a,b] with U ≤ a < b ≤ B and b ≤ 2a, for every |t| ≤ T. Here the lane sum uses the exponential and reciprocal weight alone.

Choose B ≤ 2^J U and L at least 1, J and 1 + log(floor(B/(U+1))), taking log 0 = 0. PartnerBand.band gives a simultaneous bound **2 L² V** over every subinterval up to B for both the Möbius tail above U and its divisor sum. Two extra powers of L suffice for any fixed target saving by PartnerBand.saving.

Doubling the left endpoint costs at most J disjoint blocks. For (A,B] the divisor sum groups by q ≤ floor(B/(U+1)), with d in (max(U,floor(A/q)),floor(B/q)]. Each ordered factorization appears once. A divisor can occur with several cofactors and the harmonic bound pays for them. This gives no endpoint-disjoint matching across products.

At U = 30, the partner vanishes at 899 = 29 × 31 and 901 = 17 × 53. For any primes p ≤ U < q, the excluded low divisors of pq are 1 and p, whose Möbius values cancel. Both mod-six characters also mask 900 and the departing endpoint 300. Thus the three windows (floor(B/3),B] at B = 899, 900, 901 agree for every frequency despite their different factorizations. At U = 28 the partner at 899 is −1.

[Diagnostic](partner98_check.py) · [80 readings](partner98.csv). The finite numerical comparisons check implementations. The external exponential sum estimate, the Type II mean-square comparison and uniform cancellation of W(g) are outside the replay. No principal-window bound, RH or GRH enters this transfer.
