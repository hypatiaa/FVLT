# A rectangle where the conductor sum reinforces the mean

[Lean](IsolatedClock.lean) · [Replay](IsolatedClock.log) · [Exact clock](corner128.py) · [Successive conductors](SuccessiveClock.md) · [Extension split](ChainSplit.md)

Take the original sites in A=(n,9n/8] and B=(13n/8,√3 n]. These are rational inner cuts of a larger isolated region. For a in A and b in B the product lies strictly above 3n²/2 and at most 2n². The outer sites 2a−b and 2b−a are below n and above 2n respectively. Thus every contact lies in E=0 and has weight multiplier 2. This applies to either residue class and survives deletion.

Let x,y be the signed sums in A,B. The one-direction rectangle contributes 2xy, the two directions 4xy. These are ordered sums. No endpoint matching is implied.

## Test on the ranked clock

Freeze the [original ranks](OrientedClock.md) before restricting either variable. Use the cross term X_A X_B on the sum of the two tick addresses. For d=3·2^j write P_j for the signed rectangular sum against the strip mask averaged over translates by d. At the final modulus N the mask is one everywhere on the rectangle, so P_m=xy. Its mean over the whole clock is 1/3. The constant contribution including the base weight is 4xy/3 per direction. All nonconstant conductor terms sum to

    P_0 − xy/3 + Σ (P_{j+1} − P_j) = 2xy/3.

Therefore their sum is exactly half the constant term with the same sign whenever xy is nonzero. Individual terms may cancel. At n=2000 on the full population the last three one-direction terms at 1536, 3072 and 6144 are −19/8, 11/8 and 4. Their sum is 3. All levels together give 16/3.

n | full x,y | both directions | refreshed x,y | both directions
---|---|---:|---|---:
800 | −4,3 | −48 | −4,3 | −48
900 | 0,−5 | 0 | 0,−5 | 0
2000 | −2,−4 | 32 | −3,−4 | 48
6400 | 8,10 | 320 | 8,9 | 288

Lean checks the inequalities, constant-kernel factorization for arbitrary finite signed weights, telescoping given its terminal value, and scalar recombination. The clock interpretation uses the existing sum-address construction. The standalone Python check uses exact fractions and the original sieve, ranks and refresh on eight full and eight refreshed populations.

This rules out compulsory local opposition between the combined conductors and the mean. It does not imply that xy is large. A global argument may retain compensation with the complementary region. No assumption on W, the principal window, RH or GRH is used. The independent uniform estimate remains open.
