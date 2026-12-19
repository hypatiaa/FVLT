# When a crossing can change sign

[Lean](Crossing.lean) · [Receipt](crossing.log) · [Greedy experiment](crossing.py) · [Output](crossing-results.txt)

When the high pair maps below the cutoff under the sign-reversing swap, its contribution is the negative of the low pair weight. For a nonzero low pair (da,db) in the upper half band, the reduced entries satisfy a < b < 2a. Both are squarefree and coprime to six. The squarefree common factor d is coprime to each. Under these hypotheses crossing_below35 proves that b < 35 forces the high weight to be −2. It uses the existing reduced support classification and common-factor sign theorem.

The first cube-root cutoff admitting 35 is 42875 = 35³. At that cutoff the low pair 1129 × (19,35) has weight −2. Its high partner (21491,39515) has weight +2. Lean verifies membership in the two actual finite sets at Y=35 and both weights. The calculation of the greedy partner is separate.

Python reruns the unrestricted nearest-opposite rule. It enumerates low pairs by reduced height, flips the earlier matched block, and counts a crossing exactly when that partner is high. The involution counts each crossing once. There are 3058 negative and 304 positive high contributions. Their sum is −5508. The sign of an individual crossing can change at 35. The net sign at later cutoffs remains a separate question. No bound on the full corrected high sum is claimed.
