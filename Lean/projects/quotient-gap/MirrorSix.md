# Half-turn and mod-six reflection

[Lean](MirrorSix.lean) · [Replay](MirrorSix.log) · [Reproduction](six118.py) · [Previous reflection](SkyMirror.md)

The multiplier map sends +1 to 1/4 and −1 to −3/4. At −3/4 the offset u from −1/2 moves to −u+u². Two steps give u−2u³+u⁴ exactly. Conjugation exchanges turns 1/2±ε. At exactly half a turn they coincide modulo one.

For x=p/(2n²), reflection about 1/2 requires p+q=2n². Both products exceed n², so this lift is unavailable. Translating the reflected address by one gives p+q=4n². For endpoints in the two unit classes modulo six, this second choice swaps the product classes when 3 divides n. Otherwise only class 5 survives. Equal endpoint classes then fail even as a congruence at every 6·2^j. This obstruction concerns this mirror equation only.

## Integer experiment

Use squarefree sites coprime to six in (n,√3 n]. Count distinct products with 3n²<2p<4n². Eligibility checks gcd(4n²−p,6)=1. Presence requires an actual factorization in the same set. Signed columns count ordered pairs with Möbius weights, once per ordered pair. The blocked bonus is just the extra active weight on ineligible products. W includes the full base square and active bonus.

|n|active|eligible|present|blocked bonus|W|
|---|---:|---:|---:|---:|---:|
|899|8937|4459|167|15|240|
|900|8956|8956|357|0|254|
|901|8959|4470|169|49|352|

Pooling 101 centers 750,753,…,1050 and their immediate neighbors, presence among eligible products is 18122/452839 on the left, 36787/911399 at center and 18153/455346 on the right. The change in pool size accounts for most of the count difference here. These Python counts do not certify disjoint matches. No sign reversal is forced by this test. The uniform O(n) bound remains open. No principal window, original bound, RH or GRH enters the arguments.
