# Adjacent block swaps

Use the unfiltered frozen blocks from the García core experiment. Order occupied anchors by height, pair consecutive anchors starting with the first, and leave a final singleton alone. Let u,v be the two block weights and x,y their respective core readings. Relative to the average over keeping or swapping the assignments, the excess is exactly

    ux + vy − (u+v)(x+y)/2 = (u−v)(x−y)/2.

CorePairs.lean proves the identity, the strict sign test, a drift bound on the excess, and the sum decomposition. See pairs.log for the Nucleus replay. The first term containing the two sums persists even when the contrast vanishes.

Run python match.py with NumPy. For comparison the code computes the mean and standard deviation over independent uniform permutations within consecutive groups of occupied anchors. A group of m>1 contributes its weight sum times mean core to the mean and the product of centered sums of squares divided by m−1 to the variance, by sampling without replacement. The last group can be shorter. These are descriptive controls on shared deterministic data. Group sizes were explored after inspecting the global comparison. No significance claim is made.

In all nine tested bands the total signed mass was positive and lower than the adjacent-pair mean. This concerns the sum over pairs, not every individual pair. At X=2^24, observed 0.552551 versus adjacent mean 0.554836, a decrease of only 0.002285. The global shuffle mean was 0.639166, so ignoring height can greatly overstate the local effect. The observations are floating-point evidence outside Lean. Neither uniform negativity nor a bound on the pair means follows from the identity.
