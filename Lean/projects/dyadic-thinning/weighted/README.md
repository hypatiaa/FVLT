# Weighted closure on the folded clock

No principal-window input. At each h use x=ceil(h²/3). Row d is squarefree and coprime to 6. Sum mu(d)mu(e) for d<e≤h, de>h, e coprime to 6 with fixed q=floor(6x/de)<e. This raw integer z occupies coordinate min(q%72,71-q%72), with its sign reversed for q%72≥36. A packet has identity (d,q). A heavy packet has |z|>32. Layer 4 has 17≤|z|≤32.

## Frozen question

JEPA trial, prediction and reveal [0,1,0]. Every bill individually across heights fails. Some bill at every height succeeds. All bills simultaneously with disjoint packets at some tested height fails. Prime bills d=1 mod 6 with d+2q+1=0 mod 6. Prime donors j=5 mod 6 with at least three layer-4 packets and 3j≤2d+2. Require reflected clock r+q=71 mod 72 and equal raw signs. Each row in .tsv is an individual subset-sum decision. Each height has weight 33, impossible for one or more contributions of like sign of magnitudes 17 to 32. The isolated comparator target covers only that numerical gap. 

## Exploratory relaxations

.pool files group by full clock residue, allowing either raw sign and dropping the donor size inequality. Net bill weight lies outside available donor mass in residue 2 at all five heights. at405071 in Lean takes numerical inputs as hypotheses.

.full files use ALL rows, BOTH signs, no locality, no density restriction and no requirement to match each bill separately. Each line gives folded coordinate, total signed heavy weight, available packet count, success bit, selected count. Each .pick file gives d, q, folded signed weight. A second enumeration checks each selection once and recomputes the 36 totals. With only contributions opposing the net heavy sign, coordinates 0 and 1 at 51047 failed. Allowing both signs repaired them. No conclusion about the unused layer-4 packets, lighter terms, storage budget, or a uniform bound follows.

.seed files give coordinate, seed size, first reachable interval start, extended lower and upper endpoints, and desired offset. The first k available packets in the ascending-clock enumeration attain 32 consecutive integers. Weighted.fill proves gapless extension by all remaining packets of magnitude at most 32. Seed existence and target containment are external finite checks.

Only the Lean source and audit in the parent folder are published alongside this summary. Experiment filenames refer to local records. Enumeration is external to Lean. No uniform estimate follows.
