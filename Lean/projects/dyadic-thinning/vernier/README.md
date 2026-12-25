# Vernier resolution and signed accounting

JEPA trial. Frozen [1,0,0], observed [1,1,1]. The all-true baseline matched. Tests in order are availability of at least 31 positive 17s and 31 positive 18s everywhere, their availability plus strict interior everywhere, and squared slow norm at most x for all heights. No principal-window input. Trial scope is five heights. Counts, packet arithmetic and the numerical results are external to Lean.

At h set x=ceil(h²/3). For squarefree d coprime to 6, sum mu(d)mu(e) for e coprime to 6 with d<e≤h, de>h, and fixed clock q=floor(6x/(de)) < e. Fold r=q mod 72 onto min(r,71−r) with sign reversal for r≥36. All rows are pooled. B is the signed sum above magnitude 32, P and M the positive and absolute negative masses in 17..32, T the signed sum through 16. The measured vector is B+P−M+T. It omits the fast region. No locality, storage budget or other transfer is implied.

Reserving 31 of each positive weight costs 1085. Taking 31 packets from that reserve gives all sums 527..558. Extending with the rest gives [527−M,P−527]. The margin is min(M−B,B+P)−527. Each line of pass0 and pass1 gives h, zero-based coordinate, B P M T and counts in order −32..−17,+17..+32. Each choices.jsonl line gives h, coordinate, and selected counts by weight, allowing any distinct packets within the bucket. Results energies are squared norms of B, B+P−M, T and the full slow sum. Ratio is the final norm divided by sqrt(x).

Only the Lean source and audit in the parent folder are published alongside this summary. Experiment filenames refer to local records. Enumeration is external to Lean. No uniform estimate follows.
