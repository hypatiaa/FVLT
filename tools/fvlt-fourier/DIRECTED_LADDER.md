# Breaking reciprocity on the FVLT ladder

Call `VirasoroReadout` with `{"mode":"directed_ladder","cutoff":21,"shortcut":1}`. The readout compares two placements of one directed edge rule. Each placement defines one generator across all cutoffs. A cutoff compresses that generator to energies 1 through K. All MCP outputs use rational arithmetic.

Start with the [raised ladder](RAISED_LADDER.md), in the normalized basis $u_e=X_e/\sqrt e$. Its generator is $Z+H$, with $ZX_e=(-1)^eX_e$ and $H=A+A^*$. The lowering coefficient on $X_e$ is $c_e e/(e+1)$, where $c_e=1/4$ for even $e$ and $1/8$ for odd $e$. Add $\gamma U$, where $U X_e=eX_{e-2}/(e+1)$ on the selected inputs. Select either $e=3$ alone or every $e\ge3$. Both placements give a $3\to1$ coefficient of $3\gamma/4$ and a zero reverse coefficient. Nonzero diagonal weights cannot balance these entries.

## The old cancellation and the energy-2 seed

At odd cutoffs normalize the previous odd row by $q(X_1)=1$. Its original even-column equations cancel the odd contributions from the original edges. The new contribution in $T^2 X_2$ uses $2\to3\to1$ and gives $q(T^2 X_2)=3\gamma/64$. More generally, any odd-supported left eigenrow with nonzero first entry would have eigenvalue $-1$ from column 1. Column 3 would then require $(3\gamma/4)q(X_1)=0$. A zero first entry propagates along every even column because each upward coefficient is nonzero. This argument applies to both placements.

The highest newly reached site in $T^j X_1$ is $j+1$, with nonzero coefficient, until the top boundary. Thus $X_1$ is cyclic. Since $(T+I)X_1$ is a nonzero multiple of $X_2$, its polynomial orbit spans exactly the range of $T+I$. The tool computes its determinant by expansion along the last column of the leading principal minors. Each term closes a diagonal, two-site, or three-site path. At $\gamma=1$ the determinant was nonzero for both placements at all 123 cutoffs from 6 through 128. This establishes cyclicity for that seed over the tested range. The paper's Reach estimate quantifies over both the input and the test vector.

## Split at the near and far ends

For the [paper's two-endpoint test, Lemma 3.2](https://hexagonmath.org/pdf/2612.00240v1#page=2), use consecutive triples and $t=J_3/2$, where $J_3$ is the unit backward shift. The norm-one target $4t^2$ moves the third site of its triple to the first. Either endpoint may be active while the other is zero. Here $L(t)=4$, so $\tau=1/1024$ asks for error at most $3/32$. The conclusions below test those targets on the FVLT generator. The paper builds its own nilpotent extension.

**Shortcut confined to the first triple.** Write $C=|u_1\rangle\langle u_3|$, $g=\gamma\sqrt3/4$, and $T=Z+H+gC$. For $|\gamma|=1$ take

$$R=(I-T^2)/(2g),\qquad G=15R/19.$$

Using $Z^2=I$, $ZH+HZ=0$, $ZC=CZ=-C$, and $C^2=0$ leaves $R-C=-(H^2+g(HC+CH))/(2g)$. The absolute row and column sums bound $\|H\|$ by $3/8$. Orthogonality of odd and even sites gives $\|HC+CH\|=\max(\|Hu_1\|,\|Hu_3\|)\le1/5$ (the squared norms are $1/72$ and $3/512+3/100$). Consequently $\|R-C\|\le (9/64)(2/\sqrt3)+1/10\le4/15$. This gives $\|G\|\le1$ and $\|G-C\|\le8/19<1/2$ at every cutoff considered. The constant term is admissible in finite dimensions since $\|T-Z\|\le3/8+\sqrt3/4<1$ makes $T$ invertible, hence $I\in T^2\mathbb C[T]$ by Cayley–Hamilton.

For the same polynomial at $\gamma=1$, numerical spectral norms gave $\|G-C\|=0.23970855$ at K=9 and $0.23970856$ at K=21, 45, 99, 123, and 128. Its norm was about $0.7870$. These are attained errors of one specified polynomial.

For the **last** triple at every $K\ge6$, put $h_e=c_e\sqrt{e(e-1)}/(e+1)$. Applied to $u_K$, both $T^2$ and its transpose give

$$(1+h_K^2)u_K+h_K h_{K-1}u_{K-2}.$$

The endpoint diagonal terms of opposite parity cancel at the intermediate site. The shortcut touches neither of the last two columns or rows used in the calculation. Commuting $T^2$ through any complex polynomial $P(T)$ and evaluating the endpoint row gives $P(T)_{K-2,K}=P(T)_{K,K-2}$. Approximating 1 and 0 with the same number costs at least $1/2$ in operator norm. So the first-target improvement is genuine, while an independently selectable last endpoint still fails.

**Shortcut repeated throughout the ladder.** For the same first target $C$, the shortcut carries $u_5$ into $u_3$ with coefficient $\gamma\sqrt{15}/6$. Hence $[T,C]u_5=-\gamma\sqrt{15}\,u_1/6$. Every polynomial $G$ commutes with $T$, giving $\|[T,C]\|\le2\|T\|\|C-G\|$. The two-step weighted shift has norm at most one, so $\|T\|\le11/8+|\gamma|$. At $|\gamma|=1$ the squared error is at least $20/1083$, exceeding $(3/32)^2$ at every cutoff. This lower bound leaves the optimum undetermined.

## Verification

[DirectedLadder.lean](DirectedLadder.lean) proves the odd-row elimination under its column equations, the shortcut-square expansion, the endpoint reciprocity implication from the two square identities, the reciprocal error floor, the commutator inequality, and the rational rescaling and budget comparisons. The explicit normalized matrix identities, operator norm estimates, and cyclic-seed determinant criterion are written derivations above. The tool's exact regression tests compare the determinant recurrence with independent row elimination and Krylov rank on small matrices. They also compare remote polynomial entries and evaluate the old cancelling row directly.

Nucleus replayed 18 target constants in Lean 4.35.0, with zero partial constants, unsafe constants, or failures. Dependencies used pinned builds. Source SHA-256 `c682ad4dc586de359da44e76e04be918bf9eb3460817c68ce0e43543b02af963`. Target receipt SHA-256 `c59cdc9fa8de172a983af9751d4b2b3f66684ade1be90285e2aa766c5f3485c8`.
