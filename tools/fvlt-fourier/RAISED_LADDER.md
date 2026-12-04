# Raising the one-particle ladder

Call `VirasoroReadout` with `{"mode":"raised_ladder","cutoff":21,"even":"1/4","odd":"1/8","raising":1}`. Energy runs from 1 through the inclusive cutoff K. The instrument computes rational coefficients in the X basis and uses the oscillator norm for Hilbert pairings. Each cutoff compresses both directions at the boundary. The raising parameter is positive and at most one.

## The move and a square-ideal witness

Write $u_e=X_e/\sqrt e$, $Z X_e=(-1)^e X_e$, and $A X_e=c_e e X_{e-1}/(e+1)$, with $c_e=a$ on even energies and $b$ on odd energies. The first lowering edge is zero. Use the single generator
$$T=Z+A+\rho A^*.$$
Since $\|X_e\|^2=e$, its raising coefficient on $X_e$ is $\rho c_{e+1} e/(e+2)$. The inputs of this instrument are real. With $a=1/4,b=1/8,\rho=1$,
$$TX_2=X_2+X_1/6+X_3/16.$$
Reach in the paper uses the unit ball of $T^2\mathbb C[T]$. A direct edge alone would not test that. The coefficient of $X_3$ in $T^3X_2$ is $120931/1843200$ for every $K\ge4$. Set $B=1+(1+\rho)\max(|a|,|b|)$, so $\|T\|\le B$. Then $T^3/B^3$ is an admissible square-ideal contraction, with strictly positive pairing on this normalized pair at the defaults. In general the tool returns its squared pairing. Rescaling the generator to a contraction preserves its polynomial algebra and its square ideal. Nonzero adjacent coefficients also give cyclicity from either end by subtracting previously generated neighbors.

## Why all-pairs Reach still fails

For $K=2d+1$ define the linear functional $q$ by $q(X_1)=1$, $q(X_{2j})=0$, and
$$q(X_{2j+1})=-\frac{a}{\rho b}\frac{2j+2}{2j+1}q(X_{2j-1}) \qquad(1\le j\le d).$$
The raising and lowering contributions cancel in each even column. Odd columns contribute only their diagonal value, including at both boundaries. Hence $qT=-q$ and $q(p(T)X_2)=0$ for every complex polynomial. The representative of $q$ on the normalized basis has squared site masses $w_j=|q(X_{2j+1})|^2/(2j+1)$.

**Consecutive endpoint slots.** Divide $K=3D$ into D consecutive triples. Take the seed $u_2$ in the first slot and the normalized representative of $q$ as the test in the last-slot condition. For the defaults and $0<\rho\le1$, $w_j/w_{j-1}\ge4/3$, since $|a/(\rho b)|\ge2$, $(2j+2)/(2j+1)>1$, and $(2j-1)/(2j+1)\ge1/3$. Thus the last site alone holds at least one quarter of the total squared mass. The paper multiplies endpoint projections by $\sqrt2$, so both unit vectors satisfy its required endpoint threshold of $1/2$. Their polynomial pairing vanishes. This defeats the Reach test on this slot layout at arbitrarily large odd D, including $D\ge7$ as in the construction for a three-dimensional base block. For other parameter choices the instrument computes the actual last-slot mass. A false witness flag means this particular test did not certify a failure.

| K, equal raising and lowering | Squared mass in the last triple (rounded) | All polynomial pairings from the seed |
| ---: | ---: | ---: |
| 9 | 0.927532 | 0 |
| 21 | 0.936415 | 0 |
| 45 | 0.937296 | 0 |
| 99 | 0.937460 | 0 |
| 123 | 0.937474 | 0 |

**Even and odd as the two channels.** In the normalized basis let $D_{ee}=\rho^{(e-1)/2}$. Then $D^{-1}TD=Z+\sqrt\rho(A+A^*)$ is real symmetric at every finite cutoff. Its largest eigenvalue is at least 1 and its smallest at most −1, by testing an even and an odd unit vector. Take a unit right eigenvector of T at the largest eigenvalue and a unit left eigenvector at the smallest. All their polynomial pairings vanish. Each has at least half its squared mass in its designated parity: the off-diagonal part has norm at most $(1+\rho)\max(|a|,|b|)\le2$, whereas the opposite-parity diagonal differs from the corresponding eigenvalue by at least 2. This proves a zero all-pairs parity margin for even cutoffs as well. The diagonal similarity is used only on finite sections.

## A cutoff-independent Split obstruction

For $G=p(T)$, transposition in the normalized basis gives $G_{ji}=\rho^{j-i}G_{ij}$ for $j>i$. This follows from $TD^2=D^2T^{\mathsf T}$, an identity inherited by every polynomial with complex coefficients. Try to approximate an operator with entry 1 at $(i,j)$ and 0 at $(j,i)$. If the error norm is $e$ and $r=\rho^{j-i}$, the two entries enforce $e\ge |1-G_{ij}|$ and $e\ge r|G_{ij}|$, so $e\ge r/(1+r)$.

* For the even-parity unit shift down four energies, the 6-to-2 entry gives $\rho^4/(1+\rho^4)$ for every $K\ge6$. This numerical floor uses the unit-weight target.
* For consecutive triples, choose the previous block $t=J/2$ with J the three-site unit backward shift. Its square ideal contains $4t^2$, of norm one. Put that operation in the first slot and zero in all others. The 3-to-1 entry gives $\rho^2/(1+\rho^2)$ for every $K=3D$, $D\ge3$. Here $L(t)=4$ from the definition in §2. With $\tau=1/1024$, the paper's $24L\tau$ budget is $3/32$. Both $\rho=1$ (floor $1/2$) and $\rho=1/2$ (floor $1/5$) exceed that budget, even allowing unrestricted polynomials.

These are tests on one chosen FVLT family. The paper constructs a nilpotent extension close to the repeated previous block with its own couplings and embeddings. Our tagged matrices have eigenvalues outside the open interval (−1,1) and cannot serve as those nilpotent extensions. [Paper, §§2–3 and Lemma 3.2](https://hexagonmath.org/pdf/2612.00240v1#page=2)

## Verification scope

The [Lean module](RaisedLadder.lean) proves the concrete cubic coefficient for all K ≥ 4, the left-eigenfunctional column identity on every odd cutoff, polynomial blindness, endpoint cyclicity under nonzero edges, the endpoint-mass summation bound, propagation of weighted transpose symmetry to polynomial matrices, and the scalar error-floor inequality. The identification of normalized FVLT weights with the matrix reciprocity hypotheses and the even-cutoff spectral argument are written derivations. The cutoff experiments are exact rational calculations except for the displayed decimal mass fractions and a separate numerical eigenpair cross-check.

Nucleus strictly replayed 47 target constants against pinned dependencies, with zero partial or unsafe constants and zero failures. The Lean source SHA-256 is `5c1efc0fa61053fcb489777ed2ee4695ce46928b4a4296bb748166d2657f235f`. The full target receipt SHA-256 is `8645227f501a82b05c0df55561b542172c88ced6fe33406a7c8b51026c366356`.
