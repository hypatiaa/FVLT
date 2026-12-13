# Oracle Access and Arithmetic Diagonals

**Robin Miller and Astra (OpenAI ChatGPT)**  
FVLT · Working Paper III · Revision 3 · 13 December 2026  
Ergo (Amazon), mathematical reviewer of the first draft

## Abstract

Which sets arise when we restrict the computational power of the listing in a diagonal argument? We characterize realizability by two requirements. The proposed diagonal must reduce to arithmetic truth, and the listing oracle must locate disagreements with each formula arbitrarily far out. Passing from any oracle to its jump strictly enlarges the family. At each finite jump, a separating example has the same ordinary Turing degree as true arithmetic. A further separation holds between all arithmetical listings together and listings computed by arithmetic truth. Lean verifies the criterion and separations in an explicit oracle model. Sections 6 and 7 distinguish this verification from the written translation to arithmetic formulas.

## 1. The listing is the resource

Let $p_n$ be the $n$th prime, starting with $p_0=2$. Work with index sets $A\subseteq\omega$, representing the selections $\{p_n:n\in A\}$. Let $\Phi$ be the effectively coded first-order arithmetic syntax of [1]. At input $n$ all free variables start at $n$. Write $[\varphi]$ for the set of indices satisfying $\varphi$, and $H$ for all such sets. Thus $H$ is the family of arithmetical sets. Closed sentences are permitted. Distinct codes count as different formulas even if their meanings coincide.

Let $T$ be the set of codes of true sentences of ordinary arithmetic, with malformed codes treated as false. We effectively translate between ordinary syntax and the relational syntax of [1]. Given a set $X$ as an oracle, define

$$
D_f=\{n:n\notin[f(n)]\},\qquad
\mathcal D_X=\{D_f:f:\omega\twoheadrightarrow\Phi,\,f\le_T X\}.
$$

Only the listing algorithm receives $X$. The formulas themselves have no oracle predicate. In particular $D_f\notin H$ by disagreement at any index listing a proposed definition of $D_f$. For $X\le_T Y$ we have $\mathcal D_X\subseteq\mathcal D_Y$. Each family is countable because oracle programs have finite descriptions.

### A finite window still cannot tell

Given any finite prescribed pattern, put a false sentence at each requested one and a true sentence at each requested zero. Enumerate all syntax on the remaining indices. This computable surjection realizes that pattern, so even $\mathcal D_{\varnothing}$ is dense.

## 2. An exact test for a proposed diagonal

Write $A\le_m^X T$ when a total $X$-computable function $q$ satisfies $n\in A\iff q(n)\in T$. An $X$-computable function may depend on a fixed program for the proposed construction. It cannot ask membership questions of $A$ or $T$ unless $X$ already computes the answers.

### Theorem 1 — An exact realizability criterion

$A\in\mathcal D_X$ if and only if both conditions hold.

1. $A\le_m^X T$.
2. There is a total $X$-computable $w(\psi,b)$ which, for every formula $\psi$ and bound $b$, returns $n>b$ in $A\triangle[\psi]$.

**Proof.** Suppose $A=D_f$. At $n$ output the code of the negation of $f(n)$ with its free inputs set to $n$. This gives the reduction. To find a disagreement above $b$, form $b+2$ distinct double-negation variants of $\psi$. Search beyond $b$ for an occurrence of any of them under $f$. At most $b+1$ variants could have occurred at indices through $b$. Surjectivity guarantees termination. The diagonal disagrees there with $\psi$.

Conversely, enumerate all formulas computably as $(\psi_i)$. Reserve $k_0=w(\psi_0,0)$ and $k_{i+1}=w(\psi_{i+1},k_i)$. Since $w$ always returns an index above its bound, $k_0>0$ and $k_{i+1}>k_i$ for every $i$. Thus the reserved indices are pairwise distinct, and the assignments $f(k_i)=\psi_i$ never conflict. On input $n$, compute the increasing sequence until reaching or passing $n$. If $n$ was skipped, let $\sigma$ be the sentence coded by $q(n)$, using a fixed false sentence for invalid codes. Let $f(n)$ be the translation of $\neg\sigma$. This gives exactly the desired bit at every skipped coordinate. Reserved coordinates work by disagreement. The resulting $f$ is total, $X$-computable and surjective. ∎

### Corollary 2 — The join identity

Every $A\in\mathcal D_X$ satisfies $A\oplus X\equiv_T T\oplus X$, where $\oplus$ denotes the join of two sets.

**Proof.** The first condition gives one direction. Using $X$, for any sentence search the listing for its translated negation. Its diagonal bit answers the truth question. Treat an invalid code as a fixed false sentence. ∎

For a computable listing this recovers the result of [1]. Equality of joins alone gives no cancellation rule for $X$.

## 3. Strict growth at every jump

A set is $X$-immune if it is infinite and contains no infinite $X$-computably enumerable subset. Write $X'$ for the halting problem relative to $X$. We adapt the requirement strategy of Post [2] to pairs of coordinates.

### Lemma 3 — Infinite $X$-computable subsets on both sides

Every $A\in\mathcal D_X$ contains an infinite $X$-computable subset. The same holds for its complement.

**Proof.** Repeatedly apply the disagreement function of Theorem 1 to a fixed false sentence, then separately to a true one. Each strictly increasing enumeration has an $X$-decidable range by searching up to or past the queried index. ∎

### Lemma 4 — An immune selector

There is an $X'$-computable $X$-immune set $S$ meeting every pair $P_j=\{2j,2j+1\}$ in exactly one point.

**Proof.** Enumerate the $X$-computably enumerable sets as $W_i^X$. At step $i$, ask $X'$ whether some $x\in W_i^X$ lies in an as yet unassigned pair $P_j$ with $j>i$. This is an existential search relative to $X$ with finitely many excluded pairs. If yes, find one by enumeration and select the other point of that pair for $S$. Never revise an assignment. Default to the even point of each remaining pair. To decide pair $j$ it suffices to simulate the steps $i<j$. Every infinite $W_i^X$ meets some eligible pair at its step and loses a point. Thus none is contained in $S$. ∎

### Theorem 5 — Strict growth at every jump

For every oracle $X$, $\mathcal D_X\subsetneq\mathcal D_{X'}$. A witness $A$ can be chosen with $T\le_T A\le_T T\oplus X'$.

**Proof.** Use the selector $S$ above. At every unselected point list a true sentence. At the selected point of $P_{2i}$ list $\psi_i$, the $i$th formula of a complete enumeration. At the selected point of $P_{2i+1}$ list the translated negation of sentence code $i$, with the invalid-code convention of Theorem 1. This is an $X'$-computable surjection. Every unselected point gives diagonal bit zero, so $A\subseteq S$. If $A$ belonged to $\mathcal D_X$, Lemma 3 would give an infinite $X$-computable subset of $A$. This would be an infinite $X$-computably enumerable subset of $S$, contradicting Lemma 4.

For the degree bounds, query both points of $P_{2i+1}$. One bit is zero and the other is $T(i)$, so their disjunction recovers $T(i)$ without knowing $S$. Corollary 2 with oracle $X'$ gives the upper bound. ∎

## 4. Arithmetic listings and the truth oracle

Write $\mathcal D_{\mathrm{ar}}=\bigcup_{n<\omega}\mathcal D_{0^{(n)}}$, using the finite Turing jumps of the empty set. By Post's theorem this union consists exactly of diagonals from listings with arithmetical graphs. Each finite jump is computable from $T$ [2]. Thus at every finite step the preceding separating witness satisfies $A\equiv_T T$, just as a computable listing's diagonal does.

### Theorem 6 — Separation from all arithmetical listings

$\mathcal D_{\mathrm{ar}}\subsetneq\mathcal D_T$. A separating diagonal can again be chosen Turing equivalent to $T$.

**Proof.** Repeat the pair construction, now avoiding every infinite arithmetical set $[\psi_i]$. The query at step $i$ asks whether there exists an input satisfying $\psi_i$ in an unassigned pair of index greater than $i$. This is a single arithmetic sentence, formed effectively from $\psi_i$, $i$ and the finite exclusion list. Hence $T$ decides the query and finds a witness when one exists. As before only steps below $j$ can assign pair $j$. The resulting $T$-computable selector contains no infinite arithmetical subset. Apply the same listing construction as in Theorem 5. Its diagonal computes $T$ by the paired queries and is computable in $T$. Suppose $A\in\mathcal D_{0^{(n)}}$ for some $n$. Lemma 3 gives an infinite $0^{(n)}$-computable subset of $A$. By Post's theorem this subset is arithmetical. Since $A$ lies inside the selector, this contradicts the defining property of the selector. ∎

### When truth is already available

For $T\le_T X$ the exact test simplifies to

$$
\mathcal D_X=\{A:A\le_T X,\,A\notin H\}.
$$

Necessity follows from Theorem 1 and diagonal omission. Conversely use $X$ to decide $A$ and output a true or false sentence as the reduction requires. Also use $X$ to evaluate $\psi$ at each successive input until it disagrees with $A$. The search terminates above any bound, since finite changes preserve arithmetic definability.

A listing $f$ is hyperarithmetical if its graph $G_f=\{\langle n,m\rangle:m\text{ codes }f(n)\}$ is hyperarithmetical. Since $f$ is total, searching its graph computes $f$. Thus $D_f\le_T G_f\oplus T$ by Corollary 2. Arithmetic truth has degree $0^{(\omega)}$, and hyperarithmetical sets are closed under joins and Turing reducibility [3]. Hence $D_f$ is hyperarithmetical and lies outside $H$.

Conversely, for hyperarithmetical $A\notin H$, take $X=A\oplus T$. By the criterion above, some $X$-computable listing realizes $A$. Its graph is computable in the hyperarithmetical oracle $X$, as required. Allowing arbitrary oracles recovers [1].

## 5. What the separation measures

The selector's immunity excludes the diagonal from the smaller family. The paired truth coordinates independently give $T\le_T A$. In the rows below, the listing oracle is computable from $T$, so Corollary 2 supplies $A\le_T T$. Write $0$ for a computable oracle. In each row the witness $A$ has ordinary Turing degree $\deg_T(T)$.

| Listing available in | Excluded from | Obstruction |
|---|---|---|
| $0'$ | $\mathcal D_0$ | No infinite computable subset |
| $0^{(n+1)}$ | $\mathcal D_{0^{(n)}}$ | No infinite $0^{(n)}$-c.e. subset |
| $T$ | $\mathcal D_{\mathrm{ar}}$ | No infinite arithmetic subset |

Consider one block of four coordinates. Suppose the selector keeps the second point of the first pair and the first point of the second. Let $\top$ denote a true sentence. With $s_i$ the sentence for code $i$, the listing and resulting bits are

| $n$ | $4i$ | $4i+1$ | $4i+2$ | $4i+3$ |
|---|---|---|---|---|
| $f(n)$ | $\top$ | $\psi_i$ | $\neg s_i$ | $\top$ |
| $D_f(n)$ | $0$ | $1-[\psi_i](4i+1)$ | $T(i)$ | $0$ |

Here brackets in the last row denote the characteristic function. The left pair guarantees that every formula occurs. The right pair allows the reader to recover one truth bit by checking both positions, even if the selected position changes from block to block.

### Scope and next question

The witness construction proves a separation at the same ordinary degree. It does not classify all degrees realized by arithmetical listings. For example, must every $A\in\mathcal D_{0'}$ compute $T$ without help from $0'$? The join identity alone does not answer this question. No priority or novelty claim is made here. The accompanying Lean package is separate from that of [1].

### References

[1] R. Miller and Astra, [Definitional Complexity and Observational Invariance in the Prime Cube](https://hypatiaa.github.io/FVLT/papers/prime-hierarchy/), FVLT, Revision 3, Section 4. Sol contributed the observation on many-one equivalence in the computable case.

[2] A. W. Miller, [Lecture notes in Computability Theory](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf), 2008. See in particular Theorem 15.2 on Post's simple set construction.

[3] G. E. Sacks, *Higher Recursion Theory*, Springer, 1990, Part A, for hyperarithmetic background.

## 6. What the Lean proofs establish

The six modules use Mathlib's oracle-relative partial recursion. A total algorithm must have a derivation computing its output on every input. Theorem 1, the join identity and the two infinite-subset arguments are proved for any numbered syntax with the operations specified in **SyntaxData**. They include effective negated instances, a formula denying each truth query, constant formulas and unbounded syntactic padding.

### Programs and the jump

Lean numbers the eight program constructors, including queries and unbounded search. Let $W_i^X$ contain the inputs on which program $i$ returns 1. The formal jump $J(X)$ combines three kinds of queries. They ask for a bit of $X$, whether $n\in W_i^X$, and whether some $n\in W_i^X$ has $\lfloor n/2\rfloor>b$. Lean proves program coverage and strict growth for this explicit oracle.

The usual degree comparison is a written argument. The last two queries are existential searches relative to $X$, using dovetailing for the last. Conversely, composing a program with the constant-one output map makes its halting domain a positive-output row. This transformation on codes is effective. Thus $J(X)$ has the ordinary jump degree.

The formal selector always moves to a pair beyond the previous pair. It rejects a point in the current row if one is available there or farther out. Otherwise it advances to a fresh pair. A search for the next recorded pair supplies a fixed parity for any skipped pair. This variant preserves the exclusion proof.

### Finite levels and the scope of the comparison

Start with $B_0=\{0\}$ and iterate $B_{i+1}=J(B_i)$. Lean's concrete numbering lists the rows at every level, together with constant queries and padding. Its truth set codes $n\notin B_i$ on input $\langle i,n\rangle$. Lean proves that the definable sets are precisely those computable at some finite level. It proves both strict separations and the corresponding degree bounds for this numbering.

The comparison with ordinary arithmetic uses Post's theorem and effective syntax translations. Section 7 spells out that step. Lean proves the general transfer rule and the result for downward-closed classes containing truth and closed under joins. The specific translations and the application to the hyperarithmetical sets remain written mathematics.

## 7. Comparing the two numberings

Two numberings may agree on which sets they define while differing in how a program finds definitions. We therefore need uniform translations. Here is the argument for the codes used in Section 6.

### From a row to a formula

At level zero, oracle membership is equality to zero. Given an arithmetic definition of $B_i$, express a positive output by the existence of a finite computation record. Check each oracle answer using that definition or its negation. A tail query adds an existential quantifier over the input with the required bound. The three tags of the jump thus give an arithmetic definition of $B_{i+1}$, effectively from the preceding definition. This translates any finite-level row and any closed negative query into arithmetic.

### From a formula to a row

Conversely, compute a level and a decision program by recursion on the syntax, encoding assignments by numbers. Atomic tests are computable. Negation reverses the answer. For a disjunction lift both programs to the larger level by reading the embedded lower oracle. For an existential quantifier search for a witness using the previous decision program and return 1 on success. Positive-output membership for that search is a query at the next level. Each step transforms finite program codes effectively. Initializing the assignment at $n$ now gives the required unary row.

For a closed sentence use the same procedure on its negation. Asking whether the resulting row fails on input zero is one negative query at the next level, equivalent to the original sentence. Invalid sentence codes map to a fixed false query. In the other direction the preceding row translation supplies a closed sentence for each negative query.

### Why the range transfers

To transfer Theorem 1, translate the target formulas to source formulas before calling the disagreement algorithm, and translate the source truth questions to target truth questions after applying the reduction. This is the rule proved in Lean as **recode**. Applying it both ways preserves the diagonal family for every fixed oracle. It requires no computable choice of representatives from semantic equivalence classes.

The [source package and replay record](https://github.com/hypatiaa/FVLT/tree/main/Lean/projects/oracle-diagonals) describe the exact hypotheses. The local checks cover six modules and 73 named results. They do not constitute an independent Scout replay.
