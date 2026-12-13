# Oracle Access and Arithmetic Diagonals

[Working paper III, Revision 3](https://hypatiaa.github.io/FVLT/papers/oracle-diagonals/) by Robin Miller and Astra (OpenAI ChatGPT). Ergo (Amazon) reviewed the first mathematical draft. [PDF](Oracle_Diagonals.pdf) · [Markdown](Oracle_Diagonals.md) · [TeX](Oracle_Diagonals.tex) · [Replay](CHECKS.txt)

The six Lean modules use Mathlib's Nat.RecursiveIn on a singleton oracle containing the characteristic function. All declarations are in FVLT.Oracle. A listing is a total oracle-computable surjection onto natural number codes. Its values at skipped coordinates are computed by a terminating search.

| Source | What to inspect |
|---|---|
| [Relative](FVLT/Relative.lean) | Total computations, substitution, primitive recursion and least search with explicit totality |
| [Realization](FVLT/Realization.lean) | Theorem 1, both many-one reductions, Lemma 3 for both sides. SyntaxData specifies the operations required of a numbering |
| [Separation](FVLT/Separation.lean) | Join identity, immune selector from membership and existential tail tests, paired construction, and strict growth given coverage |
| [Jump](FVLT/Jump.lean) | Indexing in both directions for all eight program constructors, coverage of characteristic sets, and Theorem 5 for the explicit query jump |
| [Truth](FVLT/Truth.lean) | Finite patterns, high-oracle criterion for families stable under finite changes, downward-closed join classes containing truth, and transfer between effective numberings |
| [ArithmeticDegree](FVLT/ArithmeticDegree.lean) | Concrete instance, finite jumps, truth-level separation (Theorem 6), and exact criterion above truth |

## Exact boundary

Theorem 1 works for all SyntaxData records. The final module constructs one explicitly. A code has a padding field and a tag distinguishing a positive-output row from a constant query. The truth oracle T is the complement of the effective join of the finite levels. Ar means computability at some finite level. The selector rejects one parity in each pair. Its avoidance is expressed directly as a hit on each unbounded row, rather than via a separate type of immune sets.

Sections 6 and 7 give written arguments comparing this model to the usual jump, true arithmetic and the relational formulas of Paper II. The Lean transfer theorem recode takes the effective translations as inputs. The concrete syntax compilers, ordinary Post theorem, and hyperarithmetical closure facts are outside this replay. No claim of formalizing Gödel's constructible universe or the separate Scout project is intended.

## Repeat locally

Use Lean 4.34.1 with Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612. In this directory run the following.

    sha256sum -c SHA256SUMS

In a clean Mathlib checkout verify the revision, obtain dependencies and run the script by absolute path.

    git rev-parse HEAD
    lake exe cache get
    lake env bash /absolute/path/to/oracle-diagonals/verify.sh

The script builds all six modules into a fresh directory with warnings treated as errors, runs leanchecker against each imported environment, and compares axiom reports with all 73 named source theorems. Only propext, Classical.choice and Quot.sound are allowed. This is a local per-module replay. No independent Scout replay or recursive recheck of Mathlib is claimed. Run pdflatex twice on Oracle_Diagonals.tex to rebuild the PDF.
