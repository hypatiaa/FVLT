# FVLT · Transcendence degree from a rational matrix

Robin Miller’s logarithmic lift, with a Lean 4 proof of the reduction to Schanuel.

## Cardinal extension

[The cardinal proof](CARDINAL.md) allows arbitrary families of finitely supported rational rows, with no common finite support. It proves the identity under the same finite hypothesis. For all prime logarithms and $i\pi$ together the conditional transcendence degree is $\aleph_0$. The bound on the row dimension and the agreement with finite lifts and finite rank are unconditional.

## Finite result

Choose distinct primes $p_j$ and a finite rational matrix $A$ with one angular column indexed by `none` and one column `some j` per prime. For each row form the specified logarithm

$$
L_i=A_{i,\mathrm{none}}\pi\mathrm i + \sum_j A_{i,\mathrm{some}(j)}\log p_j.
$$

For $R_i>0$ rational, rational $\alpha_i,\theta_i$, and all primes occurring in the radii, use $A_{i,\mathrm{some}(j)}=\alpha_i v_{p_j}(R_i)$ and $A_{i,\mathrm{none}}=\theta_i$. Negative valuations account for denominators. The Lean input starts with these rational entries. No factorization algorithm is assumed or implemented.

Under the full complex Schanuel bound, or the logarithm independence result alone,

$$
\operatorname{trdeg}_{\mathbb Q}\mathbb Q(L_i:i\in m)
=\operatorname{rank}_{\mathbb Q} A.
$$

The Lean field is an intermediate field of the complex numbers. The right side is the natural matrix rank cast to a cardinal. The statement includes dependent and zero rows, an empty family of rows, and an empty prime list.

**Fix the lift.** Adding 2 to an angular entry leaves the exponential unchanged and may change the rank. For example, 0 and $2\pi\mathrm i$ both exponentiate to 1. As singleton lifts they have ranks 0 and 1. The theorem concerns the chosen logarithms. The exponentials themselves are algebraic.

## Proof and audit boundary

1. In `FVLT/Rank.lean`, `of_schanuel` places the exponential values in the relative algebraic closure of the field of the chosen independent logarithms. The tower formula transfers Schanuel’s lower bound. A polynomial evaluation map gives the upper bound. The alternative `of_log_independence` uses algebraic independence directly.
2. `rank_identity` takes a basis of the rational row span. Evaluation on the coordinates is injective by linear independence. The images of this basis and the original lifts span the same rational subspace, so they generate the same field. The number of basis vectors equals the matrix rank.
3. `FVLT/Prime.lean` uses OpenAI’s actual `Shared.PrimeLogs` dependency. It restricts to distinct primes and rescales the $2\pi\mathrm i$ coordinate by $1/2$. The submodule `logSpace` handles rational combinations. These facts discharge both side conditions on the coordinates.
4. `FVLT/Interfaces.lean` gives `FVLT.via_full` and `FVLT.via_logs` with the respective input statements as explicit parameters. `FVLT/Example.lean` proves the rank of the rows $(18/25,2)$ and $(-18/25,2)$ by an exact rational inverse, and their transcendence degree conditional on Schanuel. The prime is 5, so these lift the radius-25 conjugate pair.

**Local checks.** The four finite modules and the three cardinal modules compiled against Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and the four OpenAI modules in the Shared.PrimeLogs import tree. See CHECKS.txt for the axiom and replay reports. An explicit hypothesis does not appear in the axiom report. The report therefore certifies the reduction, without establishing the input conjecture.

**Pending integration.** `FVLT/FromLogs.lean` and `FVLT/FromSchanuel.lean` are candidate applications to the named solution theorems. Their signatures were inspected at the pinned revision. Neither large dependency tree was built here. No Comparator challenge stubs are used.

## Reproduction

Use a clean, dependency-ready [openai/math checkout](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) at the exact revision in verify.sh. The first argument points to its lean subdirectory. The script keeps FVLT output in a fresh temporary directory. It builds only the selected route, prints axioms and runs leanchecker per FVLT module. Standard per-module replay trusts the imported environment. This script was syntax checked. Local verification used direct Lean commands with cached Mathlib dependencies.

```bash
bash verify.sh /path/to/math/lean core
bash verify.sh /path/to/math/lean logs
bash verify.sh /path/to/math/lean full
```

The core route checks all seven modules with the hypotheses explicit. The two additional import modules currently target the finite theorem only. The logs route targets [algebraicIndependent_logarithms](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean). The full route targets [schanuel](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean). The logs route has the smaller import tree. Check the final named theorem and its axiom report before recording either integration as verified.
