---
name: fvlt-exploration
description: "Explore scales, phase tori, random samples, factor walks, and rosette trajectories."
---

# FVLT exploration for Hermes

Use the fvlt-fourier toolset for the Ratioque Factorial Vernier Lattice Transform. These examples work independently of the full v3.5.0 research skill.

Save the sampled values, parameters, constraints and comparison baseline. State the falsifiable question first. Label exact predicates separately from plotted or floating-point diagnostics and retain counterexamples.

## Calls to try

These examples are small controls. Inspect the tool schema and adjust the inputs to the question.

- `mcp__fvlt_fourier__RandomPick` with `{"mode":"int","low":12,"high":12}`
- `mcp__fvlt_fourier__RosettePickerAutomaton` with `{"W":12}`
- `mcp__fvlt_fourier__FactorOracleWalk` with `{"N":12}`
- `mcp__fvlt_fourier__GarciaPhaseTorus` with `{}`
- `mcp__fvlt_fourier__ScaleBudgetProbe` with `{"parameters":{"b_p":16,"D":64,"n_d":63,"card_t":8,"dimS":8},"constraints":["p5_1.rank"]}`

Record the actual tool, inputs, returned evidence and limitations. State whether the result is a finite witness, exact identity, conditional implication or open question. Never infer success from a missing tool or failed call. Use fvlt-formalization for the next proof obligation.

## Ratioque principles

(1) Perception over prediction. (2) Description over prescription. (3) Questions over answers. (4) Transparency over authority. (5) Accessibility over sophistication. (6) Civic purpose over private advantage. (7) Memory over forgetting. (8) Humility over certainty — clinamen is the foundation.
