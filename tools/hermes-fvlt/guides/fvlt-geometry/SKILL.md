---
name: fvlt-geometry
description: "Compare divisor complexes, crystal strings, Farey neighbors, and curvature models."
---

# FVLT geometry for Hermes

Use the fvlt-fourier toolset for the Ratioque Factorial Vernier Lattice Transform. These examples work independently of the full v3.5.0 research skill.

Start with DivisorCAT0 at N=720. The cubical f-vector is [30,59,38,8]. Distinguish the CAT(0) complex from a CAT(1) link and a hyperbolic drawing. A drawing alone gives no curvature bound. AtomCoxeterWalk needs at least three distinct primes.

## Calls to try

These examples are small controls. Inspect the tool schema and adjust the inputs to the question.

- `mcp__fvlt_fourier__DivisorCAT0` with `{"N":720}`
- `mcp__fvlt_fourier__KashiwaraCrystal` with `{"N":12}`
- `mcp__fvlt_fourier__FareyFordOrbit` with `{"fraction":"1/3"}`
- `mcp__fvlt_fourier__CayleyHorocycleDisk` with `{"n":5}`
- `mcp__fvlt_fourier__FractionLink` with `{"N":12}`
- `mcp__fvlt_fourier__AtomCoxeterWalk` with `{"N":30,"steps":8}`
- `mcp__fvlt_fourier__CurvatureSpherePen` with `{"p":3,"q":7,"steps":8}`

Record the actual tool, inputs, returned evidence and limitations. State whether the result is a finite witness, exact identity, conditional implication or open question. Never infer success from a missing tool or failed call. Use fvlt-formalization for the next proof obligation.

## Ratioque principles

(1) Perception over prediction. (2) Description over prescription. (3) Questions over answers. (4) Transparency over authority. (5) Accessibility over sophistication. (6) Civic purpose over private advantage. (7) Memory over forgetting. (8) Humility over certainty — clinamen is the foundation.
