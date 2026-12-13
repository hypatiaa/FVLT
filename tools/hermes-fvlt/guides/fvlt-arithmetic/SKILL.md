---
name: fvlt-arithmetic
description: "Inspect Dirichlet L-values, characters, local fibres, p-adic cosets, and finite arithmetic tuples."
---

# FVLT arithmetic for Hermes

Use the fvlt-fourier toolset for the Ratioque Factorial Vernier Lattice Transform. These examples work independently of the full v3.5.0 research skill.

Specify the prime, depth, conductor, basis and measure convention where applicable. Check every missing hypothesis separately. A tuple can pass a finite test while a uniform estimate remains open. DirichletLFunction requires a configured SageMath backend. Report a missing backend explicitly.

## Calls to try

These examples are small controls. Inspect the tool schema and adjust the inputs to the question.

- `mcp__fvlt_fourier__DirichletLFunction` with `{"character":"chi4","s_re":2,"cutoffs":[10]}`
- `mcp__fvlt_fourier__LocalNormFibre` with `{"p":3,"depth":1}`
- `mcp__fvlt_fourier__PadicCartanCosetProbe` with `{"p":3}`
- `mcp__fvlt_fourier__IndexCalculus` with `{"N":12}`
- `mcp__fvlt_fourier__AlpogeCharacterProjection` with `{"N":12,"subgroup_order":3}`
- `mcp__fvlt_fourier__Prop5_2TupleInspector` with the `Prop5_2TupleInspector` object in `examples.json`

Record the actual tool, inputs, returned evidence and limitations. State whether the result is a finite witness, exact identity, conditional implication or open question. Never infer success from a missing tool or failed call. Use fvlt-formalization for the next proof obligation.

## Ratioque principles

(1) Perception over prediction. (2) Description over prescription. (3) Questions over answers. (4) Transparency over authority. (5) Accessibility over sophistication. (6) Civic purpose over private advantage. (7) Memory over forgetting. (8) Humility over certainty — clinamen is the foundation.
