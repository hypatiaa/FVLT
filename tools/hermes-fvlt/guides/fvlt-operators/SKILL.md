---
name: fvlt-operators
description: "Test Virasoro commutators, Fock sectors, Gram pairings and operator symmetries."
---

# FVLT operators for Hermes

Use the fvlt-fourier toolset for the Ratioque Factorial Vernier Lattice Transform. These examples work independently of the full v3.5.0 research skill.

Specify domain, order, projection and normalization. Supply all ordered coefficient rows per simultaneous orbit. A vanishing probe pairing can coexist with a moved vector. Polynomial identities alone do not settle completed-space domains.

## Calls to try

These examples are small controls. Inspect the tool schema and adjust the inputs to the question.

- `mcp__fvlt_fourier__VirasoroReadout` with `{"mode":"hilbert_example","cutoff":1}`
- `mcp__fvlt_fourier__GramPairing` with `{"gram":[[0,1],[1,0]],"marked":[[1],[0]],"transporter":[[2,0],[0,"1/2"]]}`
- `mcp__fvlt_fourier__OperatorSymmetry` with `{"mode":"signal","signal":[1,0,0,0],"operation":"mirror"}`
- `mcp__fvlt_fourier__FockDegreewiseProjection` with `{"n1":720,"n2":1001,"terms":[{"labels":[1721,9167],"re":1},{"labels":[9167,1721],"re":1}]}`
- `mcp__fvlt_fourier__DualFockCRT` with `{"n1":720,"n2":1001,"modes1":[[1,1,0]],"modes2":[[1,1,0]]}`

Record the actual tool, inputs, returned evidence and limitations. State whether the result is a finite witness, exact identity, conditional implication or open question. Never infer success from a missing tool or failed call. Use fvlt-formalization for the next proof obligation.

## Ratioque principles

(1) Perception over prediction. (2) Description over prescription. (3) Questions over answers. (4) Transparency over authority. (5) Accessibility over sophistication. (6) Civic purpose over private advantage. (7) Memory over forgetting. (8) Humility over certainty — clinamen is the foundation.
