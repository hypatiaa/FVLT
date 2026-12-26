# Graphs in The Arithmetic Atlas

## Quotients and divisor products

[Hub42](Hub42.lean) shows that an edge either stays in its class or witnesses a directed crossing between two different classes. A sequence of such crossings may have incompatible representatives in the intermediate classes. The second theorem proves connectivity after a single deletion in a product with a spare coordinate in each connected factor. [Replay](Hub42.log)

[HubQuotientSeparation](HubQuotientSeparation.lean) treats undirected graphs. The Cartesian product of two connected graphs with at least two vertices each has no cut vertex, no leaf and a four-cycle through each edge. If the factors have coprime moduli greater than one, multiplication identifies their divisor graphs with the divisor graph of the product. The examples include 720, 1001 and 720720. [Dependence on axioms](HubQuotientSeparation.log) · [Kernel replay](replay42.log)

These are necessary tests for a product. A four-cycle in an undirected graph alone supplies neither a directed diamond nor equality between composed maps. An editorial reading path has a different meaning from a constant reference in a Lean declaration. The theorems do not certify the extraction of the atlas graph or imply independent cancellation.

## Reproduction

Use Lean 4.35.0 with its matching Mathlib project. In this directory with the project environment active, put the working directory on LEAN_PATH and run the following commands.

~~~sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -DwarningAsError=true -o Hub42.olean Hub42.lean && leanchecker Hub42
lean -DautoImplicit=false -DwarningAsError=true -o HubQuotientSeparation.olean HubQuotientSeparation.lean && leanchecker HubQuotientSeparation
~~~
