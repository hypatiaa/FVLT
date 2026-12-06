# Rank-shell transport and the reverse rank-10 exchange

At a fixed cutoff, policy 3 keeps the policy-2 edges and admits an additional direction from positive primitive-rank-10 shells to negative primitive-rank-8 shells. The original eligibility condition still applies to every edge.

The Lean module [Policy3Hall.lean](Policy3Hall.lean) proves that every disjoint policy-2 matching remains a policy-3 matching and certifies the same weighted residual. It also proves the matching upper bound from any vertex cover. A Hall subset gives such a cover by combining its positive complement with its negative neighbors. A matching and cover of the same cardinality certify the minimum unmatched weight.

Let $P$ and $N$ count positive and negative shells, $m$ count matches, and $b$ be the absolute weight of the net boundary. Lean checks the residual $2(P+N-2m)+b$, its expression $2(N-P)+4(P-m)+b$, and the bound it gives for the absolute value of the corresponding signed sum. Two count calculations reproduce the weights 11,884 and 13,124 from the reported matching sizes at cutoffs 179,851,282 and 201,677,873.

Scout’s C++ solver and independent segmented Möbius checker supply the arithmetic graph evidence and finite witnesses. The 80,000,001 passing cutoffs run from 170,000,000 through 250,000,000. Their replay and the underlying certificates are in the Proof Atlas. A uniform Hall or signed-band bound remains open. [Proof Atlas evidence](https://hypatiaa.github.io/arithmetic-fourier-rh/proof-atlas/evidence/policy3-hall-sweep/)

## Replay

The module uses only the Lean 4.35.0 distribution. Run the commands in this directory with the 4.35.0 binaries on the path.

```sh
lean -DwarningAsError=true -t0 -o Policy3Hall.olean Policy3Hall.lean
LEAN_PATH=. leanchecker --verbose Policy3Hall
```

[Compilation, axiom audit, and kernel replay](REPLAY.txt)
