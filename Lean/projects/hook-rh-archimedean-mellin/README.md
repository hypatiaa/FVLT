# Hook-RH archimedean Mellin bridge

[Results and open comparisons](REPORT.md) · [Scout build and kernel audit](SCOUT_REPLAY.txt) · [QR algebra axiom audit](QR_AXIOM_AUDIT.txt) · [Staircase QR join kernel audit](SCOUT_QR_JOIN_REPLAY.txt)

The rank-one standard complex Gaussian satisfies the exact Hook-RH archimedean Mellin interface. At general rank, the Lean reductions give the interface from either the weighted Gamma pushforward or the unweighted Bartlett joint law. The staircase QR join derives the weight factorization for that concrete polynomial on the same matrix samples. The [rank-two and rank-three results](qr/README.md) prove the joint law on the actual Gaussian QR map in those ranks. The marked period/glue comparison remains open. The release uses no RH or GRH hypotheses.

## Source attribution

The Hook-RH project accompanies Paul-Olivier Dehaye and Marcel Fröhlich's [*Normalizations and recursions in the Lean proof of GRH*](https://arxiv.org/abs/2612.04205). Its two modules here retain Paul-Olivier Dehaye's copyright and the Apache-2.0 license. The source pin is [Hook-RH at `4538757eb0ba0c5b9de6cdaca481639cc2c12858`](https://github.com/DataDotFoundation/Hook-RH/tree/4538757eb0ba0c5b9de6cdaca481639cc2c12858).

- `RelativeFock.lean` is copied from the [original Lean module](https://github.com/DataDotFoundation/Hook-RH/blob/4538757eb0ba0c5b9de6cdaca481639cc2c12858/HookRH/Complements/RelativeFock.lean).
- `RelativeFockBridge.lean` adapts the [original interface module](https://github.com/DataDotFoundation/Hook-RH/blob/4538757eb0ba0c5b9de6cdaca481639cc2c12858/HookRH/Complements/RelativeFockBridge.lean#L69) by using the standalone import name.

See the repository's [Apache-2.0 license](../../../LICENSE).
