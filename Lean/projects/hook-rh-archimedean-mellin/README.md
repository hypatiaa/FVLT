# Hook-RH archimedean Mellin bridge

[Results and open comparisons](REPORT.md) · [Scout build and kernel audit](SCOUT_REPLAY.txt) · [QR algebra axiom audit](QR_AXIOM_AUDIT.txt) · [Staircase QR join kernel audit](SCOUT_QR_JOIN_REPLAY.txt)

The positive-diagonal Gaussian QR joint law now holds in every finite rank.
The checked staircase port identifies the leading block and evaluates the
ambient Gaussian Mellin moment using the pinned polynomial definitions and
the source-derived arithmetic. The marked Gaussian package preserves complex
phases and checks the adjoint transport under an explicit kernel comparison.
The direct pinned upstream import, the marked theta coefficient identity,
and the determinant and integral-lattice bounds on the common tuple remain open.
The replay uses no RH or GRH assumptions.

- [All-rank Gaussian QR](qr/README.md)
- [Staircase moment and Scout replay](staircase/REPORT.md)
- [Marked Gaussian comparison and Scout replay](marked-period/REPORT.md)

## Source attribution

The Hook-RH project accompanies Paul-Olivier Dehaye and Marcel Fröhlich's [*Normalizations and recursions in the Lean proof of GRH*](https://arxiv.org/abs/2612.04205). Its two modules here retain Paul-Olivier Dehaye's copyright and the Apache-2.0 license. The source pin is [Hook-RH at `4538757eb0ba0c5b9de6cdaca481639cc2c12858`](https://github.com/DataDotFoundation/Hook-RH/tree/4538757eb0ba0c5b9de6cdaca481639cc2c12858).

- `RelativeFock.lean` is copied from the [original Lean module](https://github.com/DataDotFoundation/Hook-RH/blob/4538757eb0ba0c5b9de6cdaca481639cc2c12858/HookRH/Complements/RelativeFock.lean).
- `RelativeFockBridge.lean` adapts the [original interface module](https://github.com/DataDotFoundation/Hook-RH/blob/4538757eb0ba0c5b9de6cdaca481639cc2c12858/HookRH/Complements/RelativeFockBridge.lean#L69) by using the standalone import name.

See the repository's [Apache-2.0 license](../../../LICENSE).
