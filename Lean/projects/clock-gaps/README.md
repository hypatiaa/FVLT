# Clock survivors, gcd layers and exceptional gaps

[Clock two](Clock2Residual.lean) and [the retained strip](Tail.lean) separate a common displacement from migration. [Clock three](Clock3Survivors.lean) and [exchange examples](Exchange.lean) distinguish offset, reinforcement and unmatched mass. [Isolate](Isolate.lean), [Locked](Locked.lean) and [Growth](Growth.lean) bound the cost of counting isolated terms without signs. [Anchor](Anchor.lean) checks an opposite-sign pair. Its cancellation is compatible with that unsigned obstruction.

[Dyadic](Dyadic.lean) and [Dyadic27](Dyadic27.lean) expand the block energy. [Gaps](Gaps.lean), [Gaps28](Gaps28.lean) and [Sparse](Sparse.lean) separate rescaling from bounds on exceptional contributions. [SmallGcdObstruction](SmallGcdObstruction.lean) gives consequences of a one-sided bound. [TypeOne](TypeOne.lean) centers the sieve count. [Mixed](Mixed.lean) gives the signed interaction law on squarefree inputs. [Mix29Obstruction](Mix29Obstruction.lean) tests weaker statements on abstract integers. These examples do not realize particular arithmetic inputs.

The uniform estimate for exceptional gaps and independent cancellation remain open.

## Checking the sources

Use Lean 4.36.0 with matching Mathlib and run `lake env bash replay.sh` here under that project environment. This regenerates the corresponding module logs and [direct references and assumptions](Refs64.log). The reference scan is restricted to named declarations in the listed namespaces. The direct references differ from the reading order.

The separate Init-only control uses Lean 4.35.0. Run `lean -o Mix29Obstruction.olean Mix29Obstruction.lean` and `LEAN_PATH=. leanchecker Mix29Obstruction` with that version. [Replay](Mix29Obstruction.log) omits the host name and retains the unused variable warning.

## Exceptional gaps after compensation

[Cap](Cap.lean) proves that the equal-cut direction rule admits every integer assignment bounded in absolute value by one on fixed pair support. This holds simultaneously across overlapping pairs. The all-positive assignment therefore attains the worst exception count in that class. A different assignment based on residues modulo six gives full reinforcement for pairs whose endpoints are congruent modulo six.

[Cap30](Cap30.lean) checks the all-positive sign law and shows why integer dilation cannot join two endpoints within one half-open dyadic interval. A joint sum test on every set of G plus one gaps would cap the exceptional count at G. The arithmetic proof of this stronger test for the Möbius weights remains open.

[PrimeLock](PrimeLock.lean) records when an added divisor reverses a pair sign and when a common multiple preserves it. The overload argument assumes a lower bound on the number of pairs across locked gaps, together with an upper bound per gap. The two final lemmas concern vanishing errors and repetition in abstract inequalities. They do not supply an arithmetic estimate.

[LockCount](LockCount.lean) proves a finite inverse-square bound. Its sieve transfer assumes coverage and separate bounds on block-boundary, square-factor and common-divisor losses, plus the stated size hypotheses. The source does not prove the eventual failure of every fixed prime prefix.

[Prime31](Prime31.lean) checks flip commutation, coprimality at locked gaps and periodic sign reinforcement. Its final cost inequality multiplies a given bound by a nonnegative factor. The full recurrence estimate is outside the proof.

Run `lake env bash replay65.sh` in the same Lean 4.36.0 environment to rebuild Mixed, Cap, Cap30, PrimeLock, LockCount and Prime31 and check their [direct references](Refs65.log). The controls concern the symbolic statements. No numerical scan is certified here.

## Signed contributions within one gap

For a reduced shift t in layer g, let PP count prime pairs, PC sum the signed products on mixed pairs and CC sum those on nonprime pairs. The band and common physical block restrict both endpoints. For Y = L⁴, G = ⌊√L⌋, the question is whether at most G eligible shifts in each layer g ≤ G have F = PP + PC + CC above ⌊Y/(Gg)⌋.

[Pc37](Pc37.lean) partitions failures by whether PP + CC already exceeded the budget. [Pooled](Pooled.lean) gives an abstract obstruction to deducing the count from a pooled total. [Pos36](Pos36.lean) relates prime pairs to block counts. For modules through Pc37, run `lake env bash replay66.sh` with Lean and Mathlib 4.36.0. The [reference audit](Refs66.log) records direct proof constants and axioms for the named declarations.

Continue to [prime neighbors, masked correlations and exact block alignment](alignment/README.md) for the next reductions. The uniform count remains open.
