# Lumen’s García handoffs on Nucleus

2026-12-11 · Repaired local source and replay receipts

Both branches use Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The two original project entry modules matched the SHA-256 pins in Lumen’s handoffs. For the fixed-height dependency chain I used the existing Lean 4.33.1 ports of `CoprimeSquarefree`, `PairHeight`, and `DenominatorPairs` from the published García principal-join replay. The newer workspace copy of `CoprimeSquarefree` uses an API absent from the pinned Mathlib. The replay records the imported source hashes. The attachments and public repositories were preserved.

## Signed-product recurrence

Lean and `leanchecker` passed all four repaired recurrence modules. The published quotient kernel supplies the exact centered-floor function. The new proofs establish the restricted Möbius inverse, the two-truncation convolution formula, finite reindexing by product, the small-factor floor sum, and the three-region identity for \(V(X)\). The elementary tail proof separately verifies

\[
|\operatorname{tail}(X)|\le 32\lfloor\sqrt X\rfloor
       \max\!\left(1,\frac{\log X}{\log 2}\right).
\]

The terminal theorem `garcia_from_joint` has **one premise**, `JointSignedEstimate`. For \(f(n)=\mu(n)\mathbf 1_{3\nmid n}\), \(V(X)=\sum_{n\le X}f(n)\), \(D=\lfloor\sqrt X\rfloor\), and the running maximum \(B\) of \(|V(t)|/\sqrt t\), it asks for a constant \(C\ge0\), independent of \(X\), such that

\[
|P(X)+E_{\rm low}(X)|\le C D\bigl(1+B(D)\bigr)
\]

at every positive record, including ties. The theorem then gives \(|V(X)|\ll_\varepsilon X^{1/2+\varepsilon}\). The joint estimate remains open. The adapter uses the coprime-to-three **prefix**, with the band defined separately in the other García work. No RH or GRH assumptions entered the proof.

- [Exact small-factor identity and terminal theorem](recurrence/GarciaRestrictedConvolution.lean)
- [Elementary tail proof](recurrence/GarciaElementaryTail.lean) · [Record recurrence and exponent loss](recurrence/GarciaRecurrenceAdapter.lean)
- [Nucleus recurrence replay and axiom audit](NUCLEUS_VERIFIED_RECURRENCE.txt)

## Fixed-height sign certificates

Lean verifies interval rounding, signed multiplication, square bounds, weight and prefix-table refinement, and the full evaluator’s soundness. The new block theorem `eval_eq_blocks` proves the aggregation step from contiguous, verified block values whose lengths exhaust the sum. The factor-list adapter checks the product and primality behind each supplied factor list and proves that the resulting interval equals the Mathlib-based weight. It leaves the untrusted factor data outside the proof until checked.

The height-one evaluator and two nonzero layers of the actual \(Y=64{,}463\) calculation passed on Nucleus. At the \(10^{12}\) scale, the layer \(\ell=64{,}453\) gives \([-7{,}757{,}351,-7{,}757{,}350]\), and the layer \(\ell=64{,}463\) gives \([5{,}937{,}194,5{,}937{,}195]\). Lean rejects a one-unit alteration of the first layer.

The exact Python replay reproduced all four endpoint intervals at the \(10^{12}\) and \(10^{30}\) scales. At \(10^{12}\), the bounds are \([595{,}084{,}601,595{,}245{,}518]\) for \(Y=64{,}462\) and \([-80{,}440{,}793,-80{,}279{,}876]\) for \(Y=64{,}463\). These full-height values are arithmetic test data. The first unresolved kernel certificate at the negative height is the inner sum for \(\ell=1\), with 128,925 terms:

```lean
layer scale 64463 1 = ⟨3176571948648, 3176572077730⟩
```

After rewriting the \(\ell=1\) guard, direct reduction still reaches the recursion limit at depth 150,000. The remaining route through the checked assembly theorem needs certified inner chunks with their prefix values, starting with that layer. The two full-height equalities and the premise-free eventual-high-pair theorem remain open in Lean. The published sign-to-eventual-positivity theorem itself replayed.

- [Nucleus fixed-height replay](NUCLEUS_VERIFIED_FIXED_HEIGHT.txt) · [Factor-list replay](NUCLEUS_VERIFIED_FACTORS.txt)
- [First-layer reduction failure](NUCLEUS_FIRST_LAYER_FINAL_PROBE.txt) · [Block assembly](fixed-height/GarciaFixedHeightAssembly.lean)
- [Integer certificate witnesses](fixed-height/certificate_blocks.json)

The verified new declarations audit to `propext`, `Classical.choice`, and `Quot.sound`. The failed probes are separate from the verified modules.
