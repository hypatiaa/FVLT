# Hall capacity and the six-position loop

PhaseReuse distinguishes opposite signed pairs from positive costs. SignedRecovery tracks the correction when removing rows. PolygonHall separates exact signed closure from the Hall inequalities for the remaining slots. DenseCut rules out dense matching at height 300482 conditional on externally enumerated counts, same-residue eligibility and slot coverage. With demand 9987620 against 9984889 available slots in class 1, at least 2731 smaller slots are needed. The same-residue repair takes these from 683 two-packet rows.

LoopSix studies a different graph. It permits selected cross-residue accounting while preserving source vectors by explicit tags. See the [finite experiment](loop-six/README.md). This does not establish native phase substitution, uniform Hall capacity or independent cancellation.

Use Lean 4.35.0 and matching Mathlib with SingleRosette and Dyadic built. Run the five modules above in order with the current directory on LEAN_PATH, using lean -o Module.olean Module.lean then leanchecker Module. Replay receipts have the module name and .log extension. Flow verification is external to Lean.

[Centered clock extension and finite checks](center/README.md). Replay Center after LoopSix.

[Weighted experiment and scope](weighted/README.md) · [Lean](Weighted.lean) · [audit](Weighted.log).

[Vernier experiment and scope](vernier/README.md) · [Lean](Vernier.lean) · [audit](Vernier.log).

[Duet experiment and scope](duet/README.md) · [Lean](Duet.lean) · [audit](Duet.log).

[Family study](family/README.md) · [Lean](Family.lean) · [audit](Family.log).
