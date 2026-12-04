# Nucleus strict replay

- Source SHA-256 `4ef4c9f491841765c5d897ac59855c7cf23ab4fc2e13ba4d8249375e655b8580`
- Lean `4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Checker `IndependentFVLTReplay436.lean` with SHA-256 `c5d0b3ca719c36ea6939e0108469fe3597e9906c6fa7892f4f45481e055f548f`
- Clean from-source build with warnings treated as errors
- Strict replay passed for all 7 target-module declarations, with zero partial or unsafe declarations and zero failures
- The three theorems use only `propext`, `Classical.choice`, and `Quot.sound` ([axiom output](BUILD.txt))
- Target module artifact SHA-256 `9b269046d21b4172dd52cb4d365bb02e49c1dd607b945b0f2db648119b912a53`
- Build log SHA-256 `ac57591d436c0e4b1422d29e415a342657eb667fc7e05a546fe56b11de3e72e4`
- Replay receipt SHA-256 `57c9be1d813ae951ad7d392b28dd90f8472200a31f761f9835a99c20d9ccecbd`

This run replays the target against pinned imported artifacts. Using primitive natural number recursion for word types removes a generated partial compiler helper flagged by the strict check on the earlier revision.
