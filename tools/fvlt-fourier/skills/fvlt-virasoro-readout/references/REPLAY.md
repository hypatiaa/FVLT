# Nucleus build and strict target replay

The three modules compiled with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` on Nucleus. Each run treated warnings as errors and strictly replayed the target module against the pinned imported artifacts. All printed theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The target audits found zero partial or unsafe declarations and zero failures.

| Module | Target declarations | SHA-256 of source | SHA-256 of remote kernel receipt |
| --- | ---: | --- | --- |
| `VirasoroOccupation.lean` | 15 | `3afc004e879ac31e9f143e26822669a61898aeeaf31d06c00cff8626296c5b14` | `8bef5a1750053293674eefa322b2024bc1f354630bfe5a8178243da076825fb3` |
| `VirasoroEnergyRecurrence.lean` | 5 | `cf845bb8ee6c753cecd11e10c9828c619202bbd96112b9d6848d7437d0edb615` | `be2491798dedb04ff5867a0d9a7ecf8b45dbc7d6cef42b163addc9f15072ea1f` |
| `VirasoroHilbertDomain.lean` | 29 | `779448fd144c0790cbc1159ac7701dcc33ff580143174db7458f393ee21a204c` | `bfcd89b904da2b482d295f37b5b1587aed57dd73c5f4579a885a5d089a293c69` |
