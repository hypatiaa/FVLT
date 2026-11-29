# Replaying the spaced-tail proof

Run `python3 replay.py` on Linux with Python 3, Git, Lean 4.35.0, and a built checkout of Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Set `LEAN_PACKAGES` to the Lake packages directory containing that checkout. Set `LEAN_BIN` to the directory containing `lean` and `leanchecker` if the standard elan toolchain path differs on your machine.

The seven files in `predecessors/` supply the comparison windows, the character polynomial, and the continuous mixed-moment reduction. Their imports descend through the published `clog-block-matching` project, the Farey character bridge, and an earlier arithmetic-Fourier build. The replay accepts these historical inputs in three forms.

| Available history | Replay behavior |
| --- | --- |
| All 49 matching historical objects | Set `PREFIX21_LEAN_LIBRARIES` to their colon-separated directories. The replay verifies each SHA-256 and compiles the remaining 21 modules from source. |
| The 15 matching arithmetic-Fourier and crystal objects | Use the same variable and place the published `clog-block-matching` source directory alongside this project. The replay also compiles the 34 matching-project modules. |
| All matching predecessor sources | Use `python3 replay.py --from-source`. Supply extra roots in `PROJECT_SOURCES` if needed. The replay resolves imports by module name and SHA-256 and rebuilds the entire project tree above Mathlib. |

The exact source hashes for the 15 historical objects are in `ANALYTIC_SOURCES.sha256`. Some earlier arithmetic-Fourier fragments and the assembled `Verified.lean` have since changed in the published arithmetic-Fourier project. A fresh machine needs the matching earlier sources or historical objects. This packet distributes the seven immediate comparison and mixed-moment sources and the licensed Salt sources. The 34 matching-project sources are available in the sibling project. [Historical matching project](https://github.com/hypatiaa/FVLT/tree/625ece4fa503b3c9dcc75e45153be2b6da664c6d/Lean/projects/clog-block-matching)

Use `python3 replay.py --list` to inspect the resolved build plan. Each compiled module is passed to `leanchecker`. The final audit checks the transitive axioms of every public theorem in the seven new modules and requires both `AtlasLog.Huxley.uniform_spaced_tail` and `AtlasLog.Huxley.equal_mixed_moment`. A separate audit checks the upstream kernel estimates. The vendored Salt files retain their original notices and license. [Whole-packet script](replay.py) · [Kernel replay and attribution](KERNEL_REPLAY.md)
