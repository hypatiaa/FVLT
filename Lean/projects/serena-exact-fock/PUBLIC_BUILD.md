# Reproduce the walker and Fock proofs from public sources

The name `Serena` in these files is a Lean namespace. This directory supplies the walker definitions and their proofs. No private repository, model weights, conversation data, Hermes profile, SSH access, or GitHub token is required.

The [Zeno](../tensor-geometry-transfer/zeno/ZenoPostulate4.lean) and [pairing](../tensor-geometry-transfer/zeno/HilbertPairing.lean) proofs have a [separate Lean 4.35.0 build](../tensor-geometry-transfer/zeno/HilbertPairing.replay.txt). Neither imports the walker. The following instructions cover the **Lean 4.36.0** arithmetic and complex examples in [section 4 of the follow-up](https://hypatiaa.github.io/FVLT/viewers_latest/zeno-hilbert-fock.html#s04).

## Build on Linux

Start in an empty directory with Git, Python 3.9 or later, and Elan on PATH. The first build downloads public packages. Allow disk space for Mathlib. Keep Physlib's committed Lake manifest in place.

```sh
set -eu
git clone --depth 1 --filter=blob:none --sparse https://github.com/hypatiaa/FVLT.git
git -C FVLT sparse-checkout set Lean/projects/serena-exact-fock
git clone --filter=blob:none https://github.com/leanprover-community/physlib.git
git -C physlib checkout --detach 9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0
elan toolchain install leanprover/lean4:v4.36.0
(
  cd physlib
  lake exe cache get
  lake build QuantumInfo.States.Pure.Braket QuantumInfo.States.Pure.Qubit Mathlib.Tactic Mathlib.Analysis.Fourier.ZMod Mathlib.Algebra.MvPolynomial.PDeriv Mathlib.Analysis.SpecialFunctions.Complex.Log Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Rat.Defs
)
python3 FVLT/Lean/projects/serena-exact-fock/check_public.py "$PWD/physlib"
```

[Physlib](https://github.com/leanprover-community/physlib/tree/9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0) supplies QuantumInfo. Its [manifest](https://github.com/leanprover-community/physlib/blob/9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0/lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). If the download cache is unavailable, omit the cache command and allow Lake to compile the dependencies.

## What gets checked

[check_public.py](check_public.py) checks the dependency revisions, Lean version, and nine source hashes against [SHA256SUMS](SHA256SUMS). It clears inherited Lean lookup paths, asks Lake for the dependency environment and copies only the nine source modules to an empty temporary build directory. It compiles each module with trust level zero and runs leanchecker. A successful run prints nine PASS lines ending with Evaluate.

| Module | Local imports |
|---|---|
| [Route](Route.lean) | None |
| [ArithmeticWalk](ArithmeticWalk.lean) | Route |
| [ExactFock](ExactFock.lean) | ArithmeticWalk |
| [FockCheck](FockCheck.lean) | None |
| [VernierPhoton](VernierPhoton.lean) | None |
| [Walker](Walker.lean) | FockCheck, VernierPhoton |
| [Branch](Branch.lean) | Walker |
| [Realize](Realize.lean) | ArithmeticWalk, Branch |
| [Evaluate](Evaluate.lean) | ExactFock, Realize |

The [public-source replay](PUBLIC_REPLAY.txt) checks the nine target modules against prebuilt dependencies. This is separate from the historical [vector round trip](NUCLEUS_REPLAY.txt), whose original replay driver assumes a particular host. Neither the codec nor the tokenizer participates in the nine-module Lean build.
