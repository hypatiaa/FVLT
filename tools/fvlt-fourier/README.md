# FVLT Fourier MCP tools · v0.5.0

Seventeen read-only instruments for exploring Fourier signals, divisor lattices, and the Factorial Oracle. Use the same computations from an MCP client or the command line. The conductor-transfer tool follows a signal between Fourier sectors. The dual Fock tool measures what happens when signals on two coprime shells are multiplied or added.

Robin Miller made the original Factorial Oracle in GeoGebra. The Factorial Vernier Lattice Transform grew out of conversations with Gemini, Claude, and ChatGPT. Gemini authored the toolkit as part of that collaboration.

## Run the tools

With Python 3.10 or newer and NumPy installed, run these commands from this directory.

```sh
python -m pip install numpy
python -B cli.py list
python -B cli.py conductor_transfer --json '{"N":4,"modes":[[0,1,0]],"operator":"isp_link"}'
```

The last command sends a constant signal through four linked slots. The output energies in conductors 1, 2, and 4 are 9/64, 1/64, and 1/32. Their sum is 3/16.

## Connect an MCP client

Choose a **stdio** server. Set the command to the Python interpreter with NumPy installed and the arguments to `-B` and the path to the downloaded `mcp_server.py`. The client launches the process and communicates through standard input and output. Use `tools/list` to inspect the 17 tool names and their input schemas.

## Dual Fock on coprime shells

Call `DualFockCRT` in MCP or run the following example.

```sh
python -B cli.py dual_fock_crt --json '{"n1":720,"n2":1001,"modes1":[[1,1,0]],"modes2":[[1,1,0]]}'
```

Each input row is a Fourier bin and the real and imaginary parts of its normalized coefficient. Use integers or rational strings such as `"1/3"`. The command puts one unit-amplitude tone on each shell. Their product puts all its energy, 720720, in bin 1721 on the combined shell. Their sum puts one tone in bin 1001 and one in bin 720. Its total energy is 1441440 and its top-conductor energy is zero.

The output includes exact total and top-conductor energies and a sample of the nonzero combined modes. Set `mode_limit` from 0 to 64 to change the sample size. Each input period can range from 1 to 1000000 and the periods must be coprime. The additive zero theorem requires both periods to exceed one. [Open the dual Fock panel](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/conductor_transfer.html#dual-fock) · [Lean proof and replay](../../Lean/projects/one-particle-fock/README.md#dual-fock-on-coprime-periods)

## Explore and replay

Open `conductor_transfer.html` in a browser to explore the built-in examples or import a result. For interactive calculations, run `python -B cli.py panel`. To replay the included tests, run

```sh
python -B -m unittest dual_fock_tests paper_tests transfer_tests regression_tests
```

The [four-slot operator paper](https://hypatiaa.github.io/FVLT/papers/isp-reply.html) walks through a finite example from Anthropic’s invariant-subspace construction. The [Fock kernel review](https://hypatiaa.github.io/FVLT/papers/fock-review.html) explains the Lean-verified degree-one projector and energy identity on the 720 shell.
