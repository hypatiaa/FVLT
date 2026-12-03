# FVLT Fourier MCP tools · v0.4.0

Sixteen read-only instruments for exploring Fourier signals, divisor lattices, and the Factorial Oracle. Use the same computations from an MCP client or the command line. The conductor-transfer tool follows a signal between Fourier sectors and reports exact rational energies for the supported operators. Geometric tools label numerical coordinates separately.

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

Choose a **stdio** server. Set the command to the Python interpreter with NumPy installed and the arguments to `-B` and the path to the downloaded `mcp_server.py`. The client launches the process and communicates through standard input and output. Use `tools/list` to inspect the 16 tool names and their input schemas.

## Explore and replay

Open `conductor_transfer.html` in a browser to explore the built-in examples or import a result. For interactive calculations, run `python -B cli.py panel`. To replay the included tests, run

```sh
python -B -m unittest paper_tests transfer_tests regression_tests
```

The [four-slot operator paper](https://hypatiaa.github.io/FVLT/papers/isp-reply.html) walks through a finite example from Anthropic’s invariant-subspace construction. The [Fock kernel review](https://hypatiaa.github.io/FVLT/papers/fock-review.html) explains the Lean-verified degree-one projector and energy identity on the 720 shell.
