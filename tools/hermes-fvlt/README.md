# FVLT Fourier for Hermes Agent

Explore divisor lattices, Fourier energy, signed cancellation and Lean statements from Hermes. One local MCP server exposes **34 tools**. Seven guides give Hermes small working examples, interpretation limits and the eight Ratioque principles.

[Download the standalone ZIP](https://raw.githubusercontent.com/hypatiaa/FVLT/main/tools/hermes-fvlt/hermes-fvlt-0.22.1.zip) · [SHA-256](hermes-fvlt-0.22.1.zip.sha256) · [Tool reference](../fvlt-fourier/README.md) · [Example inputs](examples.json)

## Quick start

Install Hermes Agent and initialize a profile. Use Python 3.10 or newer and Node.js on PATH. The ZIP includes both source folders. It leaves Python, Node.js, Hermes and their dependencies to your own environment. SageMath is optional.

1. Extract the ZIP to a permanent location, or use a checkout of FVLT. Keep `tools/hermes-fvlt` alongside `tools/fvlt-fourier`.
2. Open a terminal in `tools/hermes-fvlt`. Use a dedicated Python environment. The installer records the current interpreter and the paths to both folders.
3. Install dependencies and test the server.

```sh
python -m pip install -r requirements.txt
python -B check.py
python -B install.py preview
```

The default check lists 34 schemas, checks guide coverage and makes 33 example calls. It skips the SageMath call. Preview prints a configuration fragment without reading your profile. Review the paths before installation.

4. Close Hermes for that profile. Replace the quoted path below with the directory containing its **config.yaml**. For example, a default Unix profile may use `"$HOME/.hermes"`. Named profiles have their own directories.

```sh
python -B install.py install --home "/path/to/your/hermes-profile"
```

5. Restart Hermes in that profile. Try this prompt.

> Use fvlt-geometry to call DivisorCAT0 with N = 720. Report the cubical f-vector and explain each count.

Expect **[30, 59, 38, 8]** for vertices, edges, squares and cubes. Ask for the actual tool output. If the tools are missing, review disabled tools and the profile's platform allowlists for `fvlt-fourier`. Setup preserves those policies.

## Configuration and rollback

Setup adds one entry under `mcp_servers.fvlt-fourier` and appends the guides directory to `skills.external_dirs`. It tests the server before saving. An existing conflicting server entry stops setup. YAML spacing can change. For manual setup, merge the two entries printed by `preview` into the corresponding mappings, preserving other entries. Do not replace your whole config with the preview.

Setup keeps a byte-for-byte copy named `.fvlt-config.backup` and a checksum record named `.fvlt-install.json` **inside your profile**. Keep the backup private. It may contain credentials. Leave the installation directory and Python environment in place while using the integration.

```sh
python -B install.py undo --home "/path/to/your/hermes-profile"
```

Undo restores the original bytes and removes the two setup files. It stops if the configuration or backup has changed. In that case, compare the two files locally and remove only the additions you made. Restart Hermes after changes.

## Seven guides

| Guide | Tools | First investigation |
| --- | ---: | --- |
| [Geometry](guides/fvlt-geometry/SKILL.md) | 7 | Count the cells of the divisor complex at 720. |
| [Fourier](guides/fvlt-fourier/SKILL.md) | 5 | Compare conductor energies and total energy. |
| [Arithmetic](guides/fvlt-arithmetic/SKILL.md) | 6 | Count a local norm fibre at prime 3 and depth 1. |
| [Cancellation](guides/fvlt-cancellation/SKILL.md) | 5 | Separate a fresh finite calculation from saved evidence. |
| [Operators](guides/fvlt-operators/SKILL.md) | 5 | Check whether the selected pairing detects a moved vector. |
| [Exploration](guides/fvlt-exploration/SKILL.md) | 5 | Inspect a phase torus or reproduce a sampled input. |
| [Formalization](guides/fvlt-formalization/SKILL.md) | 1 | List the bundled Lean statements and inspect hypotheses. |

Finite checks leave uniform bounds open. Translating a Lean statement does not check a proof. The guides work without a separate research profile or kernel file.

## Runtime and verification

- NumPy powers the Python server. The installer uses ruamel.yaml. For the two Node.js shell instruments, set `FVLT_NODE` to the Node executable before setup if needed. Some large fresh policy 3 runs require a C++20 compiler. Selected algebraic fields require SymPy.
- `DirichletLFunction` requires SageMath. Set `FVLT_SAGE_PYTHON` to a Sage Python executable before setup, or make Sage available on PATH. The server also supports a user-configured SSH worker. If configured, it sends calculation inputs to that worker. See the [server guide](../fvlt-fourier/README.md). No SSH configuration is included.
- The following checks run separately. The Hermes check takes the Python executable from an existing Hermes Agent installation. It starts an isolated temporary profile and exercises actual discovery and dispatch. It depends on Hermes's internal Python APIs and does not test your live profile's filters. Add `--sage` to require all 34 calls.

```sh
python -B -m unittest -v test_install
python -B check.py --hermes-python "/path/to/hermes/python"
python -B check.py --sage
```

### Verification for 0.22.1

On Windows with Python 3.14 and Node.js 24, the default stdio and isolated Hermes checks each passed 33 example calls. Hermes discovered all 34 tools and seven guides. The suite checks response structure and selected reference values. Six installer tests cover configuration preservation, empty profiles, conflicts, failed checks, later edits and damaged backups.

The packaging environment denied the SSH connection to SageMath. The independent FVLT service returned the expected value of approximately 0.915965594177219 for the conductor-four character at 2. The packaged SageMath call still needs verification on a host with Sage access.

## Rebuild

Run `python -B build.py` in this folder to write the ZIP and its SHA-256 sidecar. The builder checks the [pinned server hashes](server.sha256) against the sibling server and the repository's LICENSE and NOTICE. It includes only named source files and writes a SHA-256 manifest inside the archive. Use the [matching server snapshot](https://github.com/hypatiaa/FVLT/tree/350e172b42cc97699077ece63105440fd5e0d280/tools/fvlt-fourier) if the sibling server has advanced.

FVLT is the Ratioque Factorial Vernier Lattice Transform by Robin Miller and contributors. See the repository [LICENSE](../../LICENSE) and [NOTICE](../../NOTICE) for attribution and scope.
