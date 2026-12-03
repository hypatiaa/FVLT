# FVLT Fourier MCP tools · v0.6.0

Eighteen read-only instruments for exploring signals, measurements, divisor lattices, and the Factorial Oracle. Use the same computations from an MCP client or the command line. Conductor transfer follows a signal between Fourier sectors. Dual Fock measures products and sums on coprime shells. Gram pairing compares an actual change with the change visible through a chosen set of probes.

Robin Miller made the original Factorial Oracle in GeoGebra. The Factorial Vernier Lattice Transform grew out of conversations with Gemini, Claude, and ChatGPT. Gemini authored the toolkit as part of that collaboration.

## Start here in your browser

Imagine four lights in a row, all shining equally brightly. Move each light's value one place to the right, put zero in the first slot, and turn the brightness down to one quarter. You started with `[1, 1, 1, 1]` and ended with `[0, ¼, ¼, ¼]`. A pattern that was perfectly constant now has a dip. Which waves do you need to describe it? [Open the Conductor Transfer viewer](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/conductor_transfer.html).

1. Under **Dataset**, choose **Invariant subspaces · four linked slots**. Set **Source conductor** to **1**. This isolates the constant input. Here a *conductor* means the number of steps a Fourier wave takes to repeat. On four slots, the possible repeat lengths are 1, 2, and 4.
2. Switch **Output conductor** between **1**, **2**, and **4**. The right-hand plot shows the part of the output with that repeat length. Its energy reads **9/64**, **1/64**, and **1/32**, respectively. The dip takes all three sectors to describe.
3. Check the result by hand. Here *energy* means adding the squared magnitudes of the four slots. The answer is `0² + (¼)² + (¼)² + (¼)² = 3/16`. The three Fourier energies add to exactly the same number. The graph gives you a picture, and the fractions let you check it.

**Try one change.** Choose **Cancellation · opposite phases** and select the transfer from conductor **8** to **4**. Two input waves reach the same output bin with amplitudes +1 and −1. Together they give zero. This is why the panel adds contributions to each bin *before* squaring. A transfer can exist even when a particular input makes it silent.

## What the controls mean

| Term in the viewer | How to read it |
|---|---|
| Period or shell `N` | The signal repeats after `N` sample positions. One complete turn through the samples is enough to describe it. |
| Fourier bin `k` | A wave that makes `k` turns in those `N` positions. Bin 0 is constant. A bin's conductor is `N / gcd(N,k)`. For example, on four slots bin 2 alternates and repeats every two steps. |
| Coefficient | The amount of one wave and where it starts in its cycle. The row `[k, real, imaginary]` stores both parts. `[1,1,0]` puts a unit wave in bin 1. The toolkit divides the forward Fourier transform by `N` to get these amplitudes. |
| Source → output | A cell answers “if I keep only this source conductor, how much reaches that output conductor?” Several sources can reinforce or cancel when played together. |
| Invariant sector | Every signal starting in this sector stays there under this operator. A single nonzero matrix entry going outside the sector shows it can leak. The `sector_invariance` readout checks the whole finite operator. |

The v0.4.0 transfer examples also include **Alpöge · normalized subgroup average**. On a 12-slot circle it averages over three positions spaced four slots apart. Bins 0, 3, 6, and 9 survive that averaging. The separate **character identities and phases** example keeps the *sum* before dividing by three and lets you inspect the phase of a surviving bin. These examples isolate finite steps readers can replay. [Four-slot companion paper](https://hypatiaa.github.io/FVLT/papers/isp-reply.html)

## Run the tools

To work through the built-in examples on a phone, the browser link above is enough. To calculate with your own inputs, download the toolkit ZIP from the release, extract it, and open a terminal in the folder containing `cli.py`. With Python 3.10 or newer, run the following commands. The first installs NumPy, the second lists the instruments, and the third repeats the four-slot experiment. On systems where Python is named `python3`, use that spelling throughout. [Toolkit download and setup](https://github.com/hypatiaa/FVLT/releases/tag/fvlt-fourier-v0.6.0)

```sh
python -m pip install numpy
python -B cli.py list
python -B cli.py conductor_transfer --json '{"N":4,"modes":[[0,1,0]],"operator":"isp_link"}'
```

In the JSON result, find `cells`. The three rows with `source` equal to 1 and `status` equal to `witnessed` contain the fractions from the browser example. In `output_modes`, a row such as `[0,"3/16","0"]` gives the output bin and its exact real and imaginary coefficients.

If your terminal changes the quotation marks in the JSON, run `python -B cli.py panel`, open the address it prints, and choose **Edit request**. Edit the numbers in the window and press **Run transfer**. On the public web page, **Import result** lets you open a JSON result you already saved.

## Connect an MCP client

Choose a **stdio** server. Set the command to the Python interpreter with NumPy installed and the arguments to `-B` and the path to the downloaded `mcp_server.py`. The client launches the process and communicates through standard input and output. Use `tools/list` to inspect the 18 tool names and their input schemas.

MCP stands for *Model Context Protocol*. It lets an AI application ask one of these tools to do the arithmetic and return the result. Once connected, try asking: “Use `ConductorTransfer` on four slots with a constant unit input and the `isp_link` operator. Show me the three output energies and add them.” You can compare the answer with the browser example above.

## Dual Fock on coprime shells

The first example tracks one signal through an operator. This new example starts with **two repeating signals**. One repeats every 720 steps and the other every 1001. Those numbers are *coprime*, meaning they share no factor greater than 1. At each step you can read both signals and either multiply or add their values. The combined circle has 720 × 1001 = 720720 positions. Here “top conductor” means the waves that need that entire circle to repeat.

In the [dual Fock viewer](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/conductor_transfer.html#dual-fock), each signal starts with a single wave in its own bin 1. Switch **Combine the two signals** between **Multiply** and **Add**. To read the bin numbers, notice that during one trip around the combined circle, the 720-step wave makes 1001 turns and the 1001-step wave makes 720 turns.

| What you do at each position | What appears on the combined circle | Total energy | Top-conductor energy |
|---|---|---:|---:|
| Multiply the two complex waves | Their phases add. The new wave makes 1001 + 720 = **1721** turns and needs the full circle to repeat. | 720720 | **720720** |
| Add the two waves | Both original waves remain, in bins **1001** and **720**. Each repeats over a shorter distance. | 1441440 | **0** |

The zero in the last cell has a specific meaning: the sum still has plenty of energy, all of it in shorter-period waves. In this toolkit the *one-particle Fock* description gives each Fourier bin its own variable. Selecting the variables for the top conductor keeps those waves, including their phases. Lean verifies this selection rule and proves that top-conductor energies multiply for product signals on coprime periods. [Lean proofs and replay](https://github.com/hypatiaa/FVLT/tree/297f3c64b3486bff06988be27bb267bfeea60ce1/Lean/projects/one-particle-fock)

Call `DualFockCRT` in MCP or run the following example.

```sh
python -B cli.py dual_fock_crt --json '{"n1":720,"n2":1001,"modes1":[[1,1,0]],"modes2":[[1,1,0]]}'
```

Each input row is a Fourier bin and the real and imaginary parts of its normalized coefficient. Use integers or rational strings such as `"1/3"`. Read `product.top_energy` and `additive.top_energy` for the two highlighted values in the table. In the mode list, `i` and `j` are the input bins and `k` is the bin on the combined circle.

The output includes exact total and top-conductor energies and a sample of the nonzero combined modes. Set `mode_limit` from 0 to 64 to change the sample size. Each input period can range from 1 to 1000000 and the periods must be coprime. The additive zero theorem requires both periods to exceed one.

## Which tool should I use?

See [Gram pairing](#gram-pairing) for a first example of a measurement that can miss a change.

These names are the ones your MCP client sees. Use `python -B cli.py list` for their command-line spellings, such as `factor_oracle_walk` for `FactorOracleWalk`.

| MCP tool | A question to start with |
|---|---|
| `GramPairing` | Which changes can my probes detect, and which directions could they miss? |
| `ConductorTransfer` | Which repeat lengths receive energy when I apply this operator to my signal? |
| `DualFockCRT` | What happens to two waves when I multiply or add them on coprime periods? |
| `AlpogeCharacterProjection` | Which waves survive a subgroup sum, and what phase do they acquire? |
| `RamanujanSpectrum` | How much of a complete signal's energy lies at each repeat length? |
| `FourierComb` | At this spin, does a tooth of the comb line up exactly? |
| `FactorOracleWalk` | At which factorial step does the phase order first drop for my integer? |
| `DivisorCAT0` | How are the divisors of an integer arranged when I change one prime exponent at a time? |
| `KashiwaraCrystal` | How do those divisors break into chains, and where does a chosen divisor sit? |
| `ArithmeticFourierEnergy` | Which terms contribute most to this finite arithmetic energy sum? |
| `FareyFordOrbit` | Which neighboring fractions and tangent Ford circles does this path visit? |
| `CayleyHorocycleDisk` | Where do the circles touch after mapping them into a disk? |
| `FractionLink` | Which fractions come from these divisor exponents, and which are Farey neighbors? |
| `MertensPen` | Where does the pen land after adding the Möbius signs up to my cutoff? |
| `GaussPen` | Where does the weighted sum of roots of unity land at my chosen frequency? |
| `RosettePickerAutomaton` | How often does each choice occur during one cycle of the picker? |
| `AtomCoxeterWalk` | When a drawing returns to a vertex, has the underlying walk also returned? |
| `CurvatureSpherePen` | How does the same sequence of turns behave on a sphere, a flat tiling, or a hyperbolic tiling? |

**Reading an exact result.** The transfer tool gives exact rational real and imaginary components and energies for its supported inputs. Wave plots and phase angles are numerical displays. In `FourierComb`, use the rational address and the alignment flag to decide whether a tooth landed. In `RamanujanSpectrum`, a complete period gives both coefficients and conductor energies, with a check against the total energy. A partial period gives coefficients only.

## Explore and replay

### Gram pairing

Imagine tracking a point in a plane with a sensor that measures horizontal position. The point moves from (0,0) to (0,3). It moved three units, yet the sensor reads zero change. **GramPairing** reports the movement, its measured effect, and a basis for all directions invisible to those probes. [Open the instrument](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/gram_pairing.html)

```sh
python -B cli.py gram_pairing --json '{"gram":[[1,0],[0,1]],"marked":[[0],[0]],"image":[[0],[3]],"probes":[[1],[0]]}'
```

The result gives a residual column (0,3), a measured change of zero, and an invisible direction (0,1). Add a second probe for vertical position by changing `probes` to `[[1,0],[0,1]]`. Now the measured change is (0,3) and the invisible space has dimension zero.

| Input | Meaning |
|---|---|
| `gram` | Hermitian form H. Use the identity for the ordinary complex inner product. Indefinite and degenerate forms are supported. |
| `marked` | Matrix F of initial vectors. Each column is one vector. |
| `image` or `transporter` | Supply exactly one. Provide final columns Y directly, or a square matrix g that gives Y = gF. With g supplied, the tool checks both preservation of H and invertibility. |
| `probes` | Independent choice of test vectors P, supplied as columns. Omit to use F itself. |
| `directions` | A basis S for the displacements you want to test, supplied as linearly independent columns. Omit to test the whole ambient space. |

Use row-major matrices up to 8 rows and 8 columns. An entry can be an integer, a rational string like `"2/3"`, or a pair like `["1/2","-2/3"]` for a complex number. The output writes each scalar as a pair of exact rational strings. A zero-width basis is written as an empty row for each ambient coordinate, for example `[[],[]]` in the plane.

Read `residual` for D = Y − F and `pairing_defect` for P*HD, where * means conjugate transpose. The columns of `ambient_kernel_basis` span exactly the directions in S that the probes miss. A zero reading certifies that all marked vectors stayed fixed when `separates_directions` and `residual_in_directions` both hold. The tool checks the supplied data. Applying that conclusion to a whole family also requires a proof that every admissible displacement belongs to the stated directions. [General Lean statements and replay](https://github.com/hypatiaa/FVLT/tree/main/Lean/projects/gram-pairing)

**Witt example.** Take the hyperbolic form `[[0,1],[1,0]]` and mark the first coordinate vector. The isometry `diag(2,1/2)` doubles that vector. Using the vector itself as probe yields zero, because it pairs to zero with itself. Switching the probe to the second coordinate detects the change exactly. Liu’s glued basis gives one use for this distinction. The tool does not establish the integrality, proximity, or descending-coordinate argument for an orbital family.

### Fourier transfer

To build your own finite operator in `ConductorTransfer`, choose `"operator":"sparse"` and enter rows in the order `[source bin, target bin, real, imaginary]`. Each row says how much of one input bin to send to one output bin. Repeated entries add. Unlisted entries are zero. The default operator is the identity, which passes each bin through unchanged. The transfer tool accepts periods from 1 through 1024.

The **Witt bracket · modes 1 and 7** dataset gives a signed example. Generator 1 sends mode 7 to bin 8 with amplitude −6. On the 720 shell that bin's conductor is 720 / gcd(8,720) = 90. The negative sign belongs to the amplitude. Squaring its magnitude gives a positive energy contribution.

Open `conductor_transfer.html` in a browser to explore the built-in examples or import a result. For interactive calculations, run `python -B cli.py panel`. To replay the included tests, run

```sh
python -B -m unittest gram_pairing_tests dual_fock_tests paper_tests transfer_tests regression_tests
```

The [four-slot operator paper](https://hypatiaa.github.io/FVLT/papers/isp-reply.html) walks through a finite example from Anthropic’s invariant-subspace construction. The [Fock kernel review](https://hypatiaa.github.io/FVLT/papers/fock-review.html) explains the Lean-verified degree-one projector and energy identity on the 720 shell.
