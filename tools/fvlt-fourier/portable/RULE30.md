# Rule30TernaryPen

[Open the viewer](https://hypatiaa.github.io/FVLT/tools/fvlt-fourier/rule30.html). Run `python -B test_rule30.py` for a finite replay from one black cell on a white background.

* `{}` selects `{"operation":"scan","t":9,"k":1,"modulus":2}`. One complete background survives. Its starting ages in corner order are 5912, 31486, 25204 and 29192. The colors nine steps later are 0, 1, 1 and 1.
* For scan choose integers 1 ≤ k ≤ t ≤ 15 with every set bit of k also set in t. The age modulus is 1, 2, 3, 5 or 7. This gives 325 selections. The 16 addresses with k = 0 are display guides only. Read paired bits of (t,k) from high to low, encoding 00, 10 and 11 as 0, 1 and 2.
* `{"operation":"completions"}` takes no other fields. At (6,2,1) eleven backgrounds lacked only 111. JEPA froze the deterministic XOR forecast 01010101000. Each predicted color agreed with its first subsequent observation through starting age 131071. The forecast assumes arrival. There was no model training, registered Comparator challenge or new proof. DivisorCAT0 checks the geometry of the sampled cube with switches 2, 3 and 5.

The tool reads bundled observations. It accepts no external data, files or adjustable time budget. Starting ages 0 through 32767 are grouped by residue and all off-stencil bits in the centered cone of width 2t+1. Positions from zero at the west are 2k followed by descending odd positions from 2k−1 to 1. The first switch varies fastest. Each example shows the first age per corner of the first maximum-coverage group, capped at 32 rows. Color means the center t steps later.

The [arbitrary-input derivative theorem by Wan Jiawen and Gemini Neon](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-055588) gives XOR one across each complete group here. Thus a complete group in a common residue excludes that period for onsets up to the earliest age of the group. The theorem supplies no deadline for a missing corner. These finite observations leave eventual periodicity open.

The pen draws visual inspiration from [Qiaochu Yuan’s 3-adic visualization](https://x.com/QiaochuYuan/status/2136719308281479640).
