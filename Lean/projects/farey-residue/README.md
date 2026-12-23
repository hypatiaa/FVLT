# Residue constraints on Farey groups

[Previous mediant study](../farey-mediant/README.md) · [All 42 supplied measurements](results.csv)

Keep all 46 intervals of the order-12 Farey sequence unsplit. Let j/m be a center. For half-sum magnitudes a ≤ c and height h, group rows by interval, floor(c/h) and the residue u of e = ma − jc modulo q. Keep the signed and absolute residual sums, Y = Σc² and the residue of C = Σc in the key. This gives a congruence for T = Σac. Intersect the existing integer interval for T with that class and then double its endpoints for the cross contribution.

After dividing by g = gcd(m,q), the reduced equation and a Bézout certificate give spacing q/g. The [Lean proof](Residue.lean) takes those conditions explicitly. The Python procedure computes the data and compatible endpoints.

## Six cutoffs

Widths below are doubled. The first six width columns use h = 4. The last column uses h = 2. Modulus 1 means no residue information.

| Cutoff | Cap | q = 1 | q = 2 | q = 4 | q = 8 | q = 9 | q = 16 | h = 2, q = 1 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 482,615,921 | 21,968 | 33,006 | 30,590 | 26,526 | 20,620 | 18,976 | 13,812 | 9,766 |
| 919,873,361 | 30,329 | 42,796 | 39,260 | 32,804 | 23,998 | 21,750 | 14,822 | 12,450 |
| 1,247,382,503 | 35,318 | 62,768 | 58,962 | 51,672 | 40,698 | 37,498 | 27,190 | 18,996 |
| 1,673,812,049 | 40,912 | 86,140 | 80,704 | 70,084 | 54,852 | 49,566 | 36,312 | 25,852 |
| 2,305,187,501 | 48,012 | 119,210 | 113,544 | 102,428 | 84,408 | 79,794 | 60,796 | 36,838 |
| 3,267,115,703 | 57,158 | 93,018 | 87,748 | 77,116 | 60,768 | 55,622 | 42,420 | 28,250 |

The width and the bill must each fit floor(√cutoff). Each setting independently charges one scan over n survivors, 47 endpoint words and four 64-bit words per occupied group. This payload model excludes generation, temporary memory, indexing, runtime and validation.

At 3,267,115,703 the cap is 57,158. Among the tested height-four settings, q = 9 is the least expensive pass at bill 34,078 and width 55,622. Modulus 16 gives width 42,420 at bill 35,402. Height two without residues gives width 28,250 at bill 27,758. Across all six cutoffs that simpler control is strictly narrower and cheaper than every tested height-four q ≥ 4. Modulus 2 is cheaper on all six and fails the width target each time.

For the masked forecasts, both no-residue controls were visible. All 30 predictions underestimated width and overestimated occupied groups. In the table file, before refers to the already grouped interval before applying the congruence. Exact counts groups left with one candidate. The last two columns give forecast width and group count for the masked settings.

## Post-reveal comparison

[Height-two measurements](post.csv) use the same six cutoffs. The separate [follow-up proof](Narrow.lean) checks modulus 16 against the height-two baseline with no residues. It leaves the intermediate moduli as numerical evidence. Each setting has its own standalone bill. The masked forecasts above do not include this follow-up.

## What Lean verifies

Run `lean +leanprover/lean4:v4.35.0 FILE.lean` separately for each source. Compiler logs include the source digest and axiom queries. Lean checks the algebra, the conditional key encoding, and the supplied width, bill and pass-count comparisons. Forecast errors and between-method dominance were checked directly on the CSV. Row generation and masking remain outside Lean. No uniform bound follows.

### Group rows by signed residue

Keep the Farey intervals unsplit. At center j/m each group shares a residue u of ma − jc modulo q. Summing the row equations gives mT ≡ jY + uC modulo q, where T sums ac, Y sums c² and C sums c.

[Lean · grouped](Residue.lean) · [Compiler log](Residue.log)

### Keep only the residue of the sum

Replacing C by its residue modulo q preserves the congruence for mT. The experiment packs this value into the group key. Compression of the integer and the cost of more occupied groups are separate questions.

[Lean · compressed](Residue.lean) · [Compiler log](Residue.log)

### How far apart can candidates be?

Divide m and q by their greatest common divisor g. A Bézout identity for the reduced pair shows that compatible values of T differ by a multiple of q/g. Sharing a factor with the center denominator therefore reduces the spacing.

[Lean · spacing](Residue.lean) · [Compiler log](Residue.log)

### When does a group have one answer?

Two compatible values of T inside an interval shorter than q/g must coincide. This establishes at most one candidate. Existence requires consistency. Compare this threshold with the interval for T before doubling its endpoints.

[Lean · unique](Residue.lean) · [Compiler log](Residue.log)

### Four bits within the key

A key below 2⁶⁰ and a residue below 16 can be packed into one 64-bit word and recovered by division and remainder. This checks the encoding under explicit field limits.

[Lean · packing](Trial.lean) · [Compiler log](Trial.log)

### All thirty intersections narrow the interval

All 30 grouped widths at height four with q greater than one initially exceed the cap. Intersecting each group with its congruence strictly narrows every total. The bills fit in all 42 supplied rows. Narrowing alone need not reach the target.

[Lean · limits](Trial.lean) · [Compiler log](Trial.log)

### Compare the simpler height-two control

At height four the tested moduli 2, 4, 8, 9 and 16 pass on zero, zero, two, three and five of six cutoffs. The height-two control without residues passes all six. It beats the tested height-four moduli from four upward on both width and bill. Modulus two costs less but never passes.

[Lean · counts](Trial.lean) · [Compiler log](Trial.log)

### After reveal, combine height two with modulus 16

In a separate follow-up on the same six inputs, modulus 16 at height two narrows every interval compared with height two alone. All six bills still fit. At the largest cutoff width drops from 28,250 to 6,922 and the bill rises from 27,758 to 35,854. Each setting is priced as a standalone run.

[Lean · followup](Narrow.lean) · [Compiler log](Narrow.log)

