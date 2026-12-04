GitHub reading copy of the [locked FVLT v3.5.0 kernel](https://github.com/hypatiaa/FVLT/blob/b80b78416f853eea79083bef0af3a83c7fce8722/skills/fvlt/kernel_v3_5_0.md?plain=1). Operator names use upright math lettering for GitHub’s equation renderer.

<a name="kernel-L1"></a>

# Ratioque: Factorial Vernier Lattice Transform

<a name="kernel-L3"></a>

## FVLT v3.5.0 | Locked kernel of record | 3 December 2026

This edition, locked by Robin Miller on 3 December 2026, incorporates the December Lean results on polynomial Virasoro modes, conductor measurements, and coprime CRT shells. Read [the ambient action](#ambient-polynomial-virasoro-action) and [the Fock measurement](#fock-states-and-conductor-measurement) for their present standing. The original numbered coprime proposals retain their individual historical assessments. The preceding locked release is [v3.4.1](https://github.com/hypatiaa/FVLT/blob/b80b78416f853eea79083bef0af3a83c7fce8722/skills/fvlt/kernel_v3_4_1.md).

<a name="kernel-L7"></a>

### Inherited release record · v3.4.1

**Version:** 3.4.1 (current; point release on the locked v3.4.0; label assigned by saphir 2026-11-04: "I like the point release label", for the proposed v3.4.1; **LOCKED release of record** by saphir 2026-11-04: "v3.4.1, lock it"; release records in `docs/releases/v3.4.1/`). It supersedes v3.4.0 (SHA-256 `0d6beee233602502576c1d0eedfe5a586e66f1b4e4b8a1858c39189d872ec1a2`, LOCKED by saphir 2026-11-03) and applies to its bytes one correction, adopted by saphir 2026-11-04 ("I approve"; PR #76): the §9.4 Ford-circles row of Part II / II.5 no longer says only that a map from Vernier phasor paths to Ford-circle arcs is undefined. A short row now points to an untagged note directly below the table, which states the Lean-verified lifted-data map of FF-3 (shared theorem library v23) and keeps arcs, maps from phasor values or paths, and dynamics undefined and interpretive. The change is declared in `kernel/post-v3.4.0/CORRECTIONS.json` and recorded in `kernel/post-v3.3.1/repairs/2026-11-04/ff3-ford-9.4-row/`. The note carries no native tag: no native item is added, and no status label or native tag changes. No standing is upgraded. The v3.4.0 version record follows as history. **v3.4.0:** 3.4.0 (minor release on the locked v3.3.1; label assigned by saphir 2026-11-03: "lets go", in answer to the proposed v3.4.0; **LOCKED release of record** by saphir 2026-11-03: "v3.4.0, lock it"; release records in `docs/releases/v3.4.0/`). It supersedes v3.3.1 (SHA-256 `e49533088843e2cd0a1c531c4d8ba113ea30113e8135a15c17c040bdfca3e0e0`, LOCKED by saphir 2026-10-30) and adds to its bytes one declared native item under the item-addition policy adopted by saphir 2026-11-03 (`docs/governance/KERNEL_ITEM_ADDITIONS_v0_2.md`): Rmk 9.7j.1 (Part II / II.17, directly after Rmk 9.7j), the symmetric chain decomposition of $\mathrm{Div}(N)$ by the diagonal $\mathfrak{sl}_2$ crystal tensor rule, classical and cited, from candidate v0.1.2 in `docs/investigations/RMK_9_7j_1_symmetric_chains_2026-11-03/`. With it come its VII.2a concordance row, a VII.9 citation note and the release-scope count. The changes are declared in `kernel/post-v3.3.1/CORRECTIONS.json`; the item-index row, with a Lean link for finite instances and general rank lemmas only, is the new file `kernel/post-v3.3.1/ITEMS_ADDED.json`. The added item enters with the status in its tag; no existing status label or native tag changes, and no standing is upgraded. The v3.3.1 version record follows as history. **v3.3.1:** 3.3.1 (point release on the locked v3.3.0; label assigned and **LOCKED release of record** by saphir 2026-10-30: "v3.3.1, lock it"; release records in `docs/releases/v3.3.1/`). It supersedes v3.3.0 (SHA-256 `35ca26ee4cc68fee56013a769070eb14240ddf8aa8376b038a29c3d470e2b5ce`, LOCKED by saphir 2026-10-28) and applies to its bytes one correction, adopted by saphir 2026-10-30 (PR #69): guard G2 of Lemma II.23.9a no longer identifies the branch change $c\mapsto -c$ with the sign of $n_6$ or with chirality χ, and Rmk II.5a states the sign of $n_6$ as the $y$-axis reflection $z\mapsto-\bar z$, with the lock bookkeeping for the item-locked II.23.9 text. The changes are declared in `kernel/post-v3.3.0/CORRECTIONS.json` and recorded in `kernel/successor/repairs/2026-10-30/15-g2-n6/`. The kernel text follows the verified Lean $y$-reflection law (modules FVLTYReflectionV1 and FVLTN6YReflectionV1; saphir 2026-10-30: "our kernel needs to comply with the lean"). No status label or native tag changes, and no standing is upgraded. The v3.3.0 version record follows as history. **v3.3.0:** 3.3.0 (minor release on the locked v3.2.7; label assigned by saphir 2026-10-28: "v3.3.0"; **LOCKED release of record**, saphir 2026-10-28: "lock the kernel", on the corrected candidate `3e32818ea4e12957a53b4e85d8dcd16213d7f52653995102c14258603f85e6bc`; an earlier lock, on `edb6528a5b8c46c4c5e9b3286d311dfa1259185f074312db9497fdc1a93eaae6`, was superseded before publication because its release records were incomplete; release records in `docs/releases/v3.3.0/`). It supersedes v3.2.7 (SHA-256 `b8266896dad305356faa76c7248338d3aed37115f8c434f7727475f28ad42a81`, LOCKED by Robin 2026-10-20: "I lock it"); v3.2.7 superseded v3.2.6 (SHA-256 `4a23d62e15ada3819defe6919e56fe9f2ef6a9a10eb7f5c4082e4b6b442cdb94`, locked by Robin 2026-10-12), which superseded v3.2.5 (SHA-256 `ac53e75b73c42f185248464e3daf856a3dd3fd98b56dfff971341b80b10717ef`). Relative to v3.2.7, this release applies the reviewed successor corrections: the integrated corrections of 2026-10-24 and repair topics 1–14, as 292 replacement hunks declared against the pinned v3.2.7 bytes in `kernel/successor/CORRECTIONS.json` (290 excluding the two header hunks; including the footer metadata hunk and the 2026-10-24 integrated corrections) and recorded in `kernel/successor/repairs/` (summary in the v3.3.0 changelog below). Item standings, limitations and not-claimed clauses are as recorded in the item tags and the post-v3.2.5 concordance (Part VII); no status is upgraded, and no Goldbach, RH/Landau or centered-comb standing is raised.

**Release scope:** Unsupported universal statements are withdrawn or scoped rather than retained as theorems; all 186 inherited native item identities and their order are kept, and v3.4.0 inserts one declared native item, Rmk 9.7j.1 (`RMK-9.7j.1-SYMMETRIC-CHAIN-DECOMPOSITION`, Part II / II.17, directly after Rmk 9.7j), for 187 native item identities in total. Where the text below says "successor draft", it means this release's text as changed from v3.2.7. Twenty-three declared, reviewed replacements change text that was item-locked in v3.2.7; the list is complete with respect to five lock sources: (a) item-locked folds in `kernel/next/ITEMS.json`, (b) native-tag lock fields, (c) in-body item-lock records, (d) version-history item-lock records and (e) bodies described as locked; all 108 lock-word occurrences in the v3.2.7 kernel are classified (`docs/releases/v3.3.0/scripts/locked_span_intersections_v2.py`): in the Farey II.5g–k fold, REPAIR14-A-11, REPAIR-HUNK-041 and REPAIR-HUNK-042; in Goldbach II.23.5c–e, REPAIR-HUNK-133, REPAIR-HUNK-134 (Def II.23.5e defining sentence: $\Lambda_G(r)$ for any positive integer $r$, comparator use at even $N \ge 4$) and REPAIR14-PR60-LAMBDAG; in II.23.9, REPAIR14-C-02-POINTER, REPAIR-HUNK-146 and G2-N6-CHI-PARENTHETICAL; in Thm II.3c, REPAIR-HUNK-024; in Rmk II.5f, REPAIR-HUNK-040; in Rmk 9.7z, REPAIR-HUNK-101 to REPAIR-HUNK-109; in Note 14.5, REPAIR-HUNK-230; in Cor 14.5a, REPAIR-HUNK-231 and REPAIR14-D-09. Three of these correct the mathematics of locked statements: G2-N6-CHI-PARENTHETICAL (Lemma II.23.9a guard G2: the branch change $c\mapsto -c$ is no longer identified with the sign of $n_6$ or with chirality χ), REPAIR-HUNK-040 (Rmk II.5f(i): "the path graph on $V$" becomes the induced subgraph on $V$ of the integer path, generally a union of paths) and REPAIR-HUNK-101 to REPAIR-HUNK-109 (Rmk 9.7z: the locked iff is weakened to sufficiency, with necessity open; its lock record is relabelled "Historical lock"). Separately, under source (e), Lemma 9.7a (REPAIR-HUNK-087 to REPAIR-HUNK-089) and Rmk 9.7h (REPAIR-HUNK-112 to REPAIR-HUNK-114) are described as locked (v3.1.21 "three locked bodies"), lock scope not recorded; Note 9.3a.1 has no hits. The historical attestations and item locks of all these items cover the original bytes only, and this release does not renew them. No status is upgraded. Eleven native tags change against v3.2.7, each by a reviewed correction: Thm 6.2, Thm 8.14a and Thm 8.20h.3 are withdrawn to open (proved/unconditional to conditional/open) and Rmk 8.20h.4 is downgraded (unconditional to open); in Rmk 9.7z the iff is weakened to sufficiency (necessity open); Rmk 1.2 and Rmk 3.6 split their labels into unconditional and interpretive parts; Def 5.1, Def 5.2, Rmk 9.4a and Note 9.4b change their dependency lists only. The v3.3.0, v3.3.1, v3.4.0 and v3.4.1 release standings cover the assembled kernel as a whole; they do not re-attest the edited item-locked text.

<!-- v3.4.1 changelog (point release on the locked v3.4.0; label assigned by saphir 2026-11-04: "I like the point release label", for the proposed v3.4.1; LOCKED by saphir 2026-11-04: "v3.4.1, lock it"; release records in docs/releases/v3.4.1/): apply the correction adopted by saphir 2026-11-04 (PR #76), declared in kernel/post-v3.4.0/CORRECTIONS.json and recorded in kernel/post-v3.3.1/repairs/2026-11-04/ff3-ford-9.4-row/: FF3-FORD-9.4-ROW (Part II / II.5, §9.4 Ford circles: short row plus an untagged note stating the Lean-verified lifted-data map of FF-3, shared library v23; arcs, maps from phasor values or paths, and dynamics stay undefined and interpretive; a correction narrowing the scope of the old statement that no map was defined). Outside every item-lock span. No native item added; no status label or native tag changes; upgrades no standing. --> <!-- v3.4.0 changelog (minor release on the locked v3.3.1; label assigned by saphir 2026-11-03: "lets go", in answer to the proposed v3.4.0; LOCKED by saphir 2026-11-03: "v3.4.0, lock it"; release records in docs/releases/v3.4.0/): add one declared native item to the locked v3.3.1 under the item-addition policy adopted by saphir 2026-11-03 (docs/governance/KERNEL_ITEM_ADDITIONS_v0_2.md), declared in kernel/post-v3.3.1/CORRECTIONS.json and built by tools/build_successor_kernel_v2.py: SCD-RMK-9.7j.1-ITEM (Rmk 9.7j.1, symmetric chain decomposition of Div(N) by the diagonal sl2 crystal tensor rule; RMK-9.7j.1-SYMMETRIC-CHAIN-DECOMPOSITION directly after RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION; from candidate v0.1.2, sha256 fd13dc858a80ba76704e25f96b8b7c726174107b9cffa34766363dc57ea527bf); bookkeeping SCD-CONCORDANCE-VII2a, SCD-BIB-VII9 and SCD-RELEASE-SCOPE; item-index row in kernel/post-v3.3.1/ITEMS_ADDED.json. The 186 inherited native identities are kept in order, plus one addition (187). No existing status label or native tag changes; edits no item-locked text; upgrades no standing. --> <!-- v3.3.1 changelog (label assigned and LOCKED by saphir 2026-10-30: "v3.3.1, lock it"): apply the correction adopted by saphir 2026-10-30 (PR #69) to the locked v3.3.0, declared in kernel/post-v3.3.0/CORRECTIONS.json and recorded in kernel/successor/repairs/2026-10-30/15-g2-n6/: G2-N6-CHI-PARENTHETICAL (Lemma II.23.9a guard G2: the branch change c ↦ −c is not the sign of n6 and not chirality χ; edits item-locked II.23.9 text, a correction to the mathematics of a locked statement, without renewing its attestation); N6-II5a-SIGN-AS-Y-REFLECTION and N6-II5a-CONTACT-GUARD (Rmk II.5a: the sign of n6 is the y-axis reflection z ↦ −z̄; outside the II.5a S2 lock span); lock bookkeeping G2-N6-LOCK-NOTE-VII2a, G2-N6-CONCORDANCE-ROW and G2-N6-RELEASE-SCOPE-a/b/c. No status label or native tag changes; upgrades no standing. --> <!-- v3.3.0 changelog (label assigned by saphir 2026-10-28; LOCKED by saphir 2026-10-28: "lock the kernel"; an earlier lock was superseded before publication): apply the reviewed successor corrections to the locked v3.2.7, declared in kernel/successor/CORRECTIONS.json and recorded in kernel/successor/repairs/: the integrated corrections of 2026-10-24; repair topics 1–13 of 2026-10-25 (1 divisor objects, lenses and finite actions; 2 algorithm and output cost models; 3 Vernier phases, spin and contact rules; 4 channel tilt, persistent state and walk boundaries; 5 crystal coordinates, grades and projected fibres; 6 chirality sufficiency and symmetry states; 7 measurement operators, phase and diagnostics; 8 factorial bridge selection and finite examples; 9 ordered profiles and transport scope; 10 analytic and geometric comparison boundaries; 11 categorical, signal and completion domains; 12 interpolation and iteration domains; 13 status, notation and source navigation) with the Opus follow-up; topic 14 of 2026-10-28, read-review corrections with fix rounds 1–4 (PR #67, cleared by Astra at 4c89fba). 292 replacement hunks (290 excluding the two header hunks). Adds the successor notation entries (VII.8). Edits item-locked text (complete for the five lock sources (a) to (e), 108 lock-word occurrences classified; docs/releases/v3.3.0/scripts/locked_span_intersections_v2.py) by 22 replacements: REPAIR14-A-11, REPAIR-HUNK-041 and -042 (Farey II.5g–k fold); REPAIR-HUNK-133, -134 and REPAIR14-PR60-LAMBDAG (Goldbach II.23.5c–e); REPAIR14-C-02-POINTER and REPAIR-HUNK-146 (II.23.9); REPAIR-HUNK-024 (Thm II.3c); REPAIR-HUNK-040 (Rmk II.5f, a correction to the mathematics of a locked statement); REPAIR-HUNK-101 to -109 (Rmk 9.7z, locked iff weakened to sufficiency, necessity open); REPAIR-HUNK-230 (Note 14.5); REPAIR-HUNK-231 and REPAIR14-D-09 (Cor 14.5a); without renewing their attestations. Also edits Lemma 9.7a and Rmk 9.7h, described as locked (v3.1.21), lock scope not recorded. Upgrades no standing; 11 reviewed native-tag changes, with Thm 6.2, Thm 8.14a and Thm 8.20h.3 withdrawn to open, Rmk 8.20h.4 downgraded to open and the Rmk 9.7z iff weakened to sufficiency. Keeps C-01 unresolved. Release records in docs/releases/v3.3.0/. --> <!-- v3.2.7 changelog (LOCKED by Robin 2026-10-20): apply errata W1 (Def 5.2 weighted Ramanujan sums: Kluyver-form formula, basis sentence narrowed to A_N, attribution narrowed to [FGK14, Thm 3.15]) and the additive VII.2a notes R1, R2b, G4 on II.23.9; errata records in docs/errata/next/. --> <!-- v3.2.6 changelog (LOCKED by Robin 2026-10-12): fold the Robin-locked II.23.9 entry; fold independently cold-passed, fixed-numbered Farey II.5g–II.5k; fold ATTESTED Goldbach II.23.5c–e with the [GS20] normalization citation, retaining seated: false; apply corrections KG-04, KG-06, KG-07, BIB-01, KG-04-VII8, COMB-M-VII8 and L93-SCOPE. Farey and Goldbach were item-locked by Robin on 2026-10-12 with their reviewed standings and limitations preserved; lock records are in docs/releases/v3.2.6/. -->
**Basis:** Atlas-general divisor-lattice architecture. FVLT is an atlas-general framework for divisor lattices, Vernier harmonic instruments, exact-conductor signal analysis, finite Hasse/crystal realizations, and factorial-shell worked instances; $\mathrm{Div}(720)$ is retained only as a named 720 factorial-shell / 1001 complement instance, not as substrate, mandatory base, universal center, or global atom.
**Status:** v3.2.0 is a conservative correction baseline. Active theorem status is narrowed where the audit found overreach: the atlas is primary, Vernier divisor recovery is restricted to the $t_2=1$ reference specialization, scalar line energy and full conductor-subspace energy are separated, Hasse and harmonic Hilbert registers are separated, and the old coprime Virasoro/Fock branch is preserved only as non-normative research/history.

<!-- ANNOTATION VOCABULARY (frozen v2.2)
     register:   proved | definitional | remark | interpretive | empirical | conditional | example
     status:     unconditional | conditional | empirical | definitional | interpretive | open
     provenance: original | classical | adapted
     depends:    comma-separated item numbers (e.g., 3.14, 4.9) | none
     id format:  PREFIX-NUM-SLUG  PREFIX ∈ {THM, DEF, COR, RMK, OBS, NOTE, EX}  SLUG ≤40 chars uppercase
     v2.7.x lived-practice qualifiers cleared by audit: `structural`, `structural scope`
-->

<!-- v3.0 changelog (Robin Miller + Claude + Chris/ChatGPT + Muse Spark/Meta AI, May 2026):

     v3.0 is the atlas-first full fold of v2.7.14. v2.7.14 theorem content is
     unchanged; only the universe-of-discourse and the document architecture
     change. The kernel was written as if Div(720) were the substrate; v3.0
     reframed Div(720) as an instrument selection. The v3.2.0 audit correction narrows that further: Div(720) is a worked factorial-shell / bridge instance, while the substrate is
     the positive atlas A_N = {Div(n) : n in N>0}, with signed completion
     A_Z^× = {Div^+(n), Div^-(n) : n in N>0} (oriented two-sheeted).

     Seven-part architecture installed:
       Part I    Substrate
       Part II   Instruments
       Part III  Atlases and Structural Classes
       Part IV   Dynamics and Walk Grammar
       Part V    The 720 Factorial-Shell and 1001 Complement Instance
       Part VI   Applications, Tooling, and AI
       Part VII  Status, Scope, Open Problems, Notation, Bibliography

     Companion-spine §C / §E / §F / §G remain routed (not body-folded);
     core representation content covered by Part II / II.17 (Rmk 9.7j
     crystal-graph), the quarantined Part II / II.22 (§13 Fock branch, provenance only), and Part V / V.13
     (§8.7 spinor-tensor 720-specific use).

     v3.0-alpha (frozen splice, May 14, 2026) is the immediate predecessor;
     it folded only §A / §B / §D as core sections and routed all other
     v2.7.14 content. v3.0 (full fold) folds everything in. The v3.0-alpha
     "Same cardinality, different structure" clarification of A_N vs A_Z^×
     is preserved in Part I / I.3.

     No theorem content changed. All status labels preserved verbatim.
     The §9.7 cluster is unfolded into Part II + Part III + Part VII per the
     v3.0 fold map. §8 / Appendix K is integrated into Part V. §5 transform
     is split across Part II / II.7-II.11 (per Rule 9, not flattened). §13
     Fock branch carried in full at Part II / II.22 as provenance only (per Rule 10, not
     collapsed into Rmk 9.7j). §14 Limit Structures carried at Part VII /
     VII.5-VII.6 (per Rule 11, not buried).

     v3.0 notation additions in VII.8 (new in v3.0, not v2.7.14):
       A_N, A_Z^×, Div^+(n), Div^-(n), <=_A, ^_A, v_A, sigma(n)
     These are flagged as v3.0 additions in the Notation glossary, not as
     preserved v2.7.14 notation.

     Three-stack provenance: Robin Miller (architectural direction; substrate
     phrasing; conversion-mode call; landing-order specification; fold-map
     verdicts; outline verdict; File 3 green-light), Claude (fold-map
     enumeration; outline assembly; full-fold splice), Chris/ChatGPT (Phase
     1.a discipline pass complete per section; three-stack audit packet for
     v3.0-alpha; narrow four-check scope), Muse Spark/Meta AI (external
     reviewer; not invoked for full-fold task itself).
-->

---

<a name="kernel-L79"></a>

## How to read this document

The kernel is organized into seven parts. Each Part answers one question:

| Part | Question |
|---|---|
| I — Substrate | What exists? |
| II — Instruments | How is the substrate measured, visualized, transformed, or read? |
| III — Atlases and Structural Classes | What kinds of atoms or regimes appear across the substrate? |
| IV — Dynamics and Walk Grammar | How do walks move? |
| V — The 720 Factorial-Shell and 1001 Complement Instance | What survives as the local 720/1001 worked instance once the atlas is primary? |
| VI — Applications, Tooling, and AI | What is the framework for? |
| VII — Status, Scope, Open Problems, Notation, Bibliography | What is proved, what is conditional, what is open? |

Every claim carries a status label from the frozen v2.2 vocabulary. The status partition is not annotative — it is the integrity contract that makes an atlas-first architecture survivable.

Theorem content is preserved where the audit leaves it active. Universe-of-discourse is reframed: theorems framed as "about the substrate" in v2.7.x are reframed as "atom-local," "instrument-local," or "atlas-internal" in v3.0, and v3.2.0 further corrects statements whose prior status exceeded the supplied evidence.

**Dual-reference convention (v3.0).** Every subsection in Parts I–VII carries a three-line header block — `**Source:**` (original v2.7.14 / v3.0-alpha label), `**v3.0 location:**` (Part-number address), `**Status:**` — to keep the full fold auditable against v2.7.14. Original theorem / remark / note labels are preserved both in the per-subsection header block and inline within each moved block. New Part-number addresses are *added*, not substitutions: original v2.7.14 numbering remains visible for audit throughout. The structured *forward* inverse of these `Source:` headers — resolving a v2.7.x §-label to its v3.0 Part address(es), with a dedicated §9.7 cluster detail table — is the fold concordance at Part VII / VII.2a.

**Roots-of-unity register discipline (v3.1.18).** Phase claims in the helix family, the atlas, and the §9.7 embedding are stated first in roots-of-unity form; degrees and decimals are display annotations only — labels for human sight, not the object. A "30° rotation" is, in kernel language, multiplication by $\zeta_{12}$; a visual zero is an algebraic cancellation among roots of unity (e.g. $1 + \omega_6^3 = 0$). For the $\Omega = 2$ slice of the constant exponent-two six-prime crystal (every exponent equal to $2$, e.g. $N = 30030^2$; the ring placement depends on the common exponent and is stated here only for this profile), the outer hexagon and inner star are the two $\mu_6$-cosets of $\mu_{12}$ — $\langle\omega_6\rangle$ (outer, even $\zeta_{12}$ powers) and $\zeta_{12}\langle\omega_6\rangle$ (inner star, odd powers) — and the inner star's two triangles are the $\mu_3$-cosets $\zeta_{12}\langle\zeta_3\rangle$ and $i\langle\zeta_3\rangle = \zeta_{12}^{3}\langle\zeta_3\rangle$. Metric magnitudes such as $\sqrt{3}/3$ are *not* roots of unity; they live in the conductor-enlarged real subfield under the $\sqrt{\cdot}$ clause of Lemma 9.7q (Part II / II.15). This is a representation discipline, not a theorem: no kernel claim is expanded. *Degrees are labels for human sight; roots of unity are the object.*

The Lucretian governing principle — *naturae species ratioque*, the look and logic of nature — frames the document. Full statement: Part VII / VII.3.


**Register separation contract (v3.2.0).** The following registers are distinct even when they share divisor labels:

1. **Atlas/Hasse register:** $\mathcal{A}_{\mathbb{N}} = \{\mathrm{Div}(N) : N \in \mathbb{N}_{>0}\}$, with nodes $d \mid N$, Hasse covers, gcd/lcm operations, product decompositions, and atlas morphisms.
2. **Vernier/phasor register:** finite phasor instruments over $(n_1,\varphi_3,s,t_1,t_2,n_6,\alpha)$; at integer $s$ the real-axis contact condition is $t_1s-t_2s/n_3\in\mathbb Z$, reducing to $n_3\mid t_2s$ within the finite window when $t_1s,t_2s$ are integers.
3. **Harmonic/exact-conductor register:** signals $x \in \ell^2(\mathbb{Z}/N\mathbb{Z})$, Ramanujan/supercharacter channels, exact-conductor subspaces $V_q$, and conductor projectors $P_q$.
4. **Hasse Hilbert register:** $H_{\mathrm{Hasse}}(N) = \ell^2(\mathrm{Div}(N)) \cong \bigotimes_i \mathbb{C}^{a_i+1}$ for $N=\prod_i p_i^{a_i}$, with basis $|d\rangle$ or $|e_1,\ldots,e_m\rangle$, inner product making that basis orthonormal, dimension $\tau(N)$, and prime-direction raising/lowering along Hasse covers after an operator convention is declared.
5. **Harmonic Hilbert register:** $H_{\mathrm{harm}}(N) = \ell^2(\mathbb{Z}/N\mathbb{Z}) \cong \mathbb{C}^N = \bigoplus_{q\mid N} V_q$, with sample/Fourier bases, dimension $N$, and orthogonal conductor projectors $P_q$.
6. **Application/tooling evidence register:** HTML programs, viewers, trainers, comments, UI labels, and staged notices are implementation evidence only; they are not theorem authority.

Shared divisor labels do not identify these spaces and do not imply a canonical unitary map. At $N=720$, $\dim H_{\mathrm{Hasse}}(720)=\tau(720)=30$, while $\dim H_{\mathrm{harm}}(720)=720$. The valid Hasse-harmonic bridge is a divisor-indexed measurement map such as $x \mapsto (E_q^{\mathrm{full}}(x))_{q\mid N}$; it is generally nonlinear, loses phase, and is not Hasse-edge energy dynamics.

ASCII aliases used in release notes and validators: `H_Hasse(N)` denotes $H_{\mathrm{Hasse}}(N)$ and `H_harm(N)` denotes $H_{\mathrm{harm}}(N)$.

**Energy notation contract (v3.2.0).** Before any Parseval/Plancherel statement, distinguish
$$
E_q^{\mathrm{line}}(x) = \frac{|\langle x,c_q\rangle|^2}{\|c_q\|^2},
\qquad
E_q^{\mathrm{full}}(x) = \|P_q x\|^2.
$$
$E_q^{\mathrm{line}}$ is the coherent scalar / Ramanujan-line / Wintner statistic. $E_q^{\mathrm{full}}$ is the full exact-conductor subspace energy and is the object used in active Parseval/Plancherel identities. Windowed forms are written $E_{q,W}^{\mathrm{line}}$ and $E_{q,W}^{\mathrm{full}}$ after declaring support, absolute or reanchored indexing, normalization, and taper policy. An unqualified $E_q$ is allowed only when a local section declares which object it means.

**Complete-period energy scale (successor clarification).** On $\mathbb{Z}/N\mathbb{Z}$, $\langle x,y\rangle_{\mathrm{sum}}=\sum_{t=0}^{N-1}x(t)\overline{y(t)}$ and $\|x\|_{\mathrm{sum}}^2=\sum_t|x(t)|^2$. Unqualified $E_q^{\mathrm{full}}=\|P_qx\|_{\mathrm{sum}}^2$ and $E_q^{\mathrm{line}}=|\langle x,c_q\rangle_{\mathrm{sum}}|^2/\|c_q\|_{\mathrm{sum}}^2$ use this sum scale, as in Theorem 4.6. The corresponding mean powers are $E_q^{\mathrm{full,mean}}=E_q^{\mathrm{full}}/N$ and $E_q^{\mathrm{line,mean}}=E_q^{\mathrm{line}}/N$; the projectors do not change. For the unnormalized DFT $X(k)=\sum_t x(t)e^{-2\pi i kt/N}$ and exact conductor $\mathrm{ord}_N(k)=N/\gcd(k,N)$ (with $\gcd(0,N)=N$), $E_q^{\mathrm{full}}(x)=N^{-1}\sum_{\mathrm{ord}_N(k)=q}|X(k)|^2$, while $E_q^{\mathrm{full,mean}}(x)=N^{-2}\sum_{\mathrm{ord}_N(k)=q}|X(k)|^2$. Complete-residue orthogonality gives $\|c_q\|_{\mathrm{sum}}^2=N\varphi(q)$. These conventions concern complete periods; windowed measurements retain the separate declaration rule above.

---

<a name="kernel-L129"></a>

# Part I — Substrate

<a name="kernel-L131"></a>

## I.1 Prime factorization and divisor atoms

**Source:** §2 preamble (v2.7.14); Def A.1 (v3.0-alpha).  
**v3.0 location:** Part I / I.1.  
**Status:** definitional.

For $n \in \mathbb{N}_{>0}$, the *atom indexed by $n$* is the divisor lattice $\mathrm{Div}(n)$ with its canonical Hasse structure: nodes are positive divisors of $n$; covers are single-prime multiplications $d \to d \cdot p$ for prime $p$ with $d \cdot p \mid n$. The atom carries intrinsic geometry — covering relations, factorial grading $\Omega$ (Part I / I.6), fibered decomposition (Part I / I.8), prime-exponent coordinates, and where applicable basis/complement structure — entirely from its index $n$.

Each atom is a finite, ranked, distributive lattice with bottom $1$ and top $n$. The trivial atom is $\mathrm{Div}(1) = \{1\}$; the simplest non-trivial atoms are $\mathrm{Div}(p)$ for prime $p$, each a two-element chain.

The substrate is the family of atoms, not any one atom: see Part I / I.2.

---

<a name="kernel-L145"></a>

## I.2 The positive atlas $\mathcal{A}_{\mathbb{N}}$

**Source:** Def A.2 (v3.0-alpha).  
**v3.0 location:** Part I / I.2.  
**Status:** definitional.

The *positive atlas* is the family
$$
\mathcal{A}_{\mathbb{N}} \;:=\; \{\mathrm{Div}(n) : n \in \mathbb{N}_{>0}\}.
$$

$\mathcal A_{\mathbb N}$ is the FVLT substrate. Specific atoms enter as instruments or worked instances under named local criteria, including the $N_0=720$ factorial-shell construction in Part V / V.2. The historical all-$k$ selection and closure-exhaustion claims are open in this successor; they do not select a unique substrate atom.

The positive atlas does not single out any atom. Local selections, including the $720$ factorial-shell / $1001$ complement instance, are *instrumentation choices* justified by named criteria, not substrate selections. The substrate is plural; the instruments are specific.

---

<a name="kernel-L162"></a>

## I.3 Signed completion $\mathcal{A}_{\mathbb{Z}}^{\times}$

**Source:** §1.1 signed-completion clause (v3.0-alpha); §C companion-spine (Phase 1.a complete).  
**v3.0 location:** Part I / I.3.  
**Status:** definitional / structural.

The *signed completion* of the atlas is
$$
\mathcal{A}_{\mathbb{Z}}^{\times} \;:=\; \{\mathrm{Div}^{+}(n),\, \mathrm{Div}^{-}(n) : n \in \mathbb{N}_{>0}\},
$$
with $\mathrm{Div}^{+}(n) = \mathrm{Div}(n)$ (the positive sheet, identical to the atom of $\mathcal{A}_{\mathbb{N}}$) and $\mathrm{Div}^{-}(n)$ the oppositely oriented copy indexed by $-n$.

The two sheets are **lattice-congruent but orientation-distinguished**: divisor combinatorics, Hasse structure, polygon multiset, $\Omega_{\max}$, and the Rmk 9.7k local-comb cardinality (Part II / II.18) are identical between $\mathrm{Div}^{+}(n)$ and $\mathrm{Div}^{-}(n)$; what distinguishes them is the chirality / helix-orientation convention installed in Part II / II.13.

**Same cardinality, different structure.** Although $\mathcal{A}_{\mathbb{N}}$ and $\mathcal{A}_{\mathbb{Z}}^{\times}$ are both countably infinite, they are not the same structured object: $\mathcal{A}_{\mathbb{Z}}^{\times}$ is an oriented two-sheeted completion of the positive atlas, with $0$ retained only as a non-atomic carrier hub (Part I / I.4).

**FVLT signed completion is chirality-sensitive** by definitional choice (companion §C body, Rmk C.2). Negative atoms carry reversed helix orientation relative to their positive counterparts ($\theta \mapsto -\theta$ in the Part II / II.14 embedding); this convention is what makes sign geometrically visible in phase and winding invariants. Without it, signed completion is bare index relabeling and the clinamen reading (Part II / II.6) dissolves.

The three orthogonal $\mathbb{Z}/2$ involutions on the geometric realization — chirality flip $\chi$, Weyl reflection $w$, signed completion — are declared distinct in v3.0; their coupling is post-v3.0 scope. See companion §C / §G routing notes (Part II / II.17, Part IV / IV.12).

---

<a name="kernel-L184"></a>

## I.4 Zero as carrier hub, not atom

**Source:** Rmk 9.3e zero-clause (v2.7.7); Rmk 9.3f (v2.7.8); v3.0-alpha §1.1.  
**v3.0 location:** Part I / I.4.  
**Status:** definitional.

The integer $0$ is excluded from the atlas index set for a **structural** reason: $\mathrm{Div}_{\mathrm{literal}}(0)$ has infinitely many divisors (every nonzero integer divides $0$), so $0$ does not give a finite atom. The exclusion is structural, not policy.

$0$ is retained as the *additive carrier hub* through which signed atlas walks may pass — handled by the carrier-event grammar of Part IV / IV.4 (Rmk 9.3f atom / jump / zero typology, v2.7.8, preserved) and Rmk 9.3e (zero-clause, v2.7.7, preserved).

**Identity symmetry (Rmk 9.3e, preserved).** $1$ is the multiplicative root of every $\mathrm{Div}(n)$; $0$ is the additive hub of the carrier layer. Two roots, two layers, not interchangeable.

> *Zero is singular relative to positive divisor-lattice measurement, not singular absolutely.* In the carrier, $0$ is the additive origin / launch hub; in the atlas, $0$ is excluded.

---

<a name="kernel-L200"></a>

## I.5 Atlas-as-lattice: gcd/lcm structure

**Source:** Rmk A.3 + Lem A.3.1 + Cor A.3.2 (v3.0-alpha); Prop 2.2b.2 (v2.7.14).  
**v3.0 location:** Part I / I.5.  
**Status:** unconditional.

Order $\mathcal{A}_{\mathbb{N}}$ by divisor-set inclusion, equivalently by induced sublattice inclusion: $\mathrm{Div}(m) \leq_{\mathcal{A}} \mathrm{Div}(n)$ iff $\mathrm{Div}(m) \subseteq \mathrm{Div}(n)$. When this holds, $\mathrm{Div}(m)$ is a sublattice of $\mathrm{Div}(n)$ in the technical sense — closed under the gcd and lcm of $\mathrm{Div}(n)$, with cover relations preserved.

**Lemma I.5.1** (corresponds to v3.0-alpha Lemma A.3.1, unconditional). *$\mathrm{Div}(m) \subseteq \mathrm{Div}(n) \iff m \mid n$.*

*Proof.* If $m \mid n$, every divisor of $m$ divides $n$ by transitivity. Conversely, $m \in \mathrm{Div}(m)$ always; if $\mathrm{Div}(m) \subseteq \mathrm{Div}(n)$ then $m \in \mathrm{Div}(n)$, i.e., $m \mid n$. $\square$

**Corollary I.5.2** (corresponds to v3.0-alpha Corollary A.3.2). The map $\mathrm{Div}(n) \mapsto n$ gives an order isomorphism
$$
(\mathcal{A}_{\mathbb{N}}, \leq_{\mathcal{A}}) \;\cong\; (\mathbb{N}_{>0}, \mid).
$$

$(\mathbb{N}_{>0}, \mid)$ is a lattice with $\gcd$ as meet, $\mathrm{lcm}$ as join, $1$ as bottom, and no top. Therefore $\mathcal{A}_{\mathbb{N}}$ is a lattice of the same structural kind as each of its atoms. Its meet and join operations correspond to arithmetic operations on indices:
$$
\mathrm{Div}(m) \wedge_{\mathcal{A}} \mathrm{Div}(n) = \mathrm{Div}(\gcd(m, n)),
$$
$$
\mathrm{Div}(m) \vee_{\mathcal{A}} \mathrm{Div}(n) = \mathrm{Div}(\mathrm{lcm}(m, n)).
$$

The atlas-meet equals the *atom intersection* (Proposition 2.2b.2, v2.7.14, preserved): $\mathrm{Div}(m) \cap \mathrm{Div}(n) = \mathrm{Div}(\gcd(m, n))$. The atlas-join equals the *smallest atom containing both*. Rmk 2.2e (Part I / I.8) supplies the further structural relation: for coprime $m, n$, atlas-join factors as direct product of atoms.

**Atom-internal counterpart** (*interpretive cross-reference; depends Rmk 9.7h*). The atlas-level gcd/lcm structure has an atom-internal geometric counterpart in the Part II / II.16 polygonal fiber assembly: atoms decompose into prime-power fibers just as the atlas composes atoms by divisibility, gcd/lcm, and coprime product structure. The same compositional logic operates at two scales — within an atom, divisors factor into prime-power positions; across the atlas, atoms compose by coprime product. Atlas-meet trivial ↔ atom-level coprimality; atlas-join factors as direct product ↔ fibered decomposition makes the product geometric.

**Recursion hinge of v3.0.** The FVLT substrate is self-similar in a precise, not merely evocative, sense: the atlas, like each of its atoms, is a divisibility-ordered lattice. The same arithmetic operations that organize the divisors inside an atom organize the atoms inside the atlas.

<!-- id: LEM-I.5.3-DIV-AUT-SQUAREFREE | register: proved | status: unconditional | provenance: classical | depends: I.5 -->
**Lemma I.5.3 (Automorphism group of squarefree divisor lattices, v3.1.9, new, unconditional).** For a squarefree integer $N = p_1 p_2 \cdots p_m$ with $m$ distinct prime factors, the automorphism group of the graded poset $\mathrm{Div}(N)$ is the symmetric group on the prime indices:
$$
\mathrm{Aut}(\mathrm{Div}(N)) \;\cong\; S_m.
$$
Each automorphism acts by permuting the $m$ primes; the action preserves Hasse covers, the $\Omega$-grading, and the gcd/lcm structure. Specifically:

- $\mathrm{Div}(30) = \mathrm{Div}(2 \cdot 3 \cdot 5)$ has $\mathrm{Aut} \cong S_3$, order 6.
- $\mathrm{Div}(1001) = \mathrm{Div}(7 \cdot 11 \cdot 13)$ has $\mathrm{Aut} \cong S_3$, order 6.
- $\mathrm{Div}(30030) = \mathrm{Div}(2 \cdot 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13)$ has $\mathrm{Aut} \cong S_6$, order 720.

The $S_6$ realization on $\mathrm{Div}(30030)$ is the faithful structural setting for $S_6$ group theory in the FVLT framework. For the worked atom $\mathrm{Div}(720)$, $|S_6| = 720$ while $|\mathrm{Div}(720)| = 30$; 720 is its integer index, not its divisor count (integer-cardinality register, not the poset-automorphism register — see Part V / V.16, Open Problem 18).

---

<a name="kernel-L246"></a>

## I.6 Factorial grading, shells, and containment

**Source:** §2.1, §2.3 (v2.7.14); Def 2.2d (v2.7.14); Note 2.2a.2 two-senses (v2.7.9).  
**v3.0 location:** Part I / I.6.  
**Status:** definitional / structural.

For $d \in \mathrm{Div}(N)$ with $d = \prod_i p_i^{e_i}$, the *factorial grading* is
$$
\Omega(d) \;=\; \sum_i e_i.
$$
$\Omega$ measures the total prime-multiplicity weight; $\Omega(1) = 0$, $\Omega(N) = \Omega_{\max}(N) = \sum_i a_i$ where $N = \prod_i p_i^{a_i}$.

**Factorial shells (§2.1, preserved).** The factorial filtration $N_k = k!$ supplies the canonical sequence of shells nested by divisibility:
$$
N_1 = 1 \mid N_2 = 2 \mid N_3 = 6 \mid N_4 = 24 \mid N_5 = 120 \mid N_6 = 720 \mid N_7 = 5040 \mid \cdots
$$

For an integer $q \geq 1$, its **shell** is the first factorial rung that $q$ divides: $\mathrm{shell}(q) := \min\{k \geq 1 : q \mid k!\}$ (the Kempner function). This is distinct from the ambient-lens relation that Definition 2.2d (below) calls the shell function.

The factorial filtration is constructively detected by single-phasor zero-scanning at integer factorial spin in the canonical Vernier gearbox; see Algorithm Note ALG-1 (Single-Phasor Divisor Gate for Hasse Atom Construction). The Q-residual $|\Im(z_1+z_2)|$ records antipodal-gearbox symmetry at integer spin and is not the divisor detector; the single-phasor imaginary part $\Im(z_1) = 0$ is.

Above the contact condition, the integer-$N$ off-axis phasor stratifies the operating-shell space by $\gcd(N, k!)$, with each gcd stratum $S_d = \{N : \gcd(N, k!) = d\}$ indexed by a divisor $d \mid k!$. The operating value $N$ here is the factorial-strip output $N = k! - n_7 = k! + 1 - \varphi_3$ ($n_7 = \varphi_3 - 1$ the walk position; reference $\varphi_3 = 1 \Rightarrow N = k!$), read on the $t_1 = t_2 = 1$ reference gearbox tooth — the strip and gearbox parameters are upstream of the stratification (see ALG-2 cross-reference at Part II / II.2 for the full reduction chain). The ALG-1 contact readout is not the single stratum $S_{k!}$; it is the contact-normalized condition $m_1 = N/\gcd(N, k!) = 1$, equivalently $N \mid k!$. Thus ALG-1 is recovered as the union of divisor contact points across the gcd-stratified scan, while off-contact samples $m_1 > 1$ carry gcd information that the contact-only readout discards. See Algorithm Note ALG-2 (Cyclotomic Stratification of the Single-Phasor Curve at Integer Spin).

Between adjacent factorial shells $N_k = k!$ and $N_{k+1} = (k+1)!$, the angular winding of the continuous-$N$ phasor at spin $s = (k+1)!$ recovers the shell ratio $r = N_{k+1}/N_k = k+1$ via $\Delta\theta = \pi\ell(r-1)$ with $\ell = s/N_{k+1} = 1$. The integer-valued shell ratio is geometric content; the combinatorial atomicity of $r$ in $\mathrm{Div}((k+1)!)$ identifies whether the shell step is a Hasse cover ($k+1$ prime) or a composite divisibility step ($k+1$ composite, with the ratio decomposing into its prime factorization inside the larger lattice). See Algorithm Note ALG-3 (Continuous-Phasor Winding Recovery of Divisor Lattice Ratios).

The shell function (Definition 2.2d, corrected): $N_{\mathrm{base}}$ is a fixed reference ambient and $N_t$ is the current ambient lens. Under expansion one may have $N_{\mathrm{base}}\mid N_t$; under contraction the operative view $N_t^*$ satisfies $N_t^*\mid N_t$ and may also satisfy $N_t^*\mid N_{\mathrm{base}}$. No universal chain $N_{\mathrm{base}}\mid N_t^*\mid N_t$ is asserted. Contraction changes the measured view, not the stored reference atom (Part IV / IV.1).

**The $k$-rough spectrum (§2.3, scoped).** For $k\ge2$ and $d>1$, write $P^-(d)$ for the smallest prime factor. At a declared threshold $k$, the rough bin is $R_k(N)=\{d\mid N:d>1,\ P^-(d)\ge k\}$ and its complement among nonunit divisors is $\{d\mid N:d>1,\ P^-(d)<k\}$; the unit $1$ is a separate singleton bin because $P^-(1)$ is undefined. This is a threshold partition, while bins indexed by the exact value of $P^-(d)$ give a finer partition. $\Omega(d)$ counts prime factors with multiplicity and supplies a different grading; it is not the conventional smoothness parameter $P^+(d)$ (largest prime factor).

**Two senses of shell (Note 2.2a.2, v2.7.9, interpretive, preserved).** The factorial filtration $N_k = k!$ has two operationally distinct readings:

- **Lattice shell** — $\mathrm{Div}(N_0)$ hosting nodes up to $\Omega = \Omega_{\max}(N_0)$. Reads prime-support and multiplicity growth in the visited trajectory.
- **Polynomial shell** — factorial filtration rung $N_k = k!$ used to standardize the descent-through-zero walk's signature, with the stated bound $k \leq \Omega(n) + 2$ (Part IV / IV.7); no minimality is asserted here. Reads denominator clearance in the polynomial readback (Part IV / IV.7).

The two senses are independent. A node $n = 720$ sits comfortably in the lattice shell at $\Omega = 7$, while its descent-through-zero walk has the stated polynomial-shell upper bound $k \leq 9$; a least required rung is not established here — so a possible rung at $k=9$ lies beyond $S_6$ in the polynomial register. Both index into $N_k = k!$, but they measure different objects.

---

<a name="kernel-L284"></a>

## I.7 Lattice metric and geodesic distance

**Source:** §2.2, Cor 2.2b.1 (v2.7.14) — substrate-geometry half of SPLIT.  
**v3.0 location:** Part I / I.7.  
**Status:** unconditional.

Within atom $\mathrm{Div}(N)$, the *lattice metric* $d(m, n)$ is the length of the shortest path in the Hasse diagram between divisors $m, n$ of $N$. Cover edges are unit-length; the metric is geodesic on the underlying graph.

**Corollary 2.2b.1 (v2.7.14, preserved).** *$d(n, 1) = \Omega(n)$.*

That is: the distance from a divisor to the unit equals the prime-multiplicity weight of the divisor. Monotone descent through Hasse covers from $n$ to $1$ has exactly $\Omega(n)$ steps; no shorter path exists because each cover step changes $\Omega$ by exactly $\pm 1$.

The lattice metric is a substrate-geometry fact about atoms. Its relationship to polynomial-signature degree of descent-through-zero walks lives in the dynamics register (Part IV / IV.7).

---

<a name="kernel-L300"></a>

## I.8 Coprime products and fibered decomposition

**Source:** Rmk 2.2e (v2.7.10).  
**v3.0 location:** Part I / I.8.  
**Status:** unconditional.

<!-- id: RMK-2.2e-FIBERED-DECOMPOSITION | register: remark | status: unconditional | provenance: original | depends: 2.2b -->
**Remark 2.2e (Fibered Decomposition of Coprime Products, v2.7.10, preserved).** For $N = A \cdot B$ with $\gcd(A, B) = 1$, the map
$$
\varphi: \mathrm{Div}(N) \to \mathrm{Div}(A) \times \mathrm{Div}(B), \quad n \mapsto (\gcd(n, A), \gcd(n, B))
$$
is an order isomorphism with inverse $(a, b) \mapsto a \cdot b$. The divisor lattice decomposes as the Cartesian product of partial orders with corresponding Cartesian graph product on Hasse diagrams; cover edges are inherited from factors with no mixed-direction covers.

**720/1001 bridge instance.** $N_{\mathrm{FUSED}} = N_{\mathrm{BASIS}} \cdot N_{\mathrm{COMPLEMENT}} = 720 \cdot 1001 = 720720$ gives
$$
\mathrm{Div}(720720) \cong \mathrm{Div}(720) \times \mathrm{Div}(1001)
$$
with $|\mathrm{Div}(720720)| = 30 \cdot 8 = 240$. The trainer's fibered embedding renders this directly (Part VI / VI.8): each divisor $n = b \cdot c$ at world coordinates determined by $(e_2, e_3, e_5)$ within a basis-cell, the cell indexed by $(e_7, e_{11}, e_{13})$ across a $2 \times 2 \times 2$ super-arrangement. Every divisor occupies a unique geometric position; no projection from higher dimension is performed.

General statement extends to any pairwise coprime decomposition $N = \prod_i N_i$. Rmk 2.2e is the substrate-level theorem; its instrument-realization geometry is Part II / II.16 (CRT fibered presentation, Rmk 9.7h).

---

<a name="kernel-L323"></a>

## I.9 Factorization regimes and construction costs

**Source:** Rmk 1.6a (v2.7.10) — substrate-construction half of SPLIT.  
**v3.0 location:** Part I / I.9.  
**Status:** unconditional.

<!-- id: RMK-1.6a-FACTORIZATION-REGIMES | register: remark | status: unconditional | provenance: original | depends: 1.4, 2.2 -->
**Remark 1.6a (Factorization Regime, v2.7.10, preserved).** Three operationally distinct factorization regimes:

- **Cold** — factor new ambient $N$ from scratch, $O(\sqrt{N})$ integer trial divisions in the worst case, with ordinary integer-arithmetic costs suppressed; the trainer does not assume cold factorization is available for large unstructured $N$.
- **Warm** — within known lens $\mathrm{Div}(N)$ with prime support $\mathcal{P}(N)$, divisibility against $\mathcal{P}(N)$ only, $O(r(1+\log m))$ divisibility tests in the fixed-$N$ word-RAM model when $m$ is the positive queried integer and each valuation is found by repeated division; here $r=|\mathcal{P}(N)|=\omega(N)$ and the bound suppresses bit costs.
- **Walk-relative** — atom step $n \mapsto n \cdot p^{\varepsilon}$ updates one stored exponent coordinate in $O(1)$ word operations; materializing or printing the resulting large integer has size-dependent cost.

The trainer's operational cost is dominated by warm and walk-relative regimes; cold factorization is invoked only at lattice construction or when the user supplies a target outside the current ambient's prime support.

**Rendering cap discipline.** The rendering cap on $N$ is a *node-count* cap $\prod_i (a_i + 1) \leq N_{\mathrm{render}}$ — **not** a factorization-cost cap. Lattices with structurally tractable construction sequences (factorial, lcm-of-range, axis-add expansions) reach values far past direct-rendering cap without invoking cold factorization. The regime distinction is structural, not algorithmic.

The observation-context partner of this remark — Rmk 1.6b (three observation contexts: node / visit / transition) — lives at the readout register, Part II / II.19.

---

<a name="kernel-L344"></a>

## I.10 Coordinate substrate vs closure substrate

**Source:** Rmk 1.5b substrate-half (v2.7.10); §1.1 (v2.7.14).  
**v3.0 location:** Part I / I.10.  
**Status:** interpretive.

The Lucretian governing principle of the framework — *naturae species ratioque*, the look and logic of nature — frames the substrate question at first principles. Full statement of the principle: Part VII / VII.3. The substrate is what FVLT operates *on*; the closure structure is what FVLT *finds* once observation begins.

<!-- id: RMK-1.5b-SUBSTRATE-DUALITY | register: remark | status: interpretive | provenance: original | depends: 1.4, 2.2 -->
**Remark 1.5b (Coordinate Substrate vs Closure-of-Description Substrate, v2.7.10, preserved — substrate half).** Two lattices arise over the trainer's primitives:

- The *coordinate substrate* $\mathrm{Div}(N)$ — navigation, geometry, prime-exponent position. The substrate of Parts I.1 through I.9 above.
- The *closure-of-description substrate* $\Lambda_{\mathrm{desc}}(O, \Sigma, I)$ — closure questions from a Galois connection on derivation operators. The closure substrate's machinery lives in Part II / II.19 as a readout; here we name only the distinction.

**Load-bearing sentence:** *the two lattices share the same primitive objects but answer different questions.*

For the canonical recovery, take objects $O=\mathrm{Div}(N)$, attributes $\Sigma=\{p^j:p^j\mid N,\ j\ge1\}$, and incidence $d\,I\,p^j$ iff $p^j\mid d$. Concept intents are the order ideals of the disjoint union of prime-power chains and correspond to exponent vectors. Under the standard formal-concept order by extent inclusion, their order is the **dual** of divisibility on those vectors; the cofactor map $d\mapsto N/d$ gives an abstract lattice isomorphism back to $\mathrm{Div}(N)$ [Bir40]. For observation-derived attributes (walker history, lens state, atom/jump/zero classification), the concept lattice may diverge from $\mathrm{Div}(N)$; divergence is not automatic. Naming follows the framework's principle of description over prescription.

This distinction is what separates Parts I from Parts II–VI: Part I is coordinate substrate; the readouts of Part II include the closure-of-description substrate as one instrument among many.

---

<a name="kernel-L366"></a>

# Part II — Instruments

The substrate of Part I becomes legible through *instruments* — readouts that measure, visualize, transform, or address the atoms. Part II inventories the instruments; theorems live atom-locally within each instrument's canonical exemplar (Part V) or atlas-locally within each instrument's regime (Part III). The instruments are not ranked: each reads structure the others cannot. Hasse and harmonic register the divisor as both a coordinate and a frequency (II.3, *load-bearing*). Helix and crystal-graph give the divisor as both a geometric bead and a representation-theoretic basis vertex (II.13, II.17). Each instrument has its scope; together they triangulate the substrate.

<a name="kernel-L370"></a>

## II.1 Hasse readout

**Source:** §1.4 (v2.7.14); Rmk 1.2, Rmk 1.2a (v2.7.14); Rmk 9.3d residue-fan half.  
**v3.0 location:** Part II / II.1.  
**Status:** definitional / interpretive (per-block).

The first instrument is the Hasse diagram of an atom: a navigational coordinate substrate.

<!-- id: RMK-1.2-DIVISOR-LATTICE-AS-MEASUREMENT-BASIS | register: remark | status: interpretive (apparatus reading) + unconditional (divisor-label facts) | provenance: original | depends: none -->
**Remark 1.2 (Divisor Lattice as Measurement Basis, preserved).** Hasse diagrams display partial orders, including divisor lattices, subgroup lattices, Boolean algebras, and concept lattices. The following instrument reading is interpretive except where an operation is independently defined.

In the FVLT, the divisor lattice $\mathrm{Div}(N_0)$ serves as the *measurement apparatus itself*:

(i) Each node $q \in \mathrm{Div}(N_0)$ is a frequency channel carrying the Ramanujan basis function $c_q$.

(ii) A cover $q\to pq$ connects conductor labels at adjacent divisor scales. An energy-flow path requires a separately defined flow operator; none is asserted by the graph alone.

(iii) $\Omega(q)$ is the Hasse rank of a divisor $q$ above the unit. The number of prime-power tensor factors in $H_{\mathrm{Hasse}}(N)$ is $\omega(N)$; no tensor rank of a channel is defined here.

(iv) The prime-exponent vector assigns each node $q\mid N$ a coordinate in $\prod_{p^a\parallel N}\{0,\ldots,a\}$. CRT identifies residue rings for coprime prime-power factors, but a torus embedding requires an additional map.

(v) The dual lattice $\mathrm{Div}(\mathrm{Pr})$ extends the instrument to a complementary set of prime channels.

The cited prior signal-processing treatments of Ramanujan sums motivate comparison with divisor-indexed channels; this text does not establish a universal claim about how every such treatment uses the divisor partial order. The FVLT exploits the *lattice structure* — the partial order, covering relations, $\Omega$-stratification, CRT fiber decomposition, and primary–dual pairing — as an integral part of the analysis. The Hasse diagram supplies FVLT's divisor-label coordinate system; a dynamics on its edges requires a declared operator.

<!-- id: RMK-1.2a-UNIVERSAL-LATTICE | register: remark | status: unconditional | provenance: original | depends: 1.2 -->
**Remark 1.2a (Ambient lcm lattice, v3.2.0 scoped).** The 37-node $720/1001$ instrument $\mathrm{Div}(720) \cup \mathrm{Div}(1001)$ (Part V / V.5) is a sub-topology of the ambient lcm construction: for any pair of positive integers $a, b$, the minimal divisor lattice containing both is $\mathrm{Div}(\mathrm{lcm}(a, b))$. The worked bridge instance at $N_0 = 720720$ (here $N_0$ is the fused ambient $N_{\mathrm{FUSED}}$ of Part I / I.8, not the $720$ shell used elsewhere) is a constrained sub-topology of $\mathrm{Div}(720720)$, with the constraint being the bridge-through-$1$ routing between basis and complement sectors (Part V / V.7). When a signal contains structure at a prime $p \geq 17$ (outside both $B$ and $B'$), the atlas extends to $\mathrm{Div}(\mathrm{lcm}(720720, n))$: the lattice metric (Part I / I.7), covering edges, and walk engine (Part IV) all generalize without modification. The 37-node topology is a justified local choice, not a boundary or center of the formalism.

**Classical fan reading (Rmk 9.3d, residue-fan half, preserved).** The classical residue fan $y = Nx + b$ is the modular-arithmetic substrate that the Hasse readout discretizes: the primitive arms ($\gcd(b, N) = 1$) are the reduced residue classes modulo $N$, i.e., the arithmetic progressions appearing in Dirichlet's theorem on primes in APs. The residue-ray scaffolding is classical, not FVLT-originated. The 720-architectural reading of the fan — the selection rule under which it reads as basis-versus-complement architecture — lives in Part V / V.10.

---

<a name="kernel-L402"></a>

## II.2 Harmonic / Ramanujan / supercharacter readout

**Source:** §5.5 preamble (v2.7.14); Rmk 5.7a (v2.7).  
**v3.0 location:** Part II / II.2.  
**Status:** unconditional / interpretive (per-block).

The harmonic readout pairs each divisor with its supercharacter / Ramanujan channel. Where the Hasse readout addresses *position*, the harmonic readout addresses *measurement* (Part II / II.3, load-bearing).

**Frame (§5.5 preamble, v3.2.0 notation corrected).** The supercharacter $c_q$ on $\mathbb{Z}/N\mathbb{Z}$ is the sum of primitive $q$-th roots of unity that participate in the divisor $q \mid N$. The scalar coherent statistic $E_q^{\mathrm{line}}$ measures energy on the Ramanujan line spanned by $c_q$; the full exact-conductor energy $E_q^{\mathrm{full}}$ measures energy in the whole conductor subspace $V_q$. The supercharacter machinery is the harmonic instrument; the Ramanujan sums are its native vocabulary.

<!-- id: RMK-5.7a-COPRIME-INDICATOR-DECOMPOSITION | register: remark | status: unconditional | provenance: adapted | depends: 5.5, 8.19 -->
**Remark 5.7a (Coprime Indicator Decomposition, corrected successor).** Let $n\geq1$, $L=N=n$, and $\chi_n(s)=\mathbf1_{\gcd(s,n)=1}$ on $\mathbb Z/n\mathbb Z$ (with $\chi_1(0)=1$). For every $q\mid n$, including $q=1$, the sum powers in the complete-period energy contract are
$$
E_q^{\mathrm{full}}(\chi_n)=E_q^{\mathrm{line}}(\chi_n)
=\frac{\mu(q)^2\varphi(n)^2}{n\varphi(q)}.
$$
The separately named mean powers are
$$
E_q^{\mathrm{full,mean}}(\chi_n)=E_q^{\mathrm{line,mean}}(\chi_n)
=\frac{\mu(q)^2\varphi(n)^2}{n^2\varphi(q)}.
$$
Thus non-squarefree conductors have zero power. Put $R=\mathrm{rad}(n)$, with $R=1$ at $n=1$. For $q\mid R$, the mean power is $\mu(q)^2(\varphi(R)/R)^2/\varphi(q)$ and equals the corresponding mean power of $\chi_R$; the sum power scales by $n/R$ relative to $\chi_R$. The channel fraction of total sum power is $\mu(q)^2\varphi(n)/(n\varphi(q))$ and is radical-invariant. These are distinct radical statements; unnormalized sum power itself is not invariant under repeated prime powers.

**Calibration scope (successor correction).** The preserved Ratioque calibration chamber v0.1.1 computes the mean Ramanujan-line statistic $|\sum_s x(s)\overline{c_q(s)}|^2/(n^2\varphi(q))$, not a general full-conductor projector. For this special signal, $P_q\chi_n$ lies on the Ramanujan line, so its mean line and mean full powers coincide. The stored R1 output agrees exactly with its selected target for $n=30,210,1001$. The core header records that mean normalization was chosen to match that target; R1 is an implementation-consistency check, not independent confirmation of the formula or its norm convention. The older two-decimal measurement wording is retained only as a historical claim whose original run provenance remains unverified. No first kernel-prediction-to-instrument-measurement loop is claimed here. $\chi_n$ remains a known-spectrum reference only for a separately declared $\mathrm{ce}_z$ statistic and null ensemble. Source evidence: [chamber source audit](https://github.com/hypatiaa/idea-catalog/blob/f260f2b3e2a3cd18c2308933bf557ff5196afe7b/docs/investigations/kernel_chamber_normalization_2026-10-24/CHAMBER_SOURCE_AUDIT.md).

**Finite derivation and classicality (successor correction).** A frequency of exact conductor $q$ is $k=(n/q)a$, with $a$ a unit modulo $q$. Reduction from units modulo $n$ to units modulo $q$ has uniform fiber size $\varphi(n)/\varphi(q)$, and the unit Ramanujan sum is $\mu(q)$; hence its unnormalized Fourier coefficient is $X(k)=\mu(q)\varphi(n)/\varphi(q)$, constant on the $\varphi(q)$ frequencies of this conductor. Inverting the DFT gives $P_q\chi_n=\mu(q)\varphi(n)c_q/(n\varphi(q))$, so full and line projections agree for $\chi_n$. On the **complete residue system** $s=0,\ldots,n-1$, character orthogonality gives $\sum_s|c_q(s)|^2=n\varphi(q)$ and, more generally, $\langle c_q,c_r\rangle_{\mathrm{sum}}=n\varphi(q)\delta_{q,r}$ for $q,r\mid n$. The unit-restricted norm is instead $\varphi(n)\mu(q)^2$, and unit-restricted channels are generally not orthogonal. Substituting the complete-residue norm proves the sum formula; dividing by $n$ gives the mean formula. This is a finite derivation from classical identities, with the existing `unconditional` status and `adapted` provenance tag unchanged. The predecessor's paper-specific historical attributions have not been independently verified here; no literature verification or novelty claim is added. Full proofs and conventions are in [harmonic conventions](https://github.com/hypatiaa/FVLT/blob/b80b78416f853eea79083bef0af3a83c7fce8722/skills/fvlt/working/00-harmonic-conventions.md), [coprime calibration](https://github.com/hypatiaa/FVLT/blob/b80b78416f853eea79083bef0af3a83c7fce8722/skills/fvlt/working/03-coprime-calibration.md), and [complete-residue orthogonality](https://github.com/hypatiaa/FVLT/blob/b80b78416f853eea79083bef0af3a83c7fce8722/skills/fvlt/working/03-ramanujan-orthogonality.md).

The harmonic-register sum-power closed form $E_q^{\mathrm{full}}(\chi_n) = \mu(q)^2 \varphi(n)^2 / (n \varphi(q))$ is the supercharacter-side expression of an algebraic structure also readable on the phasor side. The compact $N$-form used below is a reduced-curve notation, not the primitive viewer formula. In the viewer's full six-parameter formula the phasor is $z = n_6 (n_1! - n_7)^\alpha e^{i k s \pi / n_3}$: the operating value is the factorial-strip value $N = n_1! - n_7 = k! + 1 - \varphi_3$ with $n_7 = \varphi_3 - 1$ the walk position below the factorial shell, $n_1! - n_7$ is the radial-amplitude and gearbox base, $n_3 = n_1! - n_7$ is retained as the angular-denominator container even where numerically equal to it, and the gearbox teeth are $k_1 = (n_1! - n_7) t_1 - t_2$ and $k_2 = (n_1! - n_7) t_1 + t_2$. ALG-2 is stated on the reference reduced curve $t_1 = t_2 = 1$, where $k_1 = N - 1$ and the single phasor becomes $z_1(N, s) = N^\alpha e^{i(N-1)s\pi/N}$. At nonzero integer spin $s$, with positive integer operating value $N$, this reference single phasor stratifies the operating-shell space by $d = \gcd(s, N)$ into cyclotomic-order classes indexed by divisors of $s$, with stratum sizes $\varphi(|s|/d)$ in each complete positive-$N$ residue window of length $|s|$; $s=0$ is a separate constant-phase case. The amplitude $N^\alpha$ is separate from these phase-order labels. Three cyclotomic orders are distinguished — Euler-residual $m_0$, plotted-phasor $m_{\mathrm{plot}}$, contact-normalized $m_1$ — each labeling a different reading convention; the contact stratum $m_1 = 1$ recovers the ALG-1 divisor predicate. The cyclotomic stratification by $d = \gcd(s, N)$ is thus a reduced-curve readout; the factorial strip and gearbox parameters $(n_7, t_1, t_2)$ are upstream structure, not additional cyclotomic strata. See Algorithm Note ALG-2.

The harmonic readout is compatible with coprime factorization via Theorem 8.19 (harmonic register): $c_{AB}(s) = c_A(s) \cdot c_B(s)$ for $\gcd(A, B) = 1$. Same factorization principle in the harmonic register that Part I / I.8 Rmk 2.2e provides in the coordinate register.

---

<a name="kernel-L435"></a>

## II.3 Hasse–harmonic pairing

**Source:** Rmk 1.5c (v2.7.11).  
**v3.0 location:** Part II / II.3.  
**Status:** interpretive.

<!-- id: RMK-1.5c-SAME-DIVISOR-TWO-READOUTS | register: interpretive | status: interpretive | provenance: original | depends: RMK-1.5b-SUBSTRATE-DUALITY, 5.5, 8.19 -->
**Remark 1.5c (Same Divisor, Two Readouts, v2.7.11, preserved).** For each ambient $N$, the same divisor $q \mid N$ participates in two readout regimes.

In the *Hasse regime*, $q$ is a coordinate node of $\mathrm{Div}(N)$. Its role is navigational: it has a position in the prime-exponent lattice, Hasse-cover adjacencies, rank $\Omega(q)$, and lens-relative relations to the unit $1$ and apex $N$.

In the *harmonic regime*, $q$ is a supercharacter / Ramanujan channel. Its role is measurement: $q$ indexes the orbit-summed cyclic readout $c_q$ over $\mathbb{Z}/N\mathbb{Z}$ or over the relevant quotient / lens specified in Part II / II.2.

Thus the divisor $q$ is not merely a containment object and not merely a frequency object. It is a shared channel: its Hasse position says where the channel lives, while its supercharacter readout says what the channel measures.

The two readouts are compatible with coprime factorization. In the fused lens $N_{\mathrm{FUSED}} = 720 \cdot 1001$, the fibered coordinate presentation $\mathrm{Div}(720720) \cong \mathrm{Div}(720) \times \mathrm{Div}(1001)$ (Part I / I.8 Rmk 2.2e) and the CRT factorization of Ramanujan channels $c_{720720}(s) = c_{720}(s) \cdot c_{1001}(s)$ (Theorem 8.19) express the same basis–complement separation in the coordinate and harmonic registers respectively.

This remark introduces no new arithmetic claim; it records the architectural pairing between the coordinate material of Part II / II.1 and the harmonic material of Part II / II.2.

**Load-bearing pair (preserved):** *Hasse diagram = where the divisor channel lives; supercharacter = what that divisor channel measures.*

Under the integer-spin specialization, the pairing is one-directionally generative: the single-phasor imaginary part of the harmonic readout detects which divisors of the spin index land at zero, recovering the Hasse vertex set constructively. See Algorithm Note ALG-1.

<!-- id: RMK-II.3a-SIGNATURE-REGISTER-FACTORIZATION | register: remark | status: unconditional | provenance: original | depends: 1.5c, II.2, II.3, 5.5, 8.19 -->
**Remark II.3a (Signature Register Factorization of the Harmonic Readout, v3.1.11, new, unconditional).**
Let $N = \prod_i p_i^{a_i}$ and let $x : \{1, \ldots, L\} \to \mathbb{C}$ be a signal. The $q$-channel Ramanujan-Fourier inner product
$$
S_q \;=\; \sum_{n=1}^{L} x(n)\, c_q(n) \qquad (q \mid N)
$$
factors through the **capped $N$-valuation signature space**
$$
\Sigma_N \;:=\; \prod_i \{0, 1, \ldots, a_i\}, \qquad
\sigma_N(n) \;=\; \bigl(\min(v_{p_i}(n),\, a_i)\bigr)_i.
$$
Define the **signature mass** of $x$ at signature $\sigma \in \Sigma_N$ by
$$
X_\sigma \;=\; \sum_{n :\, \sigma_N(n) = \sigma} x(n),
$$
and the **signature-indexed Ramanujan kernel** $C_q : \Sigma_N \to \mathbb{Z}$ by
$$
C_q(\sigma) \;=\; c_q(n) \quad \text{for any } n \text{ with } \sigma_N(n) = \sigma.
$$
Then
$$
\boxed{\, S_q \;=\; \sum_{\sigma \in \Sigma_N} X_\sigma \, C_q(\sigma). \,}
$$

*Proof.* The function $c_q(n)$ depends on $n$ only through $\gcd(q, n)$. For $q \mid N$ with $q = \prod_i p_i^{e_i}$, $e_i \leq a_i$, we have
$$
\gcd(q, n) \;=\; \prod_i p_i^{\min(e_i,\, v_{p_i}(n))} \;=\; \prod_i p_i^{\min(e_i,\, \sigma_N(n)_i)},
$$
the last equality because $e_i \leq a_i$ implies $\min(e_i, v_{p_i}(n)) = \min(e_i, \min(v_{p_i}(n), a_i))$. Hence $\gcd(q, n)$, and so $c_q(n)$, are functions of $\sigma_N(n)$ alone. $C_q$ is therefore well-defined and the factorization follows by partitioning the sum over $n$ by signature. $\square$

**Cardinal identity.** $|\Sigma_N| = \prod_i (a_i + 1) = \tau(N)$. The signature space and the divisor space are the same exponent cube read in two directions:
$$
q \mid N \;\leftrightarrow\; (e_i) \in \prod_i \{0, \ldots, a_i\}, \qquad
\sigma_N(n) \;\leftrightarrow\; (\min(v_{p_i}(n), a_i)) \in \prod_i \{0, \ldots, a_i\}.
$$
The kernel $C(q, \sigma) = C_q(\sigma)$ is a $\tau(N) \times \tau(N)$ integer matrix on this cube. Multiplicativity of $c_q$ over coprime prime support (Thm 8.19) shows that $C$ tensor-decomposes across primes: $C_q(\sigma) = \prod_i C_{p_i^{e_i}}(\sigma_i)$, each factor a small $(a_i+1) \times (a_i+1)$ integer block.

**Scope.** This is a routing identity, not a new Ramanujan-sum identity. The Hasse–harmonic pairing (Rmk 1.5c) names two readouts of the same divisor $q \mid N$ — Hasse coordinate node and supercharacter / Ramanujan channel. The signature register names the *intermediate stage* through which signal mass reaches the harmonic channel: the index register $\{1, \ldots, L\}$ collects into $\Sigma_N$, then $\Sigma_N$ enters $\mathrm{Div}(N)$ through $C_q$. The supercharacter is what the divisor channel measures; the signature is where the signal mass is gathered before the measurement.

**Empirical paragraph (implementation, benchmark-dependent).** Direct evaluation of $S_q$ across $q \mid N$ via the period-precomputation form costs $O(L \cdot \tau(N))$ multiply-adds and requires a length-$q$ table for each divisor, which becomes infeasible for $q$ near $N$ in browser environments (e.g. $q = N = 901{,}800{,}900$ implies about 7.2 GB as `Float64Array`, or about 3.6 GB as `Float32Array`). For fixed factored $N$ in a word-RAM model with $\sigma_N(n)$ supplied or computed in bounded cost per sample, signature-register evaluation costs $O(L)+O(\tau(N)^2)$: one pass for $X_\sigma$ and a dense matrix-vector product. Without that assumption, add the signature-generation cost (up to $O(L\omega(N)\log L)$ repeated-division steps by known primes in a simple implementation), and account separately for bit arithmetic. For $N = 30030^2$, $\tau(N) = 729$ and the compact transform is $\sim 5 \times 10^5$ ops; the aggregation pass can dominate. A sublinear-in-$L$ prime-indicator aggregation is not established here; it would need a specified exact counting algorithm for every capped signature class. At fixed $N$ with the stated cost assumptions, the leading dense-evaluation ratio can approach $\tau(N)$ as $L$ grows; runtime constants are device- and runtime-dependent and require independent benchmarking before commit.

<!-- id: RMK-II.3b-PRIME-POWER-TENSOR-DECOMPOSITION | register: remark | status: unconditional | provenance: original | depends: II.3a, II.3, 8.19, K.2 -->
**Remark II.3b (Prime-Power Tensor Decomposition of the Signature Kernel, v3.1.12, new, unconditional).** This remark elevates the tensor-decomposition consequence already noted at the end of Rmk II.3a's Cardinal identity into its own anchored statement, and records its computational consequence (Stage 2 of the harmonic-readout cost ladder of §II.3).

Under the exponent-vector ordering of both $\Sigma_N$ and $\mathrm{Div}(N)$ — each as the cube $\prod_i \{0, \ldots, a_i\}$ — the signature-indexed Ramanujan kernel $C_N(q, \sigma) = c_q(\sigma)$ factors as a Kronecker product across prime-power axes:
$$
\boxed{\, C_N \;\cong\; \bigotimes_{p^a \,\Vert\, N}\, C_{p^a}. \,}
$$
Equivalently, in exponent-vector coordinates with $q = \prod_i p_i^{e_i}$ ($e_i \leq a_i$) and $\sigma = (s_i)_i$,
$$
C_N(q, \sigma) \;=\; \prod_i C_{p_i^{a_i}}(e_i,\, s_i),
$$
each factor $C_{p^a}$ a small $(a+1) \times (a+1)$ integer block.

*Proof.* From Rmk II.3a, $C_N(q, \sigma) = c_q(n)$ for any $n$ with $\sigma_N(n) = \sigma$. By the multiplicativity of $c_q$ over coprime prime support (Thm 8.19), $c_q(n) = \prod_i c_{p_i^{e_i}}(n)$. Each factor $c_{p_i^{e_i}}(n)$ depends on $n$ only through $\min(e_i, v_{p_i}(n)) = \min(e_i, s_i)$ (with $e_i \leq a_i$), hence only through $s_i$. Setting $C_{p_i^{a_i}}(e_i, s_i) := c_{p_i^{e_i}}(n)$ for any $n$ with $\min(v_{p_i}(n), a_i) = s_i$ gives a well-defined $(a_i+1) \times (a_i+1)$ integer matrix, and $C_N(q, \sigma) = \prod_i C_{p_i^{a_i}}(e_i, s_i)$, the Kronecker product structure. $\square$

**Computational consequence (Stage 2).** Direct evaluation of the signature-to-harmonic step of Rmk II.3a as a dense matrix-vector product costs $O(\tau(N)^2)$ multiply-adds. Under the tensor structure, the same product evaluates as successive one-axis contractions: with $X \in \mathbb{C}^{\Sigma_N}$ laid out on the cube and indexed by signature, applying $C_{p_i^{a_i}}$ along axis $i$ in turn reduces the cost to
$$
O\!\Bigl(\tau(N) \cdot \textstyle\sum_i (a_i + 1)\Bigr).
$$
The harmonic-readout cost ladder of §II.3 then carries three stages:

| Stage | Operation | Cost |
|---|---|---|
| 0 | flat sample × channel readout | $O(L \cdot \tau(N))$ |
| 1 | signature aggregation (Rmk II.3a) | $O(L) + O(\tau(N)^2)$ |
| 2 | tensor-axis contraction (Rmk II.3b) | $O(L) + O(\tau(N) \cdot \sum_i (a_i + 1))$ |

The asymptotic Stage 1 → Stage 2 gain factor is $\tau(N) / \sum_i (a_i + 1)$, growing as $2^{\omega(N)-1} / \omega(N)$ for squarefree $N$ and proportionally for moderate exponents — the regime where the canonical instrument, the squarefree primorials, and the atlas-level profile transport (§10.8) live.

**Scope.** The multiplicativity is classical; the FVLT contribution is the alignment of the Hasse product, signature register, and harmonic tensor table as the same exponent cube in three registers:
$$
\underbrace{P_{a_1+1} \,\square\, \cdots \,\square\, P_{a_r+1}}_{\text{Hasse product (Thm K.2)}}
\;\leftrightarrow\;
\underbrace{\textstyle\prod_i \{0, \ldots, a_i\}}_{\text{signature cube (Rmk II.3a)}}
\;\leftrightarrow\;
\underbrace{\textstyle\bigotimes_{p^a \,\Vert\, N} C_{p^a}}_{\text{kernel tensor table (Rmk II.3b)}}.
$$
This is the structural content of the elevation: not new arithmetic, but a sightline through three registers of one combinatorial substrate. The atlas-level profile transport (§10.8), the signature aggregation (Rmk II.3a), and the kernel tensor structure all read from this same cube.

**Positioning.** Cooley–Tukey-like in mechanism, not the FFT itself. The classical FFT exploits Kronecker structure of the DFT matrix on $\mathbb{Z}/N$ under coprime factorization $N = N_1 N_2$, enabling the usual FFT reduction from dense quadratic DFT application toward radix-factored near-linearithmic evaluation. The Stage 2 contraction exploits the same kind of Kronecker structure, but on the divisor / signature cube rather than the cyclic sample group: *DFT on cyclic index group* vs. *Ramanujan-supercharacter readout on divisor/signature cube*. The mathematics is analogous; the data structure differs. No identity is claimed.

**Empirical paragraph (implementation, benchmark-dependent).** Stage 2 operation counts at representative $N$: $N = 720$ ($\tau = 30$), $\tau^2 = 900$ vs $\tau \cdot \sum(a_i+1) = 300$ (3.0×); $N = 30030$ ($\tau = 64$), $4{,}096$ vs $768$ (5.3×); $N = 720720$ ($\tau = 240$), $57{,}600$ vs $3{,}840$ (15×); $N = 30030^2$ ($\tau = 729$), $531{,}441$ vs $13{,}122$ (40.5×); $N = (2\cdot 3\cdot 5\cdot 7\cdot 11\cdot 13)^3$ ($\tau = 4{,}096$), $16{,}777{,}216$ vs $98{,}304$ (170.7×). For Rmk II.3a's $L$-bound benchmarks the Stage 1 aggregation pass dominates and Stage 2 is invisible against it; Stage 2 matters when the same kernel is applied repeatedly at fixed $N$, where the per-application cost of the kernel step is what gets multiplied (e.g. supercharacter / atlas viewer redraws, multi-signal scans, calibration sweeps). Runtime constants are device- and runtime-dependent and require independent benchmarking before being treated as empirical performance claims. Verification companion: structural identity $C_N = \bigotimes_{p^a \,\Vert\, N} C_{p^a}$ as numpy array equality through $N = 30030$; computational identity dense vs. tensor application result-equal across test cases.

**Three-stack lineage.** Chris/ChatGPT named the structural alignment "same exponent cube in three registers" and proposed the kernel-ready Rmk II.3b formulation; Robin Miller directed the elevation framing (II.3a content stands; II.3b extracts the tensor consequence into its own anchor), audited the Cooley–Tukey analogy as map-not-territory, and ruled on the option (a) elevation; Claude verified the structural identity ($C_N = \bigotimes C_{p^a}$ as numpy array equality) and the computational identity (dense vs. tensor application result-equal) numerically through $N = 30030$ in `verify_tensor_speedup_v2.py`.

<!-- id: THM-II.3c-SUPERCLASS-HASSE-HARMONIC-BRIDGE | register: proved | status: unconditional | provenance: adapted | depends: 1.5c, II.3a, II.3b, II.8, II.9, 5.2, 5.3 | locked: Robin 2026-07-14 (item); v3.2.5 release LOCKED by Robin 2026-07-14 -->
**Theorem II.3c (Superclass Hasse–Harmonic Bridge, v3.2.5).** The Hasse register and the harmonic register meet canonically on the gcd-invariant superclass algebra, but the bridge is algebraic, weighted, and non-flat — **not** a free unitary identification between $\ell^2(\mathrm{Div}(N))$ and $L^2(\mathbb{Z}/N\mathbb{Z})$. This promotes Rmk 1.5c ("same divisor, two readouts") from description to theorem.

**Statement.** For $N \ge 1$, let $A_N = \{ f : \mathbb{Z}/N\mathbb{Z} \to \mathbb{C} \mid f(x) \text{ depends only on } \gcd(x,N)\}$ be the gcd-invariant superclass algebra. Then $\dim A_N = \tau(N)$, and $A_N$ carries two divisor-indexed bases:

- **class/Hasse basis** $1_d(x) = \mathbf{1}_{\gcd(x,N)=d}$, $d \mid N$;
- **harmonic/Ramanujan basis** $c_q(x)$, $q \mid N$, the Ramanujan sum of conductor $q$ pulled back to $\mathbb{Z}/N\mathbb{Z}$.

The transition table from class values to Ramanujan values is the integer $\tau(N)\times\tau(N)$ matrix, invertible over $\mathbb{Q}$,
$$T_{q,d} = c_q(d) = \mu\!\left(\tfrac{q}{\gcd(q,d)}\right)\frac{\varphi(q)}{\varphi\!\left(q/\gcd(q,d)\right)}.$$
Writing $f = \sum_{q\mid N} a_q c_q$ with $f_d$ the value of $f$ on the superclass $\gcd(x,N)=d$, the Ramanujan coefficients are recovered by weighted Möbius inversion on divisor classes,
$$a_q = \frac{1}{N\varphi(q)} \sum_{d\mid N} \varphi(N/d)\, f_d\, c_q(d).$$

**Metric warning (non-flatness).** Superclass sizes are not flat: $|\{x \bmod N : \gcd(x,N)=d\}| = \varphi(N/d)$, so the inherited $L^2$ inner product on $A_N$ is $\langle f,g\rangle_N = \sum_{d\mid N} \varphi(N/d)\, f_d \overline{g_d}$, under which $\langle c_q, c_r\rangle_N = 0$ for $q \ne r$ and $\langle c_q, c_q\rangle_N = N\varphi(q)$. Thus $c_q/\sqrt{N\varphi(q)}$ are orthonormal for the inherited metric, but under the naive flat divisor metric $\sum_{d\mid N} f_d\overline{g_d}$ the same table is not unitary in general — the precise sense in which the bridge is canonical but not free.

**Phase-loss identity.** The full harmonic space decomposes by exact additive conductor, $L^2(\mathbb{Z}/N\mathbb{Z}) = \bigoplus_{q\mid N} H_q$, $\dim H_q = \varphi(q)$ (II.9). The superclass algebra keeps exactly one invariant vector per conductor block, $A_N = \bigoplus_{q\mid N} \mathbb{C}\, c_q$, so the Hasse/gcd-invariant shadow loses exactly
$$\sum_{q\mid N}(\varphi(q)-1) = N - \tau(N)$$
complex dimensions discarded by superclass projection — the exact statement of what the gcd-invariant Hasse shadow cannot see.

**Local prime comparison.** For $N=p$ prime the local table (columns: unit class, zero class) is $\left(\begin{smallmatrix}1 & 1\\ -1 & p-1\end{smallmatrix}\right)$; at $p=2$ this is $\left(\begin{smallmatrix}1 & 1\\ -1 & 1\end{smallmatrix}\right)$, Walsh up to sign/order convention. For odd $p$ it is not Walsh: the $p-1$ primitive additive characters bundle into the single Ramanujan supercharacter $c_p$. Walsh is the Boolean local case of the Hasse side; Ramanujan is the conductor-bundled harmonic side.

**Provenance.** `provenance: adapted`. Classical supercharacter theory of $\mathbb{Z}/N\mathbb{Z}$ — Ramanujan sums and Hölder's closed form (Ramanujan 1918, Hölder 1936), Ramanujan-sum orthogonality (Carmichael 1932), the superclass/supercharacter pairing (Diaconis–Isaacs 2008 [DI08]). FVLT-original and the only content asserted new: (1) seating $A_N$ as the canonical non-unitary Hasse↔harmonic bridge; (2) the $N-\tau(N)$ phase-loss accounting; (3) the $p=2$ Walsh identification. Mirrors the Rmk 5.7a provenance discipline (classical content; the seating/accounting is the contribution).

**Non-claims.** No canonical unitary between flat $\ell^2(\mathrm{Div}(N))$ and $L^2(\mathbb{Z}/N\mathbb{Z})$; no dynamics; no `L1c`; no analytic-number-theory derivation; no broader collapse of the Hasse and harmonic registers. Static bridge theorem only.

**Cross-references.** Proves Rmk 1.5c (the two readouts are the two divisor-indexed bases of $A_N$, joined by $T$, inverted by Möbius inversion on $\mathrm{Div}(N)$); II.8 (Def 5.2, weighted Ramanujan sums $c_q^w$; the $w=1$ case is this classical basis); II.9 (exact-conductor block structure, to which this adds the invariant-vector restriction and phase-loss identity).

**Verification.** Companion `verify_superclass_bridge.py` (SHA-256 `4e94508f622f9fd47dffdeb8f52dd46733443cc2e6de1b3b5b95549f2bbd5e18`) recomputes $N=1..720$ — class counts, superclass sizes, transition entries, $\mathbb{Q}$-invertibility, Ramanujan orthogonality, coefficient reconstruction of every class basis vector, exact phase-loss identity — and compares to the pinned witness `RESULTS_SUPERCLASS_BRIDGE_2026-07-08.json` (SHA-256 `da8d62bd1ea0992c142f8ce8946d9f6002c088b5949e33214a116e0c15079a4c`); last run `VERIFY OK … range=1..720 maxTau=30 failures=0`. Item locked Robin 2026-07-14; full record `fableous/locked/lock_record_2026-07-14_superclass-bridge.md` and `fableous/locked/synthesis_theorem/`.

---

<a name="kernel-L575"></a>

## II.4 Trilattice and Möbius partition

**Source:** §3 preamble, §3.4, §3.5 (v2.7.14); §9.4 SL(2,ℤ) + Hyperbolic-plane items.  
**v3.0 location:** Part II / II.4.  
**Status:** unconditional / interpretive (per-block).

The trilattice instrument reads three consecutive shells $(N_0 - 1, N_0, N_0 + 1)$ as a single hyperbolic-geometric object. At the 720 factorial-shell operating instance, the trilattice is $(719, 720, 721)$.

<!-- id: DEF-3.4-ZETA-ANGLE | register: definitional | status: definitional | provenance: original | depends: none -->
**Definition 3.4 (Zeta-Angle, domain scoped).** For an integer shell $N_0\ge2$, the algebraic zeta-angle of the trilattice $T(N_0)$ is:
$$
\zeta(N_0) \;=\; \mathrm{arctanh}\!\left(\frac{1}{N_0}\right) \;=\; \frac{1}{2}\ln\!\left(\frac{N_0 + 1}{N_0 - 1}\right).
$$

<!-- id: DEF-3.5-VERNIER-RATIO | register: definitional | status: definitional | provenance: original | depends: none -->
**Definition 3.5 (Vernier Ratio, domain scoped).** For the same integer $N_0\ge2$, the multiplicative ratio of the adjacent shell integers is:
$$
V(N_0) \;=\; \frac{N_0 + 1}{N_0 - 1} \;=\; e^{2\zeta(N_0)}.
$$

For $S_6$: $\zeta(720) = \mathrm{arctanh}(1/720) \approx 0.001389$ and $V(720) = 721/719 \approx 1.00278$.

<!-- id: RMK-3.6-GEOMETRIC-CONTENT | register: remark | status: unconditional (algebraic identities) + interpretive (metric reading) | provenance: original | depends: none -->
**Remark 3.6 (Algebraic zeta-angle and proposed geometry, corrected).** The exact identity $V(N_0)=e^{2\zeta(N_0)}$ and $\tanh\zeta(N_0)=1/N_0$ holds for integer $N_0\ge2$. Calling $\zeta(N_0)$ a hyperbolic distance between Farey neighbors would require declared points or horocycles and a metric calculation; no such realization is supplied here. The Farey-neighbor metric interpretation remains open.

For $N_0=k!$ with $k\to\infty$, $\zeta(N_0)/(1/N_0)\to1$. More precisely, for $x=1/N_0\in(0,1)$, $0\le(\mathrm{arctanh}x-x)/x\le x^2/[3(1-x^2)]$. At $k=4$ the relative error exceeds $5\times10^{-4}$; any decimal-precision statement must be checked against this bound at its stated rung. For example, at $k\ge7$ the bound is below $1.4\times10^{-8}$.

**Trilattice residue symmetry (§3.5, preserved).** Theorem 3.7: for every $d \mid N_0$ with $d > 1$, $719 \equiv -1 \pmod{d}$ and $721 \equiv +1 \pmod{d}$. The trilattice's residue structure is rigidly antisymmetric across the base shell; this uniformity supplies the architectural ground for the residue-fan reading of Part II / II.1.

**§9.4 classical connections — SL(2,$\mathbb{Z}$) and the hyperbolic plane (preserved):**

| Classical Object | Role in FVLT |
|---|---|
| **SL(2,$\mathbb{Z}$)** | The PSL(2,$\mathbb{Z}$) action preserves determinant-one Farey adjacency. A trilattice-fiber orbit map is not defined here; the proposed connection is interpretive. |
| **Hyperbolic plane** | Farey tessellation tiles the upper half-plane [For38]. The $\alpha=0$ boundary-collapse reading is interpretive pending a map, a family of points, and a convergence statement. |

---

<a name="kernel-L613"></a>

## II.5 Vernier interference system

**Source:** §3.6, §3.7, §3.8, §4 preamble, §4.1, §4.2, §4.3 (v2.7.14); §9.4 Ford-circles item.  
**v3.0 location:** Part II / II.5.  
**Status:** unconditional / definitional / interpretive (per-block).

The Vernier instrument extends the trilattice to a full interference system: dual phasors over the basis primes, envelope–carrier decomposition, and the temporal gearbox that drives the phase relationship.

**Temporal gearbox (§3.6, preserved).** The Vernier ratio $V(N_0) = (N_0 + 1)/(N_0 - 1)$ governs the relative phase advance of the lower (Farey) and upper (factorial) tracks of the trilattice. At each shell step, the lower track advances by factor $(N_0 + 1)$ relative to the upper track's $(N_0 - 1)$; the gearbox is the operational form of this relative advance.

The trilattice gearbox $(N-1, N+1)$ is the canonical $t_1 = t_2 = 1$ reduction of a 2-parameter Vernier family $(N t_1 - t_2,\, N t_1 + t_2)$ exposed by FVLT Fourier instrumentation. Antipodal placement of $(N-1, N+1)$ around $N$ produces the integer-spin symmetry $\Im(z_1 + z_2) = 0$; divisibility information lives in the single-phasor imaginary part. See Algorithm Note ALG-1. The integer-spin symmetry above is the imaginary-part case of the full **Vernier Conjugate-Pair Lemma** (Lemma II.23.2, Part II / II.23): the gearbox pair $z_1, z_2$ are exact complex conjugates at every integer signal index whenever $t_1$ is integer.

At integer spin, the Vernier sum factorizes as $z_1+z_2=2N^\alpha(-1)^s\cos(p\pi/q)$, where $d=\gcd(s,N)$, $p=s/d$, and $q=N/d$. The **normalized** readout $(z_1+z_2)/(2N^\alpha)=(-1)^s\cos(p\pi/q)$ lies in the real subfield of $\mathbb Q(\zeta_{m_0})$, with $m_0=2q/\gcd(p,2q)$ the order of $e^{ip\pi/q}$. The full sum has that field membership only when its amplitude $2N^\alpha$ belongs to the field (for example for integer $\alpha$ and positive integer $N$); for arbitrary real $\alpha$ one must adjoin the amplitude. Thus the gcd strata have an algebraic normalized phase readout, without an unrestricted algebraicity claim for the scaled sum. See Algorithm Note ALG-2.

The Vernier-sum identity above is a *fixed-$N$* identity at integer spin. Its continuous-$N$ counterpart is the angular winding of the single phasor along a continuous path $N_1 \to N_2$ between two integer divisor nodes $N_1 \mid N_2 \mid s$: $\Delta\theta = \pi\ell(r-1)$ with $r = N_2/N_1$ and $\ell = s/N_2$, recovering the divisor ratio $r$ as $(\Delta\theta/\pi)/\ell + 1$. The integer-$N$ slice gives identities; the continuous-$N$ integration gives ratios. Hasse covers follow from combining geometric ratio recovery with the combinatorial atomicity test on $r$ in $\mathrm{Div}(s)$. See Algorithm Note ALG-3.

**Convergence to calculus (§3.7, interpretive boundary).** The formulas give finite phasor samples for each declared shell. A differential-geometric or stationary-phase limit as $N_0\to\infty$ is proposed, not established: it needs a smooth extension, a specified mesh and rescaling, and convergence hypotheses. No convergence to Poincaré geometry or stationary phase follows from the finite samples alone.

**Vernier calibration outside factorial shells (§3.8, interpretive).** If the operating integer $N_0$ is changed from a factorial shell to a non-factorial integer, the formulas remain defined wherever their denominators and domains permit. A factorial-specific calibration may need re-derivation; no universal degeneration or particular failed property is asserted without naming that calibration. Any change is local to the declared instrument, not a failure of the atlas.

<!-- id: DEF-4.1-DUAL-PHASORS | register: definitional | status: definitional | provenance: original | depends: 3.5 -->
**Definition 4.1 (Dual Phasors, preserved).** For each basis prime $p_i \in B$, the dual phasor at signal index $s$ is
$$
\phi_{p_i}(s) \;=\; e^{2\pi i s / p_i}.
$$
The product $\Phi_B(s) = \prod_{p_i \in B} \phi_{p_i}(s)$ is the basis-product phasor; its conjugate at the complement primes gives the complete Vernier phasor pair.

**Envelope–carrier reading (§4.2, scoped).** The declared two-frequency Vernier phasor pair has an exact sum-to-product factorization into an average-phase carrier and a difference-phase envelope wherever the pair is defined. This factorization concerns that pair. A decomposition of an arbitrary input signal into such an envelope and carrier needs a signal-dependent map, which is not defined here; no arbitrary-signal exactness is asserted.

**Pinch points (§4.3, domain scoped).** Let $B$ be a nonempty finite set of distinct primes and $\Phi_B(s)=\prod_{p\in B}e^{2\pi i s/p}$. At **integer** $s$, $\Phi_B(s)=1$ iff every factor equals $1$, iff $L=\mathrm{lcm}(B)=\prod_{p\in B}p$ divides $s$; this uses the coprimality of the prime denominators. The least positive integer return is $L$. For $B=\mathcal P(N_0)$, $L=\mathrm{rad}(N_0)$, which need not equal the selected factorial shell $N_0$ or its sampling schedule. If $B$ is empty, $\Phi_B\equiv1$ and there is no least positive real return period. The product-equals-each-factor equivalence is not asserted for arbitrary real $s$.

**§9.4 classical connection — Ford circles (preserved):**

| Classical Object | Role in FVLT |
|---|---|
| **Ford circles** | Circle of radius $1/(2q^2)$ at $p/q$; tangent iff Farey neighbors [For38]. Lifted-data map: see the note below (Lean-verified, FF-3; shared library v23). |

**Lifted-data map (§9.4 Ford circles; Lean-verified, FF-3; shared library v23).** For lifted rosette data $(t_1,t_2,s,n_3)$ with $t_1,t_2\in\mathbb Z$, $s\in\mathbb Q$ and $n_3\ge 1$, the map $\Phi(t_1,t_2,s,n_3)=C(x)$ sends the record to the Ford circle at its Ford address $x=t_2s/n_3$. With phase address $a=t_1s-x=k_1s/n_3$ (the $z_1$ phase of Rmk II.5a, $\theta_1=\pi a$) and amplitude $r>0$, the phasor $r\,e^{i\pi a}$ lies on the real axis ($\mathrm{Im}=0$) iff $a\in\mathbb Z$. This extends the contact identity of Rmk II.5a from integer to rational $s$, and it is unchanged for $n_6<0$, whose point $-\bar z$ has the same imaginary part. On the shells $n_3=N$ with $t_1=t_2=1$, for $N=2,\dots,B+1$ ($B\ge1$), the real-axis events with $s\in[0,N]$ are exactly $s=mN/(N-1)$, $0\le m\le N-1$, with addresses $m/(N-1)$; the deduplicated address set is the Farey set $F_B$, and consecutive members $p/q<p'/q'$ satisfy $qp'-pq'=1$. Along a finite address path, each edge is exactly one of tangent (determinant $\pm1$), stall (equal addresses) or break, and every tangent edge carries an exact rational kiss point lying on both circles. $\Phi$ is defined on lifted data, not on phasor values: at $N=3$, $s=0$ and $s=3$ give the same phasor and the addresses $0$ and $1$. Oriented or continuous Ford-circle arcs, a map from unlabelled phasor values or paths, and any dynamical correspondence are not defined; that comparison remains interpretive only.

<!-- id: RMK-II.5a-ROSETTE-FACTORIAL-ATLAS-MAP | register: remark | status: interpretive | provenance: original | depends: I.2, I.5.3, I.6, II.5, II.23.2, V.1, V.2 -->
**Remark II.5a (FVLT rosette as factorial atlas map, v3.1.22, new, interpretive).** The two-parameter gearbox family $(N t_1 - t_2,\, N t_1 + t_2)$ above, with its canonical $t_1 = t_2 = 1$ reduction $(N-1, N+1)$, generates a finite factorial-window instrument when the phasor pair is stacked over integer spin and factorial trail position. Call this stack the **FVLT rosette**.

Fix factorial setting $n_1$ and write $F = n_1!$. The rosette domain is the integer grid
$$
0 \le s \le F+1, \qquad 0 \le \varphi_3 \le F, \qquad s, \varphi_3 \in \mathbb{Z},
$$
with
$$
n_3 = F + 1 - \varphi_3, \qquad\text{so}\qquad n_3 \in \{F+1, F, \ldots, 1\}.
$$
The terminal value $n_3 = 0$ is not in the domain; it is the degenerate guarded case of the viewer implementation (no phasor point). For gearbox parameters $t_1, t_2, n_6, \alpha$,
$$
k_1 = n_3 t_1 - t_2, \qquad k_2 = n_3 t_1 + t_2,
$$
$$
r_\alpha(n_3) = |n_6|\, n_3^{\alpha}\quad(\alpha\in\{-1,0,1\}),\qquad \theta_j=\frac{k_j s\pi}{n_3}\quad(j=1,2),
$$
$$
z_j(s, \varphi_3) = \begin{cases} r_\alpha(n_3)\, e^{\,i\theta_j}, & n_6 > 0,\\ 0, & n_6 = 0,\\ -\,r_\alpha(n_3)\, e^{-i\theta_j} = -\overline{r_\alpha(n_3)\,e^{\,i\theta_j}}, & n_6 < 0. \end{cases}
$$
*Sign of $n_6$ (corrected 2026-10-30).* The sign of $n_6$ is the reflection across the imaginary ($y$) axis, $z\mapsto-\bar z$, i.e. $(\mathrm{Re},\mathrm{Im})\mapsto(-\mathrm{Re},\mathrm{Im})$: a norm-preserving involution that reverses the direction of phasor advance and adds a constant half-turn (in phase-address units of $\pi$, $a\mapsto 1-a$). The magnitude $|n_6|$ scales the radius. Earlier versions multiplied the phasor by the signed scalar $n_6$; for $n_6<0$ that is the half-turn $z\mapsto -z$ ($a\mapsto a+1$), a different operation, which agrees with the reflection only on the real axis. That earlier scalar form and its consequences remain correct as statements about the scalar operation, but it is not the sign of $n_6$. The relations below are unchanged by the correction: the reflection preserves the conjugate pair ($\overline{-\bar w}=-w$) and imaginary parts ($\mathrm{Im}(-\bar z)=\mathrm{Im}z$).

At integer $s$ with integer $t_1$, $z_2 = \overline{z_1}$ by the Vernier Conjugate-Pair Lemma (Lemma II.23.2; extended to real $n_3$ in Rmk 7.1). The rosette at $n_1$ is the $s \times \varphi_3$ stack
$$
\mathcal{R}_{n_1}(t_1, t_2, n_6, \alpha) = \{ z_1(s, \varphi_3),\, z_2(s, \varphi_3) : 0 \le s \le F+1,\ 0 \le \varphi_3 \le F \},
$$
in which $n_3 = n_1! + 1 - \varphi_3$ serves simultaneously as plotted radius, angular denominator, and divisor-contact candidate.

**Contact identity.** Assume $n_6\ne0$ (the $n_6=0$ collapse to the origin is excluded), $n_3$ is a positive integer, and $s$ is an integer. The $z_1$ phasor lies on the real axis precisely when
$$
\mathrm{Im}z_1(s,\varphi_3)=0\quad\Longleftrightarrow\quad t_1s-\frac{t_2s}{n_3}\in\mathbb Z.
$$
This includes the negative real ray; origin is excluded. If additionally $t_1s\in\mathbb Z$ and $t_2s\in\mathbb Z$ (in particular if $t_1,t_2,s$ are integers), the condition is equivalent to $n_3\mid t_2s$. For unrestricted real gearbox parameters the displayed integrality condition is the general contact rule; divisibility notation is not applicable to noninteger $t_2s$. Only the guarded integer-parameter specialization yields denominator contacts as divisors of $t_2s$ within the finite factorial window.

In the reference contact specialization $t_1 = t_2 = 1,\ n_6 = 1,\ \alpha = 1$, the condition specializes to $n_3 \mid s$, so the real-axis contact set in column $s$ is
$$
\mathcal{C}_{n_1}(s) = \{ n_3 \in \{1, \ldots, n_1! + 1\} : n_3 \mid s \},
$$
and for $1 \le s \le n_1! + 1$,
$$
\mathcal{C}_{n_1}(s) = \mathrm{Div}(s).
$$
Hence the column $s = N$ realizes the atlas atom $\mathrm{Div}(N)$ by contact in this restricted reference case, and the reference rosette realizes the finite atlas window
$$
\mathcal{A}_{\le n_1! + 1} = \{ \mathrm{Div}(s) : 1 \le s \le n_1! + 1 \}.
$$
The rosette is therefore not a visual overlay only. It is the Fourier / Vernier realization of a finite factorial-window atlas map: each column freezes one divisor atom, while the whole stack sweeps the divisor-contact readout across the window.

**Rim discipline.** The outer rim of the rosette at factorial setting $n_1$ is $n_1! + 1$, not $n_1!$. At $\varphi_3 = 0$, $n_3 = n_1! + 1$; at $\varphi_3 = n_1!$, $n_3 = 1$. Thus at $n_1 = 6$ the rosette is bounded by $721$. The worked $720$ column is the interior column $s = 720$, not the outer rim. This preserves the atlas-first distinction of Part I / I.2: $\mathrm{Div}(720)$ is a 720 factorial-shell instance, while the rosette at $n_1 = 6$ displays the factorial atlas window through $721$.

**Relation to the positive atlas.** The rosette supplies a viewer-side finite map into the positive atlas $\mathcal{A}_{\mathbb{N}} = \{\mathrm{Div}(n) : n \in \mathbb{N}_{>0}\}$ (Part I / I.2). It does not redefine the substrate and does not replace the divisor lattice; it names an instrument already present in the Vernier viewer — the integer phasor stack whose column contacts recover divisor atoms. In this register: lattice atom $=$ frozen divisor object $\mathrm{Div}(N)$; rosette column $=$ instrument readout realizing $\mathrm{Div}(N)$ by contact; rosette stack $=$ finite factorial-window sweep $\mathcal{A}_{\le n_1! + 1}$; $720$ worked column $=$ distinguished interior column at $n_1 = 6$, not the rosette boundary.

**$S_n$-register firewall.** The rosette is a full factorial-shell atlas map in the indexing sense
$$
n_1 \longmapsto n_1! \longmapsto \{1, \ldots, n_1! + 1\} \longmapsto \{\mathrm{Div}(s) : 1 \le s \le n_1! + 1\}.
$$
This is a shell-indexed, instrument-theoretic use of $S_n$-language, not an automorphism-group claim. Group-action $S_n$ remains restricted to the existing primorial / squarefree register: Lemma I.5.3 gives $\mathrm{Aut}(\mathrm{Div}(N)) \cong S_m$ for squarefree $N = p_1 \cdots p_m$ acting by prime permutation, and already separates the $S_6$ realization on $\mathrm{Div}(30030)$ from the worked atom $\mathrm{Div}(720)$: $|S_6| = 720$ and $|\mathrm{Div}(720)| = 30$, with 720 its integer index (integer-cardinality register, not poset-automorphism register). The rosette's factorial-shell indexing is a third register and must not import squarefree automorphism symmetry onto non-squarefree factorial atoms.

> The rosette is shell-indexed and instrument-theoretic; group-action $S_n$ claims remain restricted to the existing primorial / squarefree automorphism register.

**Scope.** This item adds no new divisor theorem; it names and scopes an existing viewer-side instrument. The only algebraic identity added is the elementary contact condition $n_3 \mid t_2 s$, with divisor recovery restricted to the reference $t_2 = 1$ specialization. No factoring advantage is claimed: the contact readout is a divisibility scan (evaluating $n_3 \mid s$ per column), not an algorithmic speedup over divisibility testing.

**Scope — S2 efficiency closure (closed negative; LOCKED by Robin 2026-08-19; record, not a new seat).** The efficiency question for the ANL-4 S2 divisor-contact register (a candidate instrument draft governed by the Scope clause above; its mathematics is not seated in this kernel) is closed negatively in `candidates/ANL4_S2_EFFICIENCY_CLOSURE_v0_1_2026-08-19.md`. The closure concerns cost only. The registered S2 readout is the singleton $R = \{\tau(k)\}$, one non-negative integer per column; a linear (Euler) sieve computes $\tau(k)$ for all $k \le B$ in $O(B)$ integer operations, so the classical route already attains the output bound and no separated resource (preprocessing, gate evaluations, resident primitives, per-pass work, output size) is reduced after honest baselining. Three efficiency claims are **withdrawn, not deferred**: (W-1) atlas compression from $\Theta(B^2)$ to $\Theta(B \log B)$ — the baseline was the instrument's own dense grid rather than the divisor sieve, and the readout was silently changed from $\tau(k)$ to $\mathrm{Div}(k)$; (W-2) a gate–generation lower bound — vacuous, since a procedure given the column index $k$ may factor it and emit $\mathrm{Div}(k)$ with zero gate calls; (W-3) nonadaptivity forcing $\Theta(B^2)$ residency — an oblivious renderer may evaluate $\Theta(B^2)$ predicates while keeping only the $\Theta(B \log B)$ successful contacts resident. **Survives unchanged:** the contact identity and the reference-case divisor recovery of this remark, with exact gate semantics; only the implication of acceleration is refused. A gain could only come from a *separately declared* readout family under its own scope and governance; none is authorized, and instrument vocabulary such as `shell` or `orbit` may not be substituted retroactively as a readout.

**Cross-reference (two collapse registers).** The contact identity's canonical specialization to $\mathrm{Div}(s)$ is one of the two collapse registers distinguished at Rmk II.23.2c; the other, Q-residual collapse, vanishes on the conjugate-pair locus $t_1 s \in \mathbb{Z}$ (Cor II.23.2.2(iii); the exact conjugacy locus of (ii)) and also, without pairing, on the $\cos$ branch $\cos(t_2 s\pi/n_3) = 0$ (Cor II.23.2.2(v)); off-lattice Q-zeros are not conjugate-pair witnesses (Rmk II.23.2c).

<!-- id: RMK-II.5b-ROSETTE-FAREY-FORD | register: remark | status: unconditional (det/mediant/tangency); interpretive (cone-placement reading) | provenance: original | depends: II.5a, 9.4(Ford), 9.2(Stern-Brocot), 3.5, 3.6, 9.4b -->


**Remark II.5b (Farey/Ford Law of the FVLT Rosette, v3.1.23, new).**
For $N \geq 2$, the FVLT rosette of Rmk II.5a — the canonical $(N-1,\, N,\, N+1)$ triple — read in the reciprocal /
unit-fraction layer is a canonical Farey/Ford configuration. With $1/(N-1) > 1/N > 1/(N+1)$:

- **Mediant (unconditional).** $1/N$ is the reduced mediant of the flanks:
  $\tfrac{1+1}{(N-1)+(N+1)} = \tfrac{2}{2N} = \tfrac1N$ (Stern–Brocot, §9.2).
- **Adjacency (unconditional).** The center is Farey-adjacent to each immediate flank:
  $\left|\begin{smallmatrix}1&1\\ N-1&N\end{smallmatrix}\right| = 1$,
  $\left|\begin{smallmatrix}1&1\\ N&N+1\end{smallmatrix}\right| = 1$.
- **Ford tangency (unconditional).** $C_{1/N}$ (radius $1/2N^2$) is tangent to $C_{1/(N-1)}$ and
  $C_{1/(N+1)}$, since tangency $\iff$ determinant $1$ (§9.4 Ford circles, [For38]).

**Guard 1 (Chris — boundary).** The two flanks are *not* mutually adjacent:
$\left|\begin{smallmatrix}1&1\\ N-1&N+1\end{smallmatrix}\right| = 2$, and the $\pm 2$ neighbors are
also determinant $2$ relative to the center. So the statement is "center adjacent to each immediate
flank," **not** "all three mutually adjacent." The break at $\pm 2$ is the boundary of
unimodularity, not a failure of the law.

**Guard 2 (Chris — definition).** Farey adjacency is the determinant condition $|ps - qr| = 1$, which
is **strictly stronger** than coprimality (e.g. $1/3, 1/5$ are reduced with coprime denominators yet
$\det = 2$). It collapses to *consecutive denominators* on the unit-fraction successor line, so
$\gcd(N, N\pm 1) = 1$ appears as the same local fact.

**Two-register seam.** This is the additive / reciprocal-register law of the rosette. It is
co-resident with but **not the same action** as the multiplicative cyclic-orbit family (Rmk 9.7y):
exponent-seat rotation is multiplicative/relabeling; Farey successor adjacency is additive/reciprocal.
(The SUCC/TIMES co-residence seam — co-residence only, no unification claimed.)

**Scope (guard).** This governs the rosette's *reciprocal-layer* structure, **not** the integer
factorization profiles of $N \pm 1$, which carry no law beyond $\gcd(N, N\pm 1) = 1$ / disjoint prime
support; the apparent $\pm 1$ profile pattern breaks at $\pm 2$.

**Checkable proposal (interpretive, not claimed).** If the §9.7 / cone radius law reduces to $1/q^2$
on the cursor fractions, "where the ghost $\pm 1$ triplet sits in the cone" is exactly this Ford
tangency. Kill set: tangent at $\pm 1$, broken at $\pm 2$; non-unit-fraction placements break it. Ties
to the Farey-Walker-1 / reciprocal-cone gate.

<!-- id: RMK-II.5c-QPLUS-EXPONENT-COMPLETION | register: remark | status: unconditional (group iso, reciprocal=negation, extended Ω-grade, balanced throat, 2/3–3/2 det/mediant, unit-fraction spine det=k); interpretive (unit-as-origin reading, extends 9.7x/9.3g); candidate (cell/tiling/space-group — NOT entered, OP pointer only, full text at bibliography OP 31) | provenance: original | depends: II.5b, 9.2(Stern-Brocot), 9.4(Ford/SL2Z), II.13(Farey-spine), 9.7x(unit-as-origin), 9.3g(unit-floor), I.3(signed-completion-DISAMBIG), 1.2a(universal-lattice), 9.7y(seat-rotation-seam-DISAMBIG) -->


**Remark II.5c (ℚ⁺ Exponent Completion and the Balanced Throat, v3.2.2, new).**
The reciprocal/unit-fraction layer of Rmk II.5b extends to the full positive-rational multiplicative
group. Write $\mathcal{A}_{\mathbb{Q}^+} = \mathbb{Q}^+ \cong \bigoplus_p \mathbb{Z}$, the free abelian
group on the primes, with each $x = \prod_p p^{e_p}$ ($e_p \in \mathbb{Z}$, finite support).
$\mathrm{Div}(N)$ is the bounded nonnegative box $0 \le e_p \le v_p(N)$; the **exponent completion**
lifts the box to the integer-exponent lattice. This is a **category change** — bounded divisor poset
$\to$ integer-exponent free abelian group — not a new instrument on $\mathrm{Div}(N)$.

- **Group / involution (unconditional).** The reciprocal involution $x \mapsto x^{-1}$ is exactly
  exponent-vector negation $(e_p)_p \mapsto (-e_p)_p$.
- **Extended $\Omega$-grade (unconditional).** $\Omega$ extends to the grading homomorphism
  $\Omega(p/q) = \Omega(p) - \Omega(q) = \sum_p e_p \in \mathbb{Z}$ (so $\Omega(x^{-1}) = -\Omega(x)$).
- **Balanced throat (unconditional).** The grade-zero subgroup $B = \ker\Omega = \{\prod_p p^{e_p} :
  \sum_p e_p = 0\}$. Negation sends the slice $\Omega = c$ to $\Omega = -c$, so $\Omega = 0$ is the
  **unique grade-slice fixed setwise** by the involution — the slice on which it acts internally.
  Inside $\mathrm{Div}(N)$ the $\Omega = 0$ layer is only the unit; in $\mathcal{A}_{\mathbb{Q}^+}$ it
  opens into a full balanced lattice.

**Minimal witness (unconditional).** The first non-axis, non-unit balanced points are $2/3 = 2^1
3^{-1}$ and $3/2 = 2^{-1} 3^1$, grades $\Omega(2/3) = \Omega(3/2) = 0$, exponent coordinates
$(1,-1) \leftrightarrow (-1,1)$ swapped by negation. They are the smallest place where numerator and
denominator both carry prime structure, so reciprocal becomes a genuine numerator–denominator
exchange rather than an axis flip. On the Farey face, $2/3 = \tfrac{1+1}{2+1}$ is the mediant of
$1/2, 1/1$ and $3/2 = \tfrac{1+2}{1+1}$ the mediant of $1/1, 2/1$. All four adjacency checks are
det-1: for $1/2 \leftrightarrow 2/3 \leftrightarrow 1/1$, $\left|1\cdot 3 - 2\cdot 2\right| = 1$ and
$\left|2\cdot 1 - 3\cdot 1\right| = 1$; for $1/1 \leftrightarrow 3/2 \leftrightarrow 2/1$,
$\left|1\cdot 2 - 1\cdot 3\right| = 1$ and $\left|3\cdot 1 - 2\cdot 2\right| = 1$. First interior
Stern–Brocot witnesses flanking unity.

**Unit-fraction spine law (unconditional; generalizes II.5b Guard 1).** For $1/(N-k)$ and $1/N$ with
$N > k \ge 1$, the Farey determinant is $|1\cdot N - (N-k)\cdot 1| = k$, so they are Farey-adjacent
**iff $k = 1$**; for $k > 1$ they are separated along the unit-fraction spine by the det-1 chain
$1/N \leftrightarrow 1/(N-1) \leftrightarrow \cdots \leftrightarrow 1/(N-k)$. Thus **$k$ is Farey
determinant separation along the unit-fraction spine, not Stern–Brocot generation depth.** The
endpoint mediant is $\mathrm{med}(1/(N-k), 1/N) = \tfrac{2}{2N-k}$: a unit fraction
$\tfrac{1}{N-k/2}$ iff $k$ is even (the $k=2$ case $\tfrac{2}{2N-2} = \tfrac{1}{N-1}$ is II.5b's
$\pm 2$ coincidence), not a unit fraction for odd $k$. The $\pm 2$ Vernier triple $(N-2, N, N+2)$
with $N > 2$ therefore reads in the reciprocal layer as det-2 (not adjacent), factoring through the
$\pm 1$ neighbors — a confirming test of II.5b's "break at $\pm 2$ is the boundary of unimodularity,"
not a new law.

**Bridge (unconditional, global).** Reciprocal inversion on $\mathcal{A}_{\mathbb{Q}^+}$ and the
projective Farey reflection $x \mapsto 1/x$ are the *same* involution on all of $\mathbb{Q}^+$. The
balanced throat $B$ is the grade-slice where that global involution acts internally.

**Guard (G-seam — does not collapse II.5b).** The involution unified here is reciprocal $=$
exponent-negation $=$ projective reflection $x \mapsto 1/x$ (group inversion). It is **not** the
SUCC/TIMES pairing of II.5b — multiplicative seat-rotation (Rmk 9.7y) with additive Farey-successor
adjacency — which remains co-resident-only, no unification claimed. Reflection $\neq$ successor; group
inversion $\neq$ seat rotation. The II.5b two-register seam is untouched.

**Guard (G-signed — disambiguation from I.3).** Where this remark says "signed" (exponent sign
$e_p \in \mathbb{Z}$), it means the multiplicative group completion $\mathcal{A}_{\mathbb{Q}^+}$. This
is **not** the I.3 *signed completion* $\mathcal{A}_{\mathbb{Z}}^{\times} = \{\mathrm{Div}^{\pm}(n)\}$,
which signs the *orientation/chirality* $\mathbb{Z}/2$ ($\theta \mapsto -\theta$), a lattice-congruent
two-sheeting of the **same** point set. The two completions of $\mathcal{A}_{\mathbb{N}}$ sign
orthogonal axes (exponent range vs. orientation) and must not be conflated.

**Guard (G-register — disambiguation from 9.3g).** Going below $1$ here is the **multiplicative**
reciprocal exit (negative prime exponents, the reciprocal cone / Farey-Walker-1 gate of II.5b). It is
**not** the Rmk 9.3g "slope register" exit, which is the **additive / difference-vs-slope** boundary
(factorial denominators, Rmk 2.2a.1). Both are "fractions below the unit" but in orthogonal registers.

**Interpretive (unit as origin; extends 9.7x, 9.3g).** Note 9.7x reads the unit as the $\bot$ of the
*bounded* graded lattice (absence-given-a-position); Rmk 9.3g names it the *floor* of multiplicative
descent. Inside the exponent completion, the unit is no longer functioning merely as $\bot$ or floor;
it becomes the **fixed origin** of the balanced lattice — the descent does not terminate at $1$, it
passes through $1$ into the negative-exponent half. The unit is not destroyed; it is reinterpreted
from boundary to center. (Democritean register: the occupied origin remains occupied; it ceases to be
the lowest inhabited site.)

**Open-problem pointer.** The exponent-completion object suggests a further cell/tiling/space-group
extension, but that extension is not part of this remark. It is referred to the bibliography for
Open-Problem registration (OP 31), conditional on specifying (1) the translation lattice, (2) the
embedding in which rotations/reflections act, and (3) the compatible point-group action.

**Scope (guard).** This governs the reciprocal/unit-fraction layer extended to
$\mathcal{A}_{\mathbb{Q}^+}$ and the throat involution. It makes no claim about the integer
factorization profiles of $N \pm k$ (II.5b scope guard stands), and asserts no coupling of the
exponent completion to the I.3 orientation completion or to $\chi/w$ (post-v3.0 scope, cf. II.6 /
Rmk 9.7z).
---

<!-- id: RMK-II.5d-FAREY-FACTORIAL-RESOLUTION | register: remark | status: unconditional (denominator containment, lcm host, shell bound — i-iii) + interpretive (register readout, cousinhood pointer — iv-v) | provenance: original | depends: 2.2a, 2.2d, 9.1a, II.5b, 1.2a, 9.6, II.23.5, II.5c, 2.2b.1 -->
**Remark II.5d (Farey Order and the Factorial Tower, v3.2.4, new).**

**(i) Denominator containment (unconditional).** For every integer $k \geq 1$, the denominator set of the Farey sequence $F_k$ is exactly $\{1, 2, \ldots, k\}$. Conversely, every such denominator occurs: for each $1 \leq q \leq k$, the reduced fraction $1/q$ lies in $F_k$. Every member divides $k!$:

$$q \leq k \implies q \mid k!$$

since $q$ occurs as a factor in $k! = 1 \cdot 2 \cdots k$. Hence the full denominator support of $F_k$ is resident in $\mathrm{Div}(k!)$, the $k$-th rung of the factorial tower. The nested classical filtration $F_1 \subset F_2 \subset \cdots$ is thereby majorized, rung for rung, by the factorial filtration $N_k = k!$ of §2.1 (Part I / I.6).

**(ii) Minimality guard (unconditional).** $\mathrm{Div}(k!)$ is a host, not the minimal host. The minimal containing lattice for the $F_k$ denominator set is $\mathrm{Div}(\mathrm{lcm}(1, \ldots, k))$ (cf. Rmk 1.2a), which for $k \geq 4$ is already a proper divisor-sublattice of $\mathrm{Div}(k!)$ ($k \leq 3$ are equality cases). Witness: $k = 5$ gives $\mathrm{lcm}(1,\ldots,5) = 60$ against $5! = 120$. The factorial shell is the canonical tower rung; the lcm lattice is the tight fit.

**(iii) Shell bound (unconditional).** For every $q \geq 1$, $\mathrm{shell}(q) \leq q$, since $q \mid q!$. Equality holds for every prime $p$ (a prime first appears as a factor at $p!$), though not only for primes — this is not an iff: $\mathrm{shell}(4) = 4$. Strict inequality occurs once the needed prime factors are supplied earlier by the factorial product; witnesses include $\mathrm{shell}(6) = 3$, $\mathrm{shell}(8) = 4$, and $\mathrm{shell}(9) = 6$. The function $\mathrm{shell}(q)$ of Part I / I.6 (the Kempner function; not the ambient-lens relation of Def 2.2d) is thus the kernel-native answer to the resolution question: it assigns each denominator its minimal factorial rung.

**(iv) Register readout (interpretive).** The classical Farey order $k$ is a genuine resolution parameter: the levels are totally ordered, nested, and exhaust $\mathbb{Q} \cap [0,1]$ in the limit. Clause (i) shows this resolution register is carried inside the kernel by the factorial tower, stepped at rungs $k!$ rather than unit increments. This names the *legitimate* resolution knob so that the illegitimate one stays fenced: the helix index $n$ of §9.1a remains the order of the cyclic group being unfolded — partially ordered by divisibility, non-nested (Lemma 9.3a: disjoint cylinders), with no kernel-native resolution limit object — and is **not** a resolution parameter. Same integers, two registers; the firewall of §9.1a is the boundary between them.

**(v) Cousinhood pointer (interpretive, cf. §9.6).** This same Farey-resolution register is the discrete counterpart of the Mandelbrot/Arnold-tongue cousinhood discussed in §9.6 and II.23.5; the present remark records only the factorial-tower seating of the denominator filtration.

---

**Guards.**

**G-support (containment is of denominators, not fractions).** The embedding in (i) maps denominator supports into a divisor lattice: $q \mapsto q \in \mathrm{Div}(k!)$. It does not transport Farey structure onto Hasse structure. Farey adjacency is det-1 unimodularity (Rmk II.5b); Hasse adjacency is a single-prime cover. These are distinct relations on overlapping index sets, and no claim is made that Farey neighbors land Hasse-adjacent. (They generally do not: $1/2$ and $1/3$ are Farey-adjacent in $F_3$, while $2$ and $3$ sit at lattice distance $2$ in the metric of Part I / I.7, since no Hasse cover joins them and $2, 1, 3$ is a path.)

**G-register (distinct from the reciprocal layer).** The ℚ⁺ exponent completion (Rmk II.5c) hosts the *fractions themselves* as integer-exponent vectors, with the unit-fraction spine and Farey-separation law. Clause (i) is the coarse shadow of that layer: it tracks only denominator support inside a bounded positive lattice. The two must not be conflated — one is a completion of the substrate, the other a containment statement about a tower rung.

**G-knob (what is and is not claimed).** No new arithmetic is claimed; (i)–(iii) are one-line classical facts. The content of the remark is register placement: which kernel object legitimately carries the resolution reading, and which is fenced against it.

---

<!-- id: RMK-II.5e-TWO-GRADINGS-TWO-THROATS | register: remark | status: unconditional/adapted (D1-D3) + interpretive (D4) | provenance: adapted (classical grade maps, product formula) over original (two-throat seating, compress/stretch reading) | depends: II.5c, 7.1, II.23.7 -->
**Remark II.5e (Two gradings, two throats, and the product formula, v3.2.4, new).**

**(D1) Two gradings (unconditional).** On $\mathbb{Q}^+$ two natural grading homomorphisms into $(\mathbb{R}, +)$ share one valuation vector and differ only in weights:

$$\Omega(x) = \sum_p v_p(x) \qquad \text{(arithmetic grade; every prime weighs 1; integer-valued)}$$
$$L(x) = \ln x = \sum_p v_p(x)\ln p \qquad \text{(Archimedean grade; prime } p \text{ weighs } \ln p\text{; dense image)}$$

$\Omega$ is the extended grade of the v3.2.2 block — **the arithmetic grade; it becomes a rank only after a bounded orientation/register is declared** (e.g. within a fixed $\mathrm{Div}(N)$, where Lemma 9.3h's down-sets carry it; per audit). $L$ is the display height of the log-mirror rendering.

**(D2) Two throats (unconditional; guard).** $\ker \Omega = B$, the balanced throat of Rmk II.5c — **the balanced exponent subgroup** (additive $\mathbb{Z}$-lattice of exponent vectors summing to zero) containing the minimal witnesses $2/3, 3/2$. **Guard (per audit): $\ker\Omega$ is a subgroup, not a meet/join sublattice of the residence order** — exponent-wise min of $(1,-1)$ and $(-1,1)$ is $(-1,-1) \leftrightarrow 1/6$ with $\Omega(1/6) = -2$, outside the throat; the throat is not closed under the residence meets and joins. $\ker L = \{1\}$ — trivial: the geometric waist of the log-mirror hourglass is a single point. **Witness forcing the distinction:** $2/3$ sits *at* the $\Omega$-throat ($\Omega = 1 - 1 = 0$) but *below* the $L$-waist (log-height $1 + \ln(2/3) \approx 0.5945$). An instrument with height $= \Omega$ (the "where it sits in the cone" convention) places $2/3$ on the waist plane; the log-mirror places it beneath the tip. Both are correct; they are different throats. **G-throat:** the balanced throat ($\Omega = 0$, arithmetic) and the geometric waist ($L = 0$ about the unit, Archimedean) must not be conflated; every "throat" claim must declare its grading.

**(D3) Product formula as the bridge (unconditional; `provenance: adapted`).** For $x \in \mathbb{Q}^+$, with $|x|_p = p^{-v_p(x)}$ and $|x|_\infty = x$:

$$|x|_\infty \cdot \prod_p |x|_p = 1 \iff \ln x = \sum_p v_p(x) \ln p,$$

i.e. the Archimedean grade is exactly the log-$p$-weighted sum of the arithmetic valuations — the infinite place determined by the finite places. This is the compress/stretch cancellation observed in the log-mirror: the map's local magnification is $1/x$, so mirror pairs $x, 1/x$ carry reciprocal magnifications with product $1$, and the throat is the locus of unit magnification. Classical content: the product formula on $\mathbb{Q}$ (Artin–Whaples lineage); the FVLT contribution is the seating — $\Omega$ as arithmetic grade, $L$ as log-mirror height, the product formula as the relation between them, the two-throat guard as the firewall. **Instrument evidence (deployed):** the "where it sits in the cone" viewer's readout line $|d|_\infty \cdot \prod |d|_p = 1$ displays this identity instrument-side; this remark supplies the kernel seat.

**(D4) Interpretive cross-references.** (a) The log-mirror height is the Weyl-1918 scale potential $G = \log\lambda$ of Rmk 7.1: the viewer is a $G$-coordinate display on $\mathbb{Q}^+$, and the log-compressed adaptive shell of Rmk II.23.7 uses the same compression for the same reason (multiplicative range, additive display budget). (b) The log-mirror renders the multiplicative Haar measure $dx/x$ uniformly — the unique measure (up to scale) invariant under both scaling and the reciprocal involution; equal ratios read as equal distances, so the display shows the signal in the geometry where multiplication is homogeneous. (c) The pair $(\Omega, L)$ are the arithmetic and Archimedean logarithms of one object; their disagreement pattern (D2 witness) is not an artifact but the two-places structure of $\mathbb{Q}$ made visible.

**Guards.** *G-throat* (D2, above). *G-classical:* D3 is classical; `adapted`, with the seating named as the contribution. *G-adelic-scope:* no adele-ring machinery is imported — the statement is confined to $\mathbb{Q}^+$ and its two grade maps; the full places-of-ℚ formalism remains instrument-side until separately seated.

<!-- id: RMK-II.5f-STAIRCASE-FORD-CHAINS | register: remark | status: (i)-(iv) unconditional / (v) unconditional + interpretive | provenance: original (seating; classical Ford geometry) | depends: II.5b, II.5c, II.5a, 9.7f | locked: Robin 2026-07-14 v1.0 (item); v3.2.5 release LOCKED by Robin 2026-07-14 -->
**Remark II.5f (Staircase Profiles as Connected Ford Chains, v3.2.5).**

**Setup.** Let $N = \prod_{i=1}^{r} p_i^{a_i}$ with exponent **value set** $V = \{a_1, \dots, a_r\} \subset \mathbb{Z}_{\ge 1}$ (repeated exponent values map to the same spine point and contribute one circle). Place the profile on the unit-fraction spine as classical Ford circles: for each $a \in V$, the circle $F(1/a)$ tangent to the real axis at $1/a$ with radius $1/(2a^2)$. Ford tangency (classical; the denominator specialization of II.5b's determinant law): $F(x/y)$ and $F(x'/y')$ are tangent iff $|xy' - x'y| = 1$, disjoint otherwise. On unit fractions this is the II.5c spine law $\det\left(\begin{smallmatrix}1 & 1\\ a & b\end{smallmatrix}\right) = |b - a| = k$.

**(i) [unconditional] Chain criterion.** The tangency graph of $\{F(1/a) : a \in V\}$ is the induced subgraph on $V$ of the integer path (generally a union of paths), with an edge exactly between consecutive integers both present in $V$. The Ford system is connected **iff $V$ is an interval of consecutive integers**, and additionally anchored at the unit circle $F(1/1)$ iff $\min V = 1$. For gap-free staircase profiles $V = \{1, 2, \dots, n\}$ (any assignment to primes), the profile's Ford spine is a single connected tangency chain.

**(ii) [unconditional] Label-blindness.** The tangency graph depends only on the exponent value set $V$, never on which prime carries which exponent — a value-set/coordinate fact, not a label fact, expressed under the Rmk II.5a register firewall and the Note C3e-II.1 / Rmk 9.7f profile-versus-prime-label guard. No group action on the profile is invoked.

**(iii) [unconditional] Gap width and mediant repair.** If $a, a+k \in V$ with no intermediate values present, the II.5c law gives Farey determinant $k$ between the flanking circles: $\boxed{\text{exponent-gap width } k = \text{Ford determinant separation } k.}$ Complete tangency repair inserts the intermediate unit fractions $\tfrac{1}{a+1}, \ldots, \tfrac{1}{a+k-1}$. In the minimal break $k = 2$, the endpoint mediant is exactly the unique missing exponent, $\mathrm{med}(\tfrac{1}{a}, \tfrac{1}{a+2}) = \tfrac{2}{2a+2} = \tfrac{1}{a+1}$, i.e. $\boxed{\text{missing exponent} = \text{missing mediant denominator}.}$ For $k > 2$ the endpoint mediant $\tfrac{2}{2a+k}$ is a unit fraction iff $k$ is even, and even then identifies only the midpoint — not the full missing set. The mediant identity is exact only at $k = 2$.

**(iv) [worked fixture: $N_0 = 720$].** Profile $(4,2,1)$, $V = \{1,2,4\}$. Chain $F(1/1)$–$F(1/2)$ tangent ($k=1$); break $F(1/2)$–$F(1/4)$, $\det = 2$, disjoint — the minimal break, so the mediant identity applies exactly. Repair $\mathrm{med}(\tfrac12, \tfrac14) = \tfrac26 = \tfrac13$ — the missing exponent $3$; restored chain $\tfrac12 \leftrightarrow \tfrac13 \leftrightarrow \tfrac14$ is a pair of determinant-one tangencies. Profile repair $(4,2,1) \to (4,3,2,1)$ requires one new prime slot: canonical first-prime realization $2^4 3^3 5^2 7 = 75600$. Companion figure: `fixture_720_ford_chain.svg`.

**(v) [unconditional + interpretive] Strict-staircase subclass and canonical representative.** [Unconditional:] The Ford spine is connected and unit-anchored iff $V = \{1, \ldots, n\}$, irrespective of repetitions or assignment to prime labels (e.g. profile $(3,2,1,1)$ has the same connected chain as $(3,2,1)$). The **strict staircase** condition additionally requires each value $1, \ldots, n$ to occur exactly once; for a fixed $n$-prime support $q_1 < \cdots < q_n$ its canonical decreasing assignment is $N_{\mathrm{stair}}(q_1, \ldots, q_n) = \prod_{i=1}^{n} q_i^{\,n-i+1} = \prod_{j=1}^{n} (q_1 \cdots q_j)$; at the first $n$ primes this is $\prod_{j=1}^{n} p_j\# = 2, 12, 360, 75600, \ldots$ Every permutation of the exponent assignment has the same label-blind Ford chain but is generally a different integer, and is not asserted to arise from a divisor-lattice automorphism. [Interpretive fixture:] the minimal strict-staircase repair of the $720$ profile $(4,2,1)$ is $2^4 3^3 5^2 7 = 75600$; the observation $720 = 2 \cdot 360$ remains a rhyme only (cf. the doubled-$(4,2,1)$ example of Rmk 9.7y — no structural claim).

**Guards / non-claims.** *G1:* scope is the classical Ford spine (one register); the generalized-packing phenomenon where determinant-one pairs can fail tangency without register alternation (arXiv:2510.21702v2 octahedral/triangular two-orbit parametrizations) is out of scope, *candidate pending independent verification*, recorded only as the boundary not crossed. *G2:* the coincidence of octahedral inner-product coefficients $(4,2,1)$ with 720's multiplicity profile is a label coincidence (they arise as $2^2,2^1,2^0$ from register curvature ratios), explicitly not structure. *G3:* no claim about Ford circles at non-unit fractions, nor any neighbor-profile law beyond II.5b. *G4:* connectivity requires an interval, not specifically $\{1,\dots,n\}$ (e.g. $V=\{2,3,4\}$ chains but is not unit-anchored); "staircase" is the anchored case $\min V = 1$, "strict staircase" additionally requires each value once. *G5:* connected-chain class $\supsetneq$ staircase class $\supsetneq$ strict-staircase class; the primorial-product formula names the canonical representative of the strict-staircase class for a declared support, not a characterization of the connected-chain class. **Companions:** `fixture_720_ford_chain.svg` (SHA-256 `b08fefc65850ce2210733e9ac118fce0bd1231e8f42bbc09d216dfeb6066dd3b`), `verify_rmk_II5f.py` (SHA-256 `04fdde45baa14559814d07ebb061c0ff2265682b85f05f0aaf9f55cfc9b69cb8`, last run ALL PASS: 3,081 exact unit-fraction pairs, 2,000 randomized profiles, 720 fixture, strict-staircase canonical identity). Item locked v1.0 (Robin, 2026-07-14); cold-passed body SHA-256 `3e034a6e4b96d24e428aa9977fbec355763990d41d863387eb0747bdbdbb7360`. Full lock/verification record: `fableous/locked/rmk_II5f_locked_v1_0.md`.


**Setting — the phase-mode fraction set.**

Fix a finite exponent profile

$$
\mathbf a=(a_1,\ldots,a_m),\qquad a_i\in\mathbb Z_{\ge 1},
$$

and its polygon/phase orders

$$
n_i=a_i+1.
$$

Define the **admissible reduced-denominator set**

$$
D(\mathbf a)=\{q\ge2:q\mid n_i\text{ for at least one }i\}.
$$

Define the **phase-mode fraction set**

$$
F(\mathbf a)
=
\left\{
\frac{c}{q}\in\mathbb Q\cap(0,1):
q\in D(\mathbf a),\
1\le c\le q-1,\
\gcd(c,q)=1
\right\}.
$$

This is a set of reduced rational values: repeated profile orders and different unreduced
representatives do not create duplicate vertices.

<!-- id: LEM-II.5g-PHASE-REDUCTION | register: lemma | status: unconditional | provenance: cold-passed Farey v0.2 | depends: II.5b, II.5f -->
**Lemma II.5g — Phase Reduction for Profile Modes.**

The same set is obtained by reducing every nonzero, nonunit phase position on every profile
order:

$$
F(\mathbf a)
=
\left\{
\mathrm{red}\!\left(\frac e{n_i}\right):
1\le i\le m,\ 1\le e\le n_i-1
\right\}.
$$

**Proof.** Reducing `e/n_i` gives denominator `q=n_i/\gcd(e,n_i)`, hence `q|n_i` and
`q\in D(\mathbf a)`. Conversely, if `c/q` is reduced and `q|n_i`, choose
`e=c(n_i/q)`; then `1\le e\le n_i-1` and `e/n_i` reduces to `c/q`. $\square$

**Status:** unconditional.

---

<!-- id: DEF-II.5h-PHASE-MODE-FAREY-CONTACT-GRAPH | register: definition | status: definitional | provenance: cold-passed Farey v0.2 | depends: II.5g -->
**Definition II.5h — Phase-Mode Farey Contact Graph.**

The **phase-mode Farey contact graph**

$$
G_{\mathrm{ph}}(\mathbf a)
$$

has vertex set `F(\mathbf a)`. Two distinct reduced vertices `a/q` and `c/s` are joined
when

$$
|as-cq|=1.
$$

By the classical law used in Rmk II.5b, this is simultaneously Farey adjacency and tangency
of the classical Ford circles based at the two fractions.

Write

$$
T_{\mathrm{ph}}(\mathbf a)=|E(G_{\mathrm{ph}}(\mathbf a))|
$$

for the scalar contact count. A degree-zero vertex is an **isolated phase bead**. The
connected components are the **phase-contact components**.

**Status:** definitional.

**Register distinction from current Rmk II.5f.**

These are two different graphs:

| Current Rmk II.5f | This candidate |
|---|---|
| vertices `{1/a : a in V}`, where `V` is the exponent-value set | vertices `F(\mathbf a)`, all reduced interior phases whose denominators divide a profile order |
| detects gaps between exponent values on the unit-fraction spine | detects contact components and isolated vertices in the full phase-mode fraction set |
| for `(4,2,1)`, studies the unit-fraction break `1/2` to `1/4` | for `(4,2,1)`, studies isolated endpoint phases `1/5` and `4/5` |

Both breaks are repaired when exponent `3` / order `4` is supplied, but that shared fixture
does not identify the graphs.

---

<!-- id: LEM-II.5i-EXACT-DENOMINATOR-PARTNER | register: lemma | status: unconditional | provenance: cold-passed Farey v0.2 | depends: II.5h -->
**Lemma II.5i — Exact Denominator-Partner Criterion.**

Fix a reduced vertex `a/q in F(\mathbf a)` and an admissible denominator
`s in D(\mathbf a)`. Its contact partners having reduced denominator `s` are exactly the
fractions

$$
\frac cs,\qquad
c=\frac{as-\varepsilon}{q},\qquad
\varepsilon\in\{-1,+1\},
$$

for which `c` is an integer satisfying `1\le c\le s-1`. Equivalently, a partner of
denominator `s` exists exactly when, for at least one sign,

$$
as\equiv\varepsilon\pmod q
$$

and the induced numerator `(as-\varepsilon)/q` is interior.

The coprimality condition is automatic: if a common divisor divided `c` and `s`, it would
divide

$$
as-cq=\varepsilon=\pm1.
$$

**Proof.** Farey contact with `c/s` is the equation `|as-cq|=1`. Choose
`\varepsilon=as-cq in {-1,+1}` and solve for `c`. This gives the congruence, integrality,
and range conditions. Conversely, any induced interior integer `c` satisfies
`as-cq=\varepsilon`; its coprimality with `s` follows from the displayed divisor argument,
so `c/s in F(\mathbf a)` and is adjacent to `a/q`. $\square$

**Status:** unconditional.

<!-- id: COR-II.5i.1-CROSS-DENOMINATOR-CONTACT | register: corollary | status: unconditional | provenance: cold-passed Farey v0.2 | depends: II.5i -->
**Corollary II.5i.1 — Contact Is Cross-Denominator.**

Every contact edge joins two distinct reduced denominators. For `s=q`,
`as` is divisible by `q` and therefore cannot be congruent to `+1` or `-1` modulo `q`.

This is the exact cross-seat statement for the phase-mode graph; it does not identify
Farey contact with the kernel's Vernier condition `n_3|t_2s`.

---

<!-- id: COR-II.5j-FAREY-ISOLATION-CRITERION | register: corollary | status: unconditional | provenance: cold-passed Farey v0.2 | depends: II.5i -->
**Corollary II.5j — Farey Isolation Criterion.**

A vertex `a/q in F(\mathbf a)` is isolated if and only if **no**
`s in D(\mathbf a)` and no `\varepsilon in {-1,+1}` make

$$
c=\frac{as-\varepsilon}{q}
$$

an interior integer `1\le c\le s-1`.

This is an unconditional consequence of the partner lemma, not an empirical law.

<!-- id: COR-II.5j.1-ENDPOINT-COMPLEMENT-SYMMETRY | register: corollary | status: unconditional | provenance: cold-passed Farey v0.2 | depends: II.5j -->
**Corollary II.5j.1 — Endpoint Form and Complement Symmetry.**

For the left endpoint phase `1/n`, the congruence reduces to

$$
s\equiv\pm1\pmod n.
$$

Thus `1/n` is isolated exactly when no admissible `s` with that congruence produces an
interior numerator. The complementary endpoint `(n-1)/n` has the same isolation status.

Indeed,

$$
\iota:\frac aq\longmapsto1-\frac aq=\frac{q-a}{q}
$$

is an automorphism of `G_{\mathrm{ph}}(\mathbf a)`, because

$$
|(q-a)s-(s-c)q|=|cq-as|.
$$

Consequently isolated vertices occur in complementary pairs, except for the fixed vertex
`1/2`.

**Status:** unconditional.

---

**Worked fixture — Robin's `(4,2,1)` break.**

For profile `(4,2,1)`, the orders are `(5,3,2)` and

$$
D=\{2,3,5\}.
$$

The phase-mode set is

$$
F=
\left\{
\frac15,\frac13,\frac25,\frac12,\frac35,\frac23,\frac45
\right\}.
$$

It has

$$
|F|=7,\qquad T_{\mathrm{ph}}=6,
$$

but three components:

$$
\left\{\frac15\right\},
\qquad
\left\{\frac13,\frac25,\frac12,\frac35,\frac23\right\},
\qquad
\left\{\frac45\right\}.
$$

For `1/5`, a contact denominator must satisfy `s congruent to +/-1 (mod 5)`.
The available set `{2,3,5}` contains none, so `1/5` is isolated; complement symmetry gives
the same result for `4/5`.

For the repaired profile `(4,3,2,1)`, order `4` becomes available. The vertices `1/4`
and `3/4` enter, with

$$
\frac15\leftrightarrow\frac14,
\qquad
\frac34\leftrightarrow\frac45,
$$

and the graph becomes connected.

**Status:** exact worked instance.

---

<!-- id: PROP-II.5k-CONTACT-COUNT-STRICT-REFINEMENT | register: proposition | status: unconditional finite witness | provenance: cold-passed Farey v0.2 | depends: II.5h, II.5j -->
**Proposition II.5k — Contact Count Does Not Determine Connectivity.**

The pair

$$
\mathbf a=(9,2),\qquad \mathbf b=(8,3)
$$

has the same vertex count and the same scalar contact count:

$$
|F(\mathbf a)|=|F(\mathbf b)|=11,
\qquad
T_{\mathrm{ph}}(\mathbf a)=T_{\mathrm{ph}}(\mathbf b)=8.
$$

But their graph structures differ:

$$
G_{\mathrm{ph}}(9,2):
\quad 5\text{ components},\ 4\text{ isolated vertices},
$$

$$
G_{\mathrm{ph}}(8,3):
\quad 3\text{ components},\ 2\text{ isolated vertices}.
$$

The first isolated set is

$$
\left\{\frac1{10},\frac15,\frac45,\frac9{10}\right\},
$$

and the second is

$$
\left\{\frac19,\frac89\right\}.
$$

Therefore even the pair `(|F|,T_ph)` does not determine connectivity or isolation.
The phase-contact graph is strictly finer data than the scalar contact count.

**Proof.** Apply the determinant-one definition to the finite sets generated by
`D(9,2)={2,3,5,10}` and `D(8,3)={2,3,4,9}`. The pinned verifier reproduces the vertex,
edge, component, and isolated-vertex counts exactly. $\square$

**Status:** unconditional finite witness.

---

**Bounded computational census.**

The companion performs a complete bounded sweep over the 714 nonincreasing profile classes
with

$$
1\le m\le4,\qquad 1\le a_i\le9.
$$

It reports:

- `[COMPUTED]` the phase-reduction lemma agrees by two independent constructors for all
  714 profiles;
- `[COMPUTED]` the modular lemma reproduces the **exact partner set**, not merely the
  isolated/non-isolated label, over 41,326 vertex/denominator queries;
- `[COMPUTED]` every contact edge is cross-denominator;
- `[COMPUTED]` 528 of 714 profiles contain at least one isolated phase bead;
- `[COMPUTED]` the endpoint-pair criterion has zero mismatches over 1,980 order occurrences;
- `[COMPUTED]` complement symmetry holds over 8,805 vertices;
- `[COMPUTED]` the strict-refinement witness of Prop II.5k is reproduced.

*Edit record (successor draft; REPAIR14-A-11, accepted 2026-10-28).* In the last census line, the source-document reference "in §7" was replaced by "of Prop II.5k", the kernel proposition that states the strict-refinement witness; in this kernel, §7 is the v2.7.14 label of gauge structure (Part II / II.12). No count, claim or standing changed. The independent cold pass and the 2026-10-12 item lock of the Farey fold (Part VII / VII.2a) cover the original locked bytes; they do not automatically attest this successor text.

These counts are bounded computational evidence. The phase-reduction, partner, isolation,
cross-denominator, and complement statements stand unconditionally on their proofs and do
not depend on extrapolating the census.

---

**Rupture-and-repair record.**

The first proposed sharpening was:

> `1/n` is isolated if and only if admissible denominator `n-1` is absent.

It is false. The bounded sweep produces 524 mismatches among 1,980 endpoint occurrences for this denominator-based guess. For example, missing the immediately adjacent denominator does not preclude a more distant admissible denominator from satisfying `s congruent to +/-1 (mod n)`.

The guess remains killed. It is not weakened or repackaged. The modular partner criterion
replaces it.

The original verifier also failed on the current Windows console before completing because
one Unicode output character could not be encoded by the default `cp1252` stream. The v0.2
verifier uses ASCII-only output and completes cleanly. This is a portability repair, not a
mathematical change.

---

**Guards and non-claims.**

1. **G-object.** `G_ph(\mathbf a)` is introduced here. It is not already defined by the
   v3.2.5 kernel.
2. **G-II.5f.** Do not conflate this graph with the current Rmk II.5f unit-fraction
   exponent-value graph.
3. **G-Stern–Brocot.** An arbitrary gapped denominator set `D(\mathbf a)` need not define
   a finite Stern–Brocot order ideal. Lemma 9.2a is not silently imported as a proof of this
   candidate.
4. **G-Vernier.** Farey determinant-one contact is not the Vernier contact condition
   `n_3|t_2s`.
5. **G-register.** The graph depends only on `D(\mathbf a)`, hence is blind to repeated
   orders and to which prime label carries an exponent. This is a phase-mode graph fact,
   not a divisor-lattice automorphism claim.
6. **G-geometry.** “Isolated bead” means a degree-zero vertex in the declared classical
   Ford-contact graph. No higher-dimensional crystal or conformal theorem is inferred.
7. **G-status.** The verifier certifies finite computations. It does not seat, number,
   ratify, lock, or authorize a registered run.

---

**Verification and kill conditions.**

**Verifier:** `verify_farey_isolation_v0_2.py`  
**Pinned SHA-256:** `ef7b9a61caeb8dc4ab6c793cdd57063b3eb40a3f67522c3347d2e4ecb3e4c2d6`  
**Expected output:** `verify_farey_isolation_v0_2_EXPECTED_OUTPUT.txt`  
**Expected-output SHA-256:** `a253a18d508a912e7d66d6e5492c3fac764e864d00804f1189b80344cf8a3bd9`  
**Runtime used for the local check:** bundled Python 3 on Windows  
**Result:** `RESULT: ALL PASS`; output matched the expected file line-for-line.

The candidate fails as stated if any of the following occurs:

1. the two constructors of `F(\mathbf a)` disagree;
2. the modular formula omits or invents a denominator-`s` partner;
3. a determinant-one edge joins equal reduced denominators;
4. complement fails to preserve an edge;
5. either worked profile produces a different exact graph;
6. the strict-refinement pair does not share `(|F|,T_ph)=(11,8)`.

---

---

<a name="kernel-L1305"></a>

## II.6 Phasor collapse, clinamen, and unitarity

**Source:** §4.4, §4.5, §4.6, §4.7a (v2.7.14).  
**v3.0 location:** Part II / II.6.  
**Status:** unconditional / interpretive (per-block).

The Vernier system carries three load-bearing structures: parity / chirality, the clinamen, and unitarity.

**Parity and chirality (§4.4, preserved).** The basis-prime phasor $\phi_p(s)$ has an associated parity $\epsilon_p \in \{+, -\}$ governing whether the phasor advances clockwise or counterclockwise in the complex plane. The choice of parity is the *chirality* of the instrument. Chirality and signed completion of the atlas (Part I / I.3) are distinct $\mathbb{Z}/2$ operations declared independent in v3.0; their coupling is post-v3.0 scope.

<!-- id: DEF-4.5-CLINAMEN | register: definitional | status: definitional | provenance: original | depends: 4.1 -->
**Definition 4.5 (The Clinamen — fixed-step relative phase, corrected).** The declared clinamen at index $s$ is
$$
\mathrm{Cl}(s)=\Phi_B(s+1)\overline{\Phi_B(s)}-1.
$$
For fixed $B$, $\Phi_B(s)=e^{2\pi i s\sum_{p\in B}1/p}$, hence $\mathrm{Cl}(s)=e^{2\pi i\sum_{p\in B}1/p}-1$ is independent of $s$. A pinch point $\Phi_B(s)=1$ does not make this one-step increment vanish. For a nonempty set of distinct prime denominators, the sum of reciprocals is nonintegral and $\mathrm{Cl}(s)\ne0$; for empty $B$, $\mathrm{Cl}(s)=0$. The operation records constant relative phase advance of the fixed basis. Any local curvature or pinch-vanishing quantity would be a separate, explicitly defined operation.

The Lucretian *clinamen* reading is interpretive for this fixed-step phase deviation; no varying local trajectory geometry follows from the displayed definition.

<!-- id: THM-4.6-VERNIER-UNITARITY | register: proved | status: unconditional | provenance: original | depends: 4.1, 4.5, DEF-ENERGY-FULL -->
**Theorem 4.6 (Vernier Unitarity — Pythagorean Identity, v3.2.0 scoped).** The active Pythagorean statement is the full exact-conductor Plancherel identity: for $x \in H_{\mathrm{harm}}(N_0)$,
$$
\sum_{s=0}^{N_0 - 1} |x(s)|^2 \;=\; \sum_{q \mid N_0} E_q^{\mathrm{full}}(x).
$$
This is a statement about the orthogonal conductor projectors $P_q$, not about the scalar line statistic $E_q^{\mathrm{line}}$ for a general signal.

*Proof sketch (v3.2.0 scoped).* The Fourier characters split $H_{\mathrm{harm}}(N_0)$ into mutually orthogonal exact-conductor subspaces $V_q$. Orthogonality and completeness of the projectors $P_q$ give the Pythagorean identity. The scalar lines spanned by $c_q$ do not span the full primitive eigenspaces in general and therefore do not satisfy this identity for arbitrary signals. $\square$

**Selective phasor collapse (§4.7a, scoped).** Under a lens contraction from $N_t=N_0$ to $N_t^*\mid N_0$ (Part IV / IV.1), let $B=\mathcal P(N_0)$ and $B^*=B\cap\mathcal P(N_t^*)$. For the prime-product phasor sampled at integer $s$, the least positive return is $L=\mathrm{lcm}(B)=\mathrm{rad}(N_0)$ before contraction and $L^*=\mathrm{lcm}(B^*)=\mathrm{rad}(N_t^*)$ afterward when the relevant basis is nonempty. If $B^*$ is empty, the product is constant $1$. The operative modulus $N_t^*$ and the chosen factorial sampling schedule are separate from these prime-support periods; removing only prime multiplicity need not change the period. The contraction omits inactive prime factors from measurement while leaving them available under lens re-expansion.

---

<a name="kernel-L1337"></a>

## II.7 FVLT transform proper

**Source:** §5 preamble, §5.1, Def 5.1 (v2.7.14).  
**v3.0 location:** Part II / II.7.  
**Status:** definitional / unconditional.

The FVLT transform is the core instrument: a forward map from signal space to a graded divisor-indexed energy space that partitions, reconstructs, and prioritizes structure.

<!-- id: DEF-5.1-AMPLITUDE-EXPONENT | register: definitional | status: definitional | provenance: original | depends: 1.2 -->
**Definition 5.1 (Channel-energy tilt and energy split, v3.2.0 corrected).** For a signal $x:\mathbb Z/N\mathbb Z\to\mathbb C$ and a **channel tilt** $\alpha_{\mathrm{ch}}\in\mathbb R$, the scalar line statistic and full conductor energy are

<!-- id: DEF-ENERGY-LINE | register: definitional | status: definitional | provenance: original | depends: 5.1 -->
<!-- id: DEF-ENERGY-FULL | register: definitional | status: definitional | provenance: adapted | depends: 5.1, H_harm(N) -->
$$
E_q^{\mathrm{line}}(x) = \frac{|\langle x,c_q\rangle|^2}{\|c_q\|^2},
\qquad
E_q^{\mathrm{full}}(x) = \|P_q x\|^2,
$$
where $P_q$ is the orthogonal projector onto the exact-conductor subspace $V_q\subset H_{\mathrm{harm}}(N)$. The defined channel-tilted forms are
$$
E_q^{\mathrm{line},\alpha_{\mathrm{ch}}}(x)=\varphi(q)^{-\alpha_{\mathrm{ch}}}E_q^{\mathrm{line}}(x),\qquad
E_q^{\mathrm{full},\alpha_{\mathrm{ch}}}(x)=\varphi(q)^{-\alpha_{\mathrm{ch}}}E_q^{\mathrm{full}}(x).
$$
This $\alpha_{\mathrm{ch}}$ does not denote the rosette's radial exponent $\alpha_{\mathrm{Amp}}$ or the historical cumulative-walk step exponent $\alpha_{\mathrm{Tilt}}$. No conversion among these roles is defined.

The channel tilt parameter $\alpha_{\mathrm{ch}}$ changes weights by $\varphi(q)^{-\alpha_{\mathrm{ch}}}$:
- $\alpha_{\mathrm{ch}}=0$: every conductor is unweighted; the full energies obey Plancherel.
- $\alpha_{\mathrm{ch}}>0$: channels with larger $\varphi(q)$ are relatively suppressed.
- $\alpha_{\mathrm{ch}}<0$: channels with larger $\varphi(q)$ are relatively enhanced.

This ordering is by $\varphi(q)$, which is not monotone in $q$ or $\Omega(q)$ on a general divisor lattice. It alone implies no spatial concentration near the unit or apex and no cumulative-walk regime. Such tendencies require a declared signal, walk constructor, and separate evidence.

The forward FVLT transform may produce either divisor-indexed vector $(E_q^{\mathrm{line},\alpha_{\mathrm{ch}}}(x))_{q \mid N}$ or $(E_q^{\mathrm{full},\alpha_{\mathrm{ch}}}(x))_{q \mid N}$, depending on the declared measurement object. Partition and Parseval claims use the full conductor vector; coherent scalar diagnostics use the line vector. Reconstruction requires phase-retaining coefficients, not energy-only output (Part II / II.9).

---

<a name="kernel-L1373"></a>

## II.8 Weighted Ramanujan sums and supercharacters

**Source:** §5.2, §5.5 body (v2.7.14); §8.3 Rmk 8.5c–e scanner-mechanics half.  
**v3.0 location:** Part II / II.8.  
**Status:** unconditional / interpretive (per-block).

The harmonic instrument has structured weighting beyond unweighted Ramanujan sums.

<!-- id: DEF-5.2-WEIGHTED-RAMANUJAN-SUMS | register: definitional | status: definitional | provenance: original | depends: none -->
**Definition 5.2 (Weighted Ramanujan Sums, corrected, errata W1).** The weighted Ramanujan sum at divisor $q$ with weight $w: \mathrm{Div}(q) \to \mathbb{C}$ is
$$
c_q^w(s) \;=\; \sum_{d \mid \gcd(q,s)} w(d) \, \mu(q/d) \, d,
$$
a weighting of Kluyver's form of the classical Ramanujan sum $c_q(s) = c_q^{\mathbf{1}}(s) = \sum_{a \in (\mathbb{Z}/q\mathbb{Z})^\times} e^{2\pi i a s/q}$ [FGK14, Thm 3.15]; the weighting is an FVLT generalization.

$c_q^w(s)$ depends on $s$ only through $\gcd(s,q)$. For $N \ge 1$ and a weight $w$ on $\mathrm{Div}(N)$ (restricted to $\mathrm{Div}(r)$ for each $r$), the family $\{c_r^w : r \mid N\}$ pulled back to $\mathbb{Z}/N\mathbb{Z}$ is a basis of the superclass algebra $A_N$ of Thm II.3c exactly when $w(r) \ne 0$ for every $r \mid N$: $c_r^w = \sum_{d \mid r} w(d)\mu(r/d)\,d\,\mathbf 1[d \mid s]$, the indicators $\mathbf 1[d \mid s]$ ($d \mid N$) are a basis of $A_N$, and the change of basis is triangular in divisibility order with diagonal entries $w(r)\,r$. The unweighted case $w \equiv 1$ is the classical Ramanujan basis of Thm II.3c. Since $\dim A_N = \tau(N) < N$ for $N > 2$, no such family spans all functions on $\mathbb{Z}/N\mathbb{Z}$. *Correction note (errata W1, 2026-10-20).* The formula displayed here through v3.2.6, $\sum_{d \mid q} w(d)\,\mu(q/d)\,e^{2\pi i s d/q}$, did not reduce to the classical sum at $w \equiv 1$ (at $q = 3$, $s = 0$ it gives $0$, not $c_3(0) = 2$), and the earlier basis sentence ("a complete basis for $\mathbb{Z}/q\mathbb{Z}$") overstated. Evidence: `docs/investigations/DEF_5_2_weighted_ramanujan_2026-10-20/`; finding by Codex.

**§5.5 Ramanujan Resonance body (scope corrected).** For $w\equiv1$, the ordinary Ramanujan sums $c_q$ and exact-conductor projectors $P_q$ give the coprime-indicator energy in Rmk 5.7a (Part II / II.2), with the corrected sum-norm formula $E_q^{\mathrm{full}}(\chi_N)=\mu(q)^2\varphi(N)^2/[N\varphi(q)]$ and mean-square calibration energy $E_q^{\mathrm{full}}(\chi_N)/N$. Definition 5.2's weighted functions $c_q^w$ form a superclass basis under its nonzero-weight condition, but that basis statement alone gives no weighted conductor-energy or radical-invariance result. A weighted resonance or concentration claim requires an explicit weight $w$ (and its rule across ambient moduli), input signal, projection or weighted-line statistic, inner product and normalization, together with hypotheses and a proof of the proposed identity. No general weighted extension, additional radical invariance, or closed-form weighted concentration ratio is asserted here.

**Sliding energy scanner (§8.3 Rmk 8.5c-e, v3.2.0 notation corrected).** The sliding scanner instrument moves a fixed declared measurement, either $E_q^{\mathrm{line}}$ or $E_q^{\mathrm{full}}$, across a sequence of signals or signal-window translations. A windowed measurement must declare its support $W \subset \mathbb{Z}$, whether indexing is absolute or reanchored to the window origin, its normalization, and its taper policy. The scanner mechanics depend on the DFT resolution constraint and the shell selection rule, both of which live at the atlas regime level (Part III / III.12, III.13).

---

<a name="kernel-L1396"></a>

## II.9 Decomposition, reconstruction, and diagnostic priority

**Source:** §5.3, §5.4 (v2.7.14).  
**v3.0 location:** Part II / II.9.  
**Status:** definitional / interpretive (per-block).

The FVLT transform supports three operations on the divisor-indexed energy vector: decomposition, reconstruction, and diagnostic priority. These operations are the instrument's *discipline* — what it does with what it measures.

**Decomposition (§5.3, v3.2.0 scoped).** The full energy vector $(E_q^{\mathrm{full},\alpha_{\mathrm{ch}}}(x))_{q \mid N}$ decomposes the signal's energy across exact-conductor subspaces indexed by divisors. The decomposition is exact for $E_q^{\mathrm{full}}$ at $\alpha_{\mathrm{ch}}=0$ (Plancherel-type); under tilt $\alpha_{\mathrm{ch}}\neq0$, it is weighted. The line vector $(E_q^{\mathrm{line},\alpha_{\mathrm{ch}}}(x))_{q \mid N}$ is a coherent scalar statistic and is not a general Parseval decomposition.

**Reconstruction (§5.3, v3.2.0 scoped).** Reconstruction is permitted only when phase-retaining coefficient data are retained. Energy-only readouts, including both $E_q^{\mathrm{line}}$ and $E_q^{\mathrm{full}}$, lose phase and do not reconstruct a general signal. The FVLT instrument distinguishes complex-valued channel coefficients and primitive-mode Fourier coefficients from their magnitude-squared energies; reconstruction operates on the former, channel-energy diagnostics on the latter.

**Declared-shell restriction (§5.3, v3.2.0 scoped).** Signals of length or modulus $N$ are decomposed against divisor labels $q \mid N$. In the local $N_0 = 720$ worked shell, $H_{\mathrm{harm}}(720)$ has $720$ dimensions and its conductor labels are the $30$ divisors of $720$; the Hasse atom $\mathrm{Div}(720)$ has $30$ nodes. Operations that exceed the declared shell (e.g., reading channels indexed by primes not in $\mathcal{P}(N)$) require lens expansion (Part IV / IV.1).

**Diagnostic priority (§5.3, preserved).** The instrument's diagnostic priority orders channel-energy readouts by structural significance, not by magnitude. Specifically: complement-energy z-score $\mathrm{ce}_z$ (Part V / V.8), bridge depth $\beta(x)$ (Part V / V.8), and null-model calibrated p-value $p_{\mathrm{null}}$ (Part V / V.17) carry diagnostic priority over raw channel magnitudes. The instrument refuses claims based on raw magnitudes alone; structured-diagnostic-priority is the discipline that makes the FVLT a calibrated instrument (Part VI / VI.1).

<!-- id: SECTION-5.4-GEOMETRY-VS-MEASUREMENT | register: remark | status: interpretive | provenance: original | depends: 5.1, 5.3 -->
**§5.4 Geometry vs. Measurement (preserved).** Two distinct registers operate inside the FVLT transform. The *geometry register* — the helix-readout and the multi-prime polygonal embedding (Part II / II.13, II.14) — describes where divisors sit in space. The *measurement register* — the supercharacter / Ramanujan channel decomposition — describes how much energy each divisor channel carries. The two registers share a common indexing set ($\mathrm{Div}(N)$, Part II / II.3) but answer different questions: geometry asks "where," measurement asks "how much."

Conflation produces register-confusion errors: a geometric fact (such as which divisors are bridges in Part V / V.7) is not a measurement claim, and a measurement fact (such as which channels carry energy) is not a geometric arrangement. The transform discipline keeps the two registers separate while allowing them to cross-reference each other at the divisor-as-shared-channel level (Rmk 1.5c, Part II / II.3). The measurement register is operationalized in Part II / II.23 (Measurement Instrument), which names the readouts (spine adherence γ, $H_T$, Harmonic Contrast, time arrow, μ-class assignment), the gearbox formalism (Lemma II.23.2), the bracket taxonomy (II.23.3) with its Chebyshev-cell reading (Rmk II.23.4), and the L/D signature protocol (II.23.6).

---

<a name="kernel-L1419"></a>

## II.10 Persistent lattice energy state

**Source:** Def 5.1a (v2.7.14); Rmk 9.4a (v2.7.13); Note 9.4b (v2.7.13).  
**v3.0 location:** Part II / II.10.  
**Status:** definitional / empirical / interpretive (per-block).

The instrument carries persistent state on $\mathrm{Div}(N)$: a lattice-indexed nonnegative energy vector that evolves under repeated measurement.

<!-- id: DEF-5.1a-PERSISTENT-STATE | register: definitional | status: definitional | provenance: original | depends: 1.2, 5.1 -->
**Definition 5.1a (Persistent Nonnegative Energy State, corrected).** The state $\pi_t\in\mathbb R_{\ge0}^{|\mathrm{Div}(N)|}$ is a nonnegative vector indexed by divisors. It is an unnormalized energy state; no unit-mass probability claim is made for the following raw-energy updates. For a declared nonnegative channel-energy vector $e(x_t)$ and $0<\eta\le1$,
$$
\pi_t=(1-\eta)\pi_{t-1}+\eta e(x_t).
$$
With a declared diagonal $H=\mathrm{Diag}(\eta_q)$, $0\le\eta_q\le1$, the graded update is
$$
\pi_t=(I-H)\pi_{t-1}+He(x_t).
$$
Both laws preserve nonnegativity, including for zero input, but generally change total mass. They do not define a probability distribution unless a separate normalization and zero-mass policy are declared; arbitrary diagonal $H$ need not preserve mass even if its inputs have unit mass.

**Cesàro and EMA reading (§5.1a, scoped).** For constant input $e$ and fixed $H$, the transient error in the graded update is $(I-H)^t(\pi_0-e)$; channels with $\eta_q=0$ retain their initial value, while channels with $0<\eta_q\le1$ converge to $e_q$. A Cesàro mean of a convergent sequence shares its limit, but finite Cesàro and EMA averages need not agree, and equality is not restricted by a blanket “at stationarity only” rule. The graph Fiedler value at $N=720$ (Part V / V.14, Thm K.3) does not bound these independently chosen rates. A relation to graph diffusion would require an explicit Laplacian-based choice of $H$ and its own derivation.

**Orbit coarsening (§5.1a, scoped).** Let $G\le\mathrm{Aut}(\mathrm{Div}(N))$ be a declared prime-axis permutation group preserving the exponent profile, acting on divisor labels; for each orbit $O$, define $\bar\pi_t(O)=\sum_{q\in O}\pi_t(q)$ and $\bar e_t(O)=\sum_{q\in O}e_t(q)$. These sums are defined for any state. They obey an autonomous graded EMA of the same form on orbits only if $\eta_q$ is constant within each orbit; arbitrary per-channel rates do not close on orbit sums. No per-orbit divergence decomposition is asserted until a divergence $\delta(e,\pi)$ (including its mass convention) is defined. This prime-axis action is distinct from the unit action on residue classes in the harmonic superclass register.

**§5.1a discipline:** $\pi_t\in\mathbb R_{\ge0}^{|\mathrm{Div}(N_t)|}$ is an unnormalized vector indexed by the lattice, not a lattice element or automatically a probability distribution.

<!-- id: RMK-9.4a-WALK-REGIME-TAXONOMY | register: remark | status: empirical | provenance: original | depends: 9.4 -->
**Remark 9.4a (Walk Regime Taxonomy, empirical record with open constructor).** The historical three-regime table below records reported finite walk observations, but the cited Definition 5.1b cumulative-walk and increment constructor is absent from this kernel. Its input domain, mode choice, phase sequence, and increment rule are not specified here, so the table is not a reproducible result from the present definitions and does not yield a theorem or a new walk operation.

| Reported walk regime | Historical $\alpha_{\mathrm{Tilt}}$ range | Reported geometry |
|---|---|---|
| Helix | $\alpha_{\mathrm{Tilt}}<0$ | Contracting; early terms prominent |
| Circle | $\alpha_{\mathrm{Tilt}}\approx0$ | Closed or nearly closed rosette |
| Spiral | $\alpha_{\mathrm{Tilt}}>0$ | Expanding; later terms prominent |

*Status: empirical, constructor gap open.* These are descriptive labels for the historical observations only. The original caveat remains: any regime depends jointly on spin and mode $(k_1,k_2)$ as well as tilt. At zero spin a phasor sequence with zero phase arguments is collinear regardless of tilt; cancellations can produce closed finite shapes at nearby positive or negative values. These statements do not define the absent increment sequence.

The comparison with hyperbolic, elliptic, and parabolic classes of nonidentity orientation-preserving isometries of the Poincaré half-plane is interpretive and open (Part VII / VII.7, Open Problem 25). It does not identify the reported walk regimes with those isometry classes.

*$\alpha_{\mathrm{Tilt}}$ denotes the historical walk-step weight exponent $w_k=k^{\alpha_{\mathrm{Tilt}}}$, where that walk is eventually defined. It is distinct from Definition 5.1's $\alpha_{\mathrm{ch}}$ on $\varphi(q)$ and the rosette amplitude exponent. No conversion or equality is asserted.*

<!-- id: NOTE-9.4b-FAREY-BOUNDARY | register: interpretive | status: interpretive | provenance: original | depends: 9.4, 9.4a -->
**Interpretive Note 9.4b (Farey Boundary Hypothesis, corrected boundary).** The Farey-spine, Ford-circle, and Poincaré comparisons elsewhere in the kernel remain in their own stated registers. The cited Remark 5.4b Dirichlet-weighting identification is absent from this kernel, and no active cumulative-walk constructor or mapping from $\alpha_{\mathrm{Tilt}}$ to channel tilt is supplied. Accordingly, no convergence or boundary-motion theorem is inferred from the historical walk weights $k^{\alpha_{\mathrm{Tilt}}}$.

For the **untwisted infinite** series $\sum_{k\ge1}k^{\alpha_{\mathrm{Tilt}}}=\zeta(-\alpha_{\mathrm{Tilt}})$, absolute convergence requires $\alpha_{\mathrm{Tilt}}<-1$; $\alpha_{\mathrm{Tilt}}=-1$ is the harmonic boundary. A fixed nontrivial phase twist $\sum_{k\ge1}k^{\alpha_{\mathrm{Tilt}}}e^{ik\theta}$ can converge conditionally for $-1\le\alpha_{\mathrm{Tilt}}<0$ when $\theta\notin2\pi\mathbb Z$ by Dirichlet's test. These are facts about specified series, not about an unspecified walk. Every finite walk sum, once its increments are defined, is finite regardless of tilt. Thus $\alpha_{\mathrm{Tilt}}=0$ is not a universal zeta convergence threshold.

**Open hypothesis.** A particular, explicitly constructed finite walk with negative $\alpha_{\mathrm{Tilt}}$ may exhibit a Farey-boundary or rational-closure tendency. That geometric claim remains interpretive; no implication $\alpha_{\mathrm{Tilt}}<0\Rightarrow$ boundary descent is asserted. A future test must first define the increment sequence, the channel measurement, normalization, and the boundary metric. Suggested diagnostics remain low-denominator energy concentration, throat localization, divergence between separately defined single-evaluation and walk-derived energies, and complement diagnostics $(\mathrm{ce}_z,\beta)$, all relative to declared controls and null ensembles. A result showing only visual contraction without corresponding measured channel change would weaken the hypothesis.

This note does not claim a theorem. It proposes a geometric interpretation and states how it should be tested.

---

<a name="kernel-L1470"></a>

## II.11 Variational completion

**Source:** §5.6 (v2.7.14).  
**v3.0 location:** Part II / II.11.  
**Status:** proposed (v2.7.14 text; conditional wording added in the successor draft).

<!-- id: SEC-5.6-VARIATIONAL-COMPLETION | register: definitional | status: proposed | provenance: original | depends: 5.1 -->
**§5.6 Variational Completion of the Walk Instrument (v2.7.14 text, edited).** The walk instrument (Part II / II.10) is proposed to admit a variational completion: a Lagrangian formalism on the divisor lattice from which the persistent-state update law would be recoverable as the Euler-Lagrange equation. The proposed action
$$
S_N[\pi] \;=\; \sum_t \mathcal{L}(\pi_t, \pi_{t+1}, x_t)
$$
where $\mathcal{L}$ is intended to couple the state vector to the channel-energy vector through a divisor-graded potential. Neither $\mathcal{L}$ nor the potential is given in this kernel. It is proposed, not shown, that for a suitable choice of potential the unconstrained variational extremals carry a conserved divisor-graded momentum.

*Status: proposed.* The formal derivation of the Euler–Lagrange equation from a stated Lagrangian, and the verification that the persistent-state update law is its extremal, is not complete in v2.7.14 and remains the sole *proposed* item in the kernel. See Part VII / VII.7 for the explicit open scope.

---

<a name="kernel-L1487"></a>

## II.12 Gauge structure

**Source:** §7 (v2.7.14).  
**v3.0 location:** Part II / II.12.  
**Status:** per §7 block-level (interpretive / structural).

<!-- id: SEC-7-GAUGE-STRUCTURE | register: remark | status: interpretive | provenance: original | depends: 5.1, 5.3 -->
**§7 Gauge Structure (scoped).** At a fixed $N=\prod p_i^{a_i}$, a prime-axis permutation is an automorphism of $\mathrm{Div}(N)$ only among axes with the same exponent-chain length. Such an action permutes divisor labels $q$ and can transport a declared divisor-indexed vector by $(g\cdot v)_q=v_{g^{-1}q}$. Under that label-transport convention, individual vector coordinates are covariant and sums over complete group orbits are invariant by reindexing. This is an indexing statement; a corresponding action on signals, Fourier modes, null ensembles, and prime-sensitive diagnostics has not been specified. In the $720$ instance the exponent profile $(4,2,1)$ admits no nontrivial prime-axis permutation.

**Diagnostic scope.** The kernel does not establish that $\mathrm{ce}_z$, $\beta$, or $p_{\mathrm{null}}$ are invariant under every such action. Each would require its input, calibration, null model, and transformation law to be declared and checked. Raw channel readouts transform under label transport as above; the broader gauge interpretation remains interpretive.

<!-- id: RMK-7.1-WEYL-SCALE-GAUGE-CANDIDATE | register: remark | status: interpretive | provenance: original | depends: 7, IV.1, II.23.2 -->
**Remark 7.1 (Weyl-1918 Scale Gauge as a Candidate Second Gauge Structure, v3.1.10, new, interpretive).** §7 names the kernel's *discrete* gauge structure: the prime-permutation automorphism group of $\mathrm{Div}(N)$, which is trivial on basis primes of $\mathrm{Div}(720)$ and is $S_6$ on $\mathrm{Div}(30030)$ (Lemma I.5.3, Rmk 8.20h.5). This remark records a candidate *continuous* gauge structure on the breathing operating shell, complementary to the permutation gauge.

In Weyl's 1918 gauge theory — originally a proposed unification of electromagnetism with general relativity through local scale-change, later reinterpreted by Weyl 1929 via complex phase — a local scale factor $\lambda(x)$ is treated as a gauge degree of freedom, and the corresponding *gauge potential* is the log derivative
$$
A \;=\; d \log \lambda.
$$
A signal-driven scaling of the Vernier operating shell $n_3(t) = N_{\mathrm{base}} \cdot \lambda(t)$ (with $\lambda(t)$ instrument-declared) carries a Weyl-1918 *scalar scale potential* / log-scale coordinate
$$
G(t) \;=\; \log \lambda(t),
$$
with associated Weyl-1918 *connection one-form*
$$
A \;=\; dG \;=\; d\log \lambda.
$$
The Vernier Conjugate-Pair Lemma (II.23.2) is stated for integer $n_3$ in v3.1.7. The same algebraic proof extends to positive real $n_3(t)$, since the conjugacy step only requires $e^{i s t_1 \pi} = (-1)^{s t_1}$ for integer $s, t_1$, not integrality of $n_3$. In adaptive-shell deployments, $n_3(t)$ is therefore an instrument denominator / operating shell, not necessarily the index of a literal divisor atom. The conjugate-pair structure $z_2 = \bar z_1$ at integer $s$ is preserved under arbitrary gauge choice $\lambda(t)$.

**Coexistence with the permutation gauge.** The permutation gauge of §7 acts on the prime-axis *labels* of $\mathrm{Div}(N)$ at a fixed lens; it is discrete (subgroup of $S_m$). The Weyl scale gauge acts on the *magnitude* of the operating shell across time; it is continuous ($\lambda \in \mathbb{R}_{>0}$). The two gauges are orthogonal: the permutation gauge holds $n_3$ fixed and shuffles axis labels, while the Weyl gauge holds the axis labels fixed and scales $n_3$. Their joint structure (e.g., whether a combined gauge group $S_m \times \mathbb{R}_{>0}$ acts coherently, and what the joint invariants would be) is not worked out in v3.1.x and is reserved for future scope.

**Distinction from the kernel's other $\mathbb{Z}/2$ involutions.** The kernel already names three $\mathbb{Z}/2$ involutions: chirality $\chi$ (its geometric realization is the reflection also used by the signed-completion orientation convention of Part I / I.3; the two involutions are declared distinct), Weyl reflection $w$ (representation-readout level, §G companion-spine), and signed completion (atlas level, Part I / I.3); and one $\mathbb{Z}/2$-like §9.7 operation: winding-only reversal $W$ (Def 9.7o, v3.1.8). All four act on *discrete orientation or sign*. The Weyl-1918 scale gauge of this remark acts on *continuous magnitude*; it is a distinct structural object, not a fifth involution. The historical naming clash (Weyl appears in both "Weyl reflection $w$" and "Weyl-1918 scale gauge") is unavoidable; the two are different constructions from different periods of Weyl's work (the reflection is from finite reflection groups / Lie theory, the scale gauge is from the 1918 unification attempt).

**Status caveats.** This remark records a *modeling choice*, not a theorem. (i) The existence of a Weyl-1918 gauge structure on the breathing operating shell is asserted by the modeling choice $\lambda \mapsto \log \lambda$; it is not derived from prior kernel content. (ii) The specific form of $\lambda(t)$ — including its dependence on signal variance, time, or other external parameters — is instrument-declared and lives at the empirical-instrument register (cf. II.23.7 for the canonical schedule). (iii) Compatibility with the Vernier Conjugate-Pair Lemma is the load-bearing structural anchor for this remark; without II.23.2's algebraic extensibility to real $n_3$, the Weyl-1918 framework would not admit a real-time-varying $n_3(t)$ without breaking the gearbox.

**Provenance.** Origin: a Robin Miller + Gemini exploration of Weyl gauge theory, fall 2025, that produced the Ratioque v2.6 corporate integrity monitor (November 30, 2025) with "Axiom A2 Weyl-Miller Gauge Potential." The v2.6 framing tied the gauge to "depth into outer automorphism space" — that framing is *superseded* by v3.1.9's explicit Out($S_6$) closure (Rmk 8.20h.5, order-2 discrete with three same-size class-pair swaps). The Weyl-1918 structural reading of the formula survives the supersession; this remark records the survival.

---

<a name="kernel-L1525"></a>

## II.13 Helix readout

**Source:** §9 preamble, §9.1, §9.1a, §9.2, §9.3 preamble, Rmk 9.3b (v2.6.2), Rmk 9.3c (v2.7.4), §9.3a + Note 9.3a.1 (v2.7.13), §8.7 general-representation half, §9.4 Stern–Brocot item.  
**v3.0 location:** Part II / II.13.  
**Status:** unconditional / definitional / interpretive (per-block).

The helix readout realizes $\mathrm{Div}(N)$ as a geometric figure in $\mathbb{R}^3$. The reading was authored before the kernel — Robin's 2011 helix drawing, formalized in GeoGebra; the kernel articulates what the construction already contained.

**§9 preamble (preserved).** The Farey spine is the rational skeleton; the helix family is its exponential lift. This is the single sentence to carry forward.

The construction has **three distinct objects** (§9.3a, do not conflate):

1. **Farey spine** $S = \{(0, 0, z) : z \in \mathbb{R}\}$ — rational ordering axis carrying integer markers, Farey ticks, factorial-height markers. Projection target, not a member of the helix family.
2. **Helix family** $\{\Gamma_n\}_{n \geq 1}$ where $H_n(u) = ((1/n)\cos 2\pi u,\, (1/n)\sin 2\pi u,\, u)$. Each $\Gamma_n$ lies on cylinder $C_n$ of radius $1/n$. The member $\Gamma_1$ is the radius-one helix on the unit cylinder $C_1$, which threads the family-register throat plane $z = 1$ (Rmk 9.3i C4); it is disjoint from every $\Gamma_n$ with $n \geq 2$ and from $S$, since the radii $1$, $1/n$ and $0$ differ. Statements that name the range $n \geq 2$, such as Lemma 9.3a, keep it, and the §9.3 Farey helix is read over $2 \leq n \leq N_0$ as before.
3. **Projection relation**: rational $j/n$ ↔ bead $H_n(j/n) = ((1/n)\cos 2\pi j/n,\, (1/n)\sin 2\pi j/n,\, j/n)$, doubly coding $j/n \leftrightarrow e^{2\pi i j/n}$.

**§9.1 The Identification (preserved).** The single-cylinder identification of rational $j/n$ with helix bead $H_n(j/n)$ is the basic geometric move: a rational lives twice — once as a position on the spine ($z = j/n$), once as a phase on a circle (cylinder cross-section). The phase encoding is automatic from the spine position when the cyclic order $n$ is named.

**§9.1a Rational skeleton and exponential lift (preserved, corrected geometry).** Define the cylinder $C_n$ of radius $1/n$ co-axial with the spine. The helix $\Gamma_n = \{H_n(u) : u \in \mathbb{R}\}$ is the full helix on $C_n$, defined over all real $u$; the window $u \in [0, 1)$ (one turn) is its display window, not its domain; its angular projection has period $1$, while $H_n(u+1)=H_n(u)+(0,0,1)$, so the spatial helix does not return to its base. The bead $H_n(j/n)$ sits at angular position $2\pi j/n$ on $C_n$; under projection to the spine, it lands at $z = j/n$. The doubly-coded reading $j/n \leftrightarrow e^{2\pi i j/n}$ is intrinsic to $\Gamma_n$.

**§9.2 Induced and overlaid structures (preserved, scoped).** The spine marks Farey rationals in their usual order; the Stern–Brocot parent/mediant relation is assigned from the rational labels, not inferred from spatial intersections. At marked $j/n$, planar projection of the bead phases gives the $n$-th roots of unity. Apparent crossings in projections need not be intersections of the spatial helices.

<!-- id: LEM-9.2a-FINITE-IDEAL-FRONTIER-LAW | register: proved | status: unconditional | provenance: adapted (classical binary-tree combinatorics; FVLT contribution is seating + instrumentation only) | depends: 9.2, 9.1a | routing: kernel-body LOCKED by Robin 2026-07-14 (ratified amendment to the 2026-07-12 WO-SB/M lock, correcting its kernel-non-contact clause); statement/proofs drafted by Fable, COLD-PASSED by Codex 2026-07-14 (PASS-WITH-PATCHES, both patches applied — see COLDPASS_REQUEST_Lemma_9_2a_frontier_law_2026-07-14.md); LEMMA LOCKED by Robin 2026-07-14 ("lock it"); v3.2.5 release LOCKED by Robin 2026-07-14 -->
**Lemma 9.2a (Finite-Ideal Frontier Law for the Stern–Brocot Tree, v3.2.5).**

Let $T$ be the (infinite) Stern–Brocot tree: the binary tree whose vertices are the interior mediants of the root interval $(0/1,\,1/1)$, root $1/2 = \mathrm{med}(0/1,1/1)$, each vertex the mediant of its two Farey-adjacent flanks and carrying exactly two children (left and right mediants). The endpoints $0/1,\,1/1$ are the bounds of the root interval and are **not** vertices of $T$. A **finite order ideal** $I \subseteq V(T)$ is a finite subset such that, whenever a non-root vertex $v \in I$, $\mathrm{parent}(v) \in I$ (the root $1/2$, whose tree parent is undefined, is exempt from the condition). Write $\partial I = \{\,\text{children of } I \text{ not in } I\,\}$ for its **frontier** (the minimal excluded vertices — an antichain), and $\mathrm{open}(I)$ for the number of **open adjacency edges**: consecutive pairs in the spine order of $I \cup \{0/1,1/1\}$ whose mediant is a frontier vertex, *excluding the two extreme pairs that touch $0/1$ and $1/1$*.

**(i) Frontier law (nonempty $I$).** $\;|\partial I| = |I| + 1.$

**(ii) Open-edge law (nonempty $I$).** $\;\mathrm{open}(I) = |I| - 1,\;$ hence $\;|\partial I| = \mathrm{open}(I) + 2.$

**(iii) Empty-ideal boundary.** For $I = \varnothing$: $\partial\varnothing = \{1/2\}$ (the root, whose parent is the root interval, not a vertex), so (i) holds as $1 = 0 + 1$; $\mathrm{open}(\varnothing) = 0$ and (ii) fails ($0 \neq -1$). Only the frontier law survives the empty boundary.

*Proof of (i) — child-slot count.* Root $T$ at $1/2$; every vertex has exactly two children. Let $I$ be nonempty finite, $|I| = k$. As a down-set containing the root, $I$ is a subtree with $k$ vertices and $k-1$ edges. The child-slots emanating from $I$ number $2k$; of these, $k-1$ land in $I$ (each of the $k-1$ non-root vertices of $I$ is the unique child-image of a vertex of $I$). The remaining $2k - (k-1) = k+1$ land outside $I$; since each vertex has a unique parent these are $k+1$ distinct vertices, precisely $\partial I$. Hence $|\partial I| = k+1$. For $I=\varnothing$, the root $1/2$ is the unique vertex whose parent is not a vertex, so $\partial\varnothing = \{1/2\}$. $\square$

*Proof of (ii) — induction on frontier admission.* Admit frontier vertices one at a time (each admission preserves the down-set / tessellation-convexity). Base $I = \{1/2\}$: the spine list is $0/1,\,1/2,\,1/1$; both edges touch an endpoint and are excluded, so $\mathrm{open} = 0 = |I|-1$. Step: admitting a frontier vertex $v = \mathrm{med}(u,w)$ replaces the consecutive pair $(u,w)$ by $(u,v),(v,w)$. If both flanks are interior, $(u,w)$ was open and is replaced by two open edges: net $+1$. If one flank is an endpoint, that new edge is excluded and only the interior one is open: still net $+1$ (the previously-uncounted endpoint edge is replaced by one uncounted endpoint edge and one open edge). Either way $\mathrm{open}$ rises by $1$ as $|I|$ rises by $1$, so $\mathrm{open}(I) - (|I|-1)$ is invariant at its base value $0$. The "$+2$" is exactly the two extreme frontier vertices, namely the mediants of the leftmost and rightmost endpoint-touching consecutive pairs in the spine order. Those two adjacency edges are excluded from $\mathrm{open}(I)$, while the two frontier vertices remain counted in $\partial I$. $\square$

**Provenance and scope.** `provenance: adapted`. The content is classical finite-binary-tree combinatorics (child count $2k$, subtree edge count $k-1$); the FVLT contribution is the *seating* of the law on the §9.2 Stern–Brocot structure induced by the helix family, and its *instrumentation* by the ideal-windows viewer. **Out of scope here** (bibliography / viewer tier, per the WO-SB/M lock record and its amendment): the ideal-windows and Markov viewers and their on-load batteries; the "second additive-side atlas" interpretation (candidate/interpretive per §9.6 cousinhood discipline); and the implementation-specific `GROW_MAX_DEN` / "children fully represented" rendering guard — in the abstract tree $T$ both children exist automatically, so that guard only certifies that a *finite viewer* has rendered them and is not a hypothesis of this lemma.

**§9.3 Farey Helix preamble (preserved).** The Farey helix is the union of beads of $\Gamma_n$ over $n \leq N_0$ at canonical Farey-tick positions, equipped with the spine as projection target.

<!-- id: RMK-9.3b-PARITY-CYCLIC-LIFT | register: remark | status: unconditional | provenance: original | depends: 9.1a -->
**Remark 9.3b (Parity of Cyclic Lift, v2.6.2, preserved).** The cyclic lift $u \mapsto (cos 2\pi u, \sin 2\pi u, u)$ has angular period $1$ in $u$ but advances by one unit in height, and distinguishes marked positions modulo $1/n$ on $\Gamma_n$. The lift's parity — whether $H_n(j/n)$ and $H_n((j + n/2)/n)$ are antipodal on $C_n$ — depends on the parity of $n$.

For even $n$: $H_n(j/n)$ and $H_n((j + n/2)/n)$ are antipodal in the $(x, y)$ plane (rotated by $\pi$). The pentagon at $n = 5$ has no antipodal pairs; the hexagon at $n = 6$ has three antipodal pairs $\{1/6, 4/6\}$, $\{2/6, 5/6\}$, $\{3/6, 6/6\}$.

This parity distinguishes $n$-even from $n$-odd helix structure at the bead level.

<!-- id: RMK-9.3c-SUBSTRATE-LEVEL-PHI | register: remark | status: unconditional | provenance: original | depends: 9.1a, 9.3 -->
**Remark 9.3c (Substrate-Level $\varphi$ on $\Gamma_5$, v2.7.4, preserved).** In the $(x,y)$ projection of $\Gamma_5$, the second-neighbor / first-neighbor chord ratio is
$$
\frac{|\pi_{xy}H_5(0) - \pi_{xy}H_5(2/5)|}{|\pi_{xy}H_5(0) - \pi_{xy}H_5(1/5)|} \;=\; \frac{\sin(2\pi/5)}{\sin(\pi/5)} \;=\; 2\cos(\pi/5) \;=\; \varphi.
$$
This is the regular pentagon's classical diagonal-to-side ratio (Euclid Book IV) expressed in helix-bead language.

**Substrate-level location.** Fivefold cyclic bead geometry therefore carries $\varphi$ at the substrate level, before any particular readout mechanism is selected. This locates a geometric ancestor common to every downstream appearance of $\varphi$ that arises from 5-fold structure, but it does not identify those mechanisms with one another: the divisor-lattice route (Part V / V.14, Thm K.3 and Rmk K.3d) reads 5-fold structure through path-graph spectra; modular and Rogers–Ramanujan routes read it through level structure, modular equivariance, and complex multiplication; icosahedral routes read it through $A_5$ representation theory. The substrate is shared; the orbit machines that act on it are not.

<a name="kernel-L1582"></a>

### §9.3a Geometric progenitor — three objects, one lemma (with Note 9.3a.1, preserved together)

<!-- id: LEM-9.3a-NO-ACCIDENTAL-INTERSECTIONS | register: proved | status: unconditional | provenance: original | depends: 9.1a, 9.3 -->
<!-- id: LEMMA-9.3h-RESIDENCE-ORDER | register: lemma | status: unconditional (residence order, meet, join, atlas realization — i-iv) + interpretive (register readings — v) | provenance: adapted (classical order fact) over original (residence on the §9.1a progenitor, kernel cross-wiring) | depends: 9.1a, 9.3a, 2.2b.2, 1.2a, II.5d -->
**Lemma 9.3h (Residence Order: the Atlas on the Geometric Progenitor, v3.2.4, new).**

**Definition (residence set).** For $n \geq 1$, the **residence set** of $\Gamma_n$ is the collapse of its bead set to the spine:

$$R(\Gamma_n) \;=\; \mathrm{collapse}\{H_n(j/n) : j \in \mathbb{Z}\} \;=\; \tfrac{1}{n}\mathbb{Z} \;\subset\; \mathbb{R}.$$

Residence is a *collapsed* datum: the curves themselves remain pairwise disjoint in $\mathbb{R}^3$ (Lemma 9.3a, with $\Gamma_1$ as in §9.1a); all order structure below is read through shared spine coordinates, exactly as the 9.3a consequence rule requires.

---

**Statement.**

**(i) Inclusion is divisibility (unconditional).**
$$R(\Gamma_m) \subseteq R(\Gamma_n) \iff m \mid n.$$
*Proof.* If $R(\Gamma_m) \subseteq R(\Gamma_n)$ then $1/m = i/n$ for some integer $i$, so $n = im$ and $m \mid n$. Conversely if $n = m m'$ then $j/m = j m'/n$. $\square$

**(ii) Meet is gcd (unconditional).**
$$R(\Gamma_m) \cap R(\Gamma_n) = R(\Gamma_{\gcd(m,n)}).$$
*Proof.* If $xm \in \mathbb{Z}$ and $xn \in \mathbb{Z}$, then $x(am + bn) \in \mathbb{Z}$ for all integers $a, b$, hence $x\gcd(m,n) \in \mathbb{Z}$ by Bézout. Conversely $\gcd(m,n) \mid m, n$ gives containment both ways. $\square$

Read geometrically: **the heights at which $\Gamma_m$ and $\Gamma_n$ both carry beads are exactly the rationals with denominator dividing $\gcd(m,n)$** — a Vernier coincidence law for gcd on the progenitor, and the geometric parent of Prop 2.2b.2 ($\mathrm{Div}(A) \cap \mathrm{Div}(B) = \mathrm{Div}(\gcd(A,B))$).

**(iii) Join is lcm (unconditional).** The minimal residence set containing $R(\Gamma_m) \cup R(\Gamma_n)$ is $R(\Gamma_{\mathrm{lcm}(m,n)})$; equivalently, the subgroup of $(\mathbb{Q}, +)$ generated by $1/m$ and $1/n$ is $\tfrac{1}{\mathrm{lcm}(m,n)}\mathbb{Z}$.
*Proof.* $(1/N)\mathbb{Z} \supseteq$ both residence sets iff $m \mid N$ and $n \mid N$ iff $\mathrm{lcm}(m,n) \mid N$; minimal such $N$ is the lcm. For the subgroup form: $\mathrm{lcm}/m$ and $\mathrm{lcm}/n$ are coprime, so integer combinations of $1/m, 1/n$ reach $1/\mathrm{lcm}$. $\square$

This is Rmk 1.2a's minimal-containing-lattice principle in the height register.

**(iv) Atlas realization (unconditional).** Define the **residence order** on the family: $\Gamma_m \preccurlyeq_R \Gamma_n \iff R(\Gamma_m) \subseteq R(\Gamma_n)$. The map $n \mapsto R(\Gamma_n)$ is an order isomorphism from $(\mathbb{N}_{>0}, \mid)$ onto the residence sets ordered by inclusion, carrying gcd to intersection and lcm to join. Then, for every $N$,

$$\mathrm{Div}(N) \;\cong\; \{\, \Gamma_n : n \mid N \,\}$$

as the principal down-set below $\Gamma_N$ in the residence order $\preccurlyeq_R$; equivalently, $\mathrm{Div}(N) \cong \{\, R(\Gamma_n) : R(\Gamma_n) \subseteq R(\Gamma_N) \,\}$. The order is on residence-read curves, never spatial containment of curves. **The concentric helix family carries the entire atlas $\mathcal{A}_{\mathbb{N}}$ as an order structure**, read through residence. The v3.2.0 contract made $\mathcal{A}_{\mathbb{N}}$ the substrate; this clause seats the substrate on the geometric progenitor itself.

**(v) Register readings (interpretive).**
- *Farey-tick corollary:* the tick set of $F_k$ resides inside $R(\Gamma_{\mathrm{lcm}(1,\ldots,k)})$, canonically hosted at the factorial rung $R(\Gamma_{k!})$ — the residence-order face of Rmk II.5d clause (i).
- *Phase rigidity:* since every $H_n(u)$ shares the parameter $u$, the family renders the single universal character $x \mapsto e^{2\pi i x}$ at radii $1/n$; orders differ only in bead residence. The double coding $j/n \leftrightarrow e^{2\pi i j/n}$ is thus family-wide: the phase at height $x$ is $e^{2\pi i x}$ on every cylinder, and residence selects which heights are *marked*.
- *Two realizations, two registers:* the §9.7 multi-prime embedding realizes one atom $\mathrm{Div}(N)$ at a time as *position* (translated cylinders, chords, strain); the present lemma realizes the whole atlas order at once as *residence*. Position and residence are distinct registers over the same substrate and must not be conflated.

---

**Classicality note (cf. Rmk 5.7a precedent).**

The abstract content of (i)–(iv) is classical: the sets $\tfrac{1}{n}\mathbb{Z}$ are the preimages of the finite cyclic subgroups of $\mathbb{Q}/\mathbb{Z}$, and the lattice of finite cyclic subgroups of $\mathbb{Q}/\mathbb{Z}$ is textbook-isomorphic to $(\mathbb{N}_{>0}, \mid)$ with meet/join = gcd/lcm. `provenance: adapted`. The FVLT contribution is threefold: the *residence* seating on the §9.1a construction (bead sets of the physical helix family, compatible with Lemma 9.3a's disjointness), the identification of the atlas $\mathcal{A}_{\mathbb{N}}$ as already-resident on the progenitor, and the cross-wiring (Prop 2.2b.2 as meet clause, Rmk 1.2a as join clause, Rmk II.5d as Farey corollary).

---

**Guards.**

**G-disjoint.** The order lives on collapsed residence sets, never on curve intersection. $\Gamma_m \cap \Gamma_n = \emptyset$ stands (Lemma 9.3a, with $\Gamma_1$ as in §9.1a); no spatial-containment claim is made or implied.

**G-lift.** The family-of-lifts doctrine is unchanged: no canonical lift is selected. The isomorphism orders the *totality*; it does not privilege a member.

**G-position.** No claim that residence order reproduces §9.7 position data (embedding coordinates, apex defect, strain). Residence is coarser by design: it forgets radius, phase anchor, and multiplicity geometry, retaining only the divisibility skeleton.

---

<!-- id: RMK-9.3h-A-TWIST-STRATUM | register: remark | status: definitional (viewer-implemented construction; gearbox correspondence open) | provenance: original | depends: 9.1a, 9.3h -->
**Remark 9.3h·A (Twist parameter: the $\Gamma_{n,k}$ stratum, v3.2.4, new).**

For positive integers $n,k$, the viewer `farey_helix_family_super_.html` implements a **twist count** $k$: bead $j$ at height $j/(kn)$ with phase $2\pi j/n$. Equivalently, the bead at rational $x = j/(kn)$ carries phase $e^{2\pi i k x}$ — the $k$-th character of the circle in place of the fundamental one — and the bead-to-phase map realizes the quotient homomorphism $\mathbb{Z}/kn \twoheadrightarrow \mathbb{Z}/n$ ($kn$ beads per unit height, $n$ angular positions). The §9.1a family as written is the $k = 1$ stratum. The twist axis extends the construction from fundamental characters to the character group, giving inter-order quotient maps geometric residence.

**Open correspondence (do not assert):** whether the twist parameter is the geometric face of the Vernier gearbox parameters (II.23.2, $k_j = n_3 t_1 \pm t_2$) requires verification before any claim. Staged as a question, not a result.

**Notation guard (required, per audit 2026-07-05):** the twisted stratum carries its own index — $\Gamma_{n,k}$ (equivalently $H_{n,k}$), never bare $\Gamma_n$. Its residence set is $R(\Gamma_{n,k}) = \tfrac{1}{kn}\mathbb{Z}$: twist changes residence density, and Lemma 9.3h is the $k = 1$ residence order. Reusing $\Gamma_n$ unindexed would silently mutate the lemma. Seat: definitional/viewer-construction note near §9.1a or immediately after Lemma 9.3h — not inside it.

---

<!-- id: RMK-9.3i-RECIPROCAL-RESIDENCE | register: remark | status: unconditional (C1-C3, C4 reduced-bead transpose, C6) + interpretive (C4 display/throat readings, C5 star-polygon) | provenance: adapted (cyclic-subgroup lattice of ℚ) over original (reciprocal-tower residence on the progenitor) | depends: 9.3h, II.5c, 9.3c -->
**Remark 9.3i (Reciprocal residence: the exponent completion on the progenitor, v3.2.4, new).**

**Origin:** Robin's observation on the passed lemma — *"this is just 1/n … there are also n/1."* The lemma's residence sets $(1/n)\mathbb{Z}$ are the **cyclic** subgroups of $\mathbb{Q}$ *containing* $\mathbb{Z}$ (upper tower). The sets $n\mathbb{Z}$ — sparse sub-spines marking every $n$-th integer — are residence sets *inside* $\mathbb{Z}$ (lower tower), with inclusion reversed: $m\mathbb{Z} \subseteq n\mathbb{Z} \iff n \mid m$.

**(C1) General residence (unconditional).** For $q \in \mathbb{Q}^+$, set $R(q) = q\mathbb{Z} \subset \mathbb{Q}$. Every infinite cyclic subgroup of $\mathbb{Q}$ is $q\mathbb{Z}$ for a unique $q \in \mathbb{Q}^+$. The lemma's $R(\Gamma_n)$ is $R(1/n)$; the lower tower is $R(n)$.

**(C2) Inclusion is reverse ℚ⁺-divisibility (unconditional).** $q\mathbb{Z} \subseteq r\mathbb{Z} \iff q/r \in \mathbb{Z} \iff e_p(q) \geq e_p(r)$ for all $p$. The map $q \mapsto q\mathbb{Z}$ is an order anti-isomorphism from the exponent completion $\mathbb{Q}^+ \cong \bigoplus_p \mathbb{Z}$ (Rmk II.5c) onto the cyclic subgroups of $\mathbb{Q}$. Meets and joins: $q\mathbb{Z} \cap r\mathbb{Z} = \mathrm{lcm}_{\mathbb{Q}^+}(q,r)\mathbb{Z}$ (exponent-wise max); $q\mathbb{Z} + r\mathbb{Z} = \gcd_{\mathbb{Q}^+}(q,r)\mathbb{Z}$ (exponent-wise min, via Bézout). Clauses (i)–(iii) of the lemma are the restriction to the upper tower.

**(C3) Reciprocal involution (unconditional).** $q \mapsto 1/q$ is exponent negation (Rmk II.5c) and acts on residence as the order-reversing involution of the cyclic-subgroup lattice fixing the origin $\mathbb{Z} = R(1)$, exchanging the two towers. The v3.2.2 minimal witnesses $2/3, 3/2$ acquire residence sets $(2/3)\mathbb{Z} \leftrightarrow (3/2)\mathbb{Z}$ — the first off-tower pair. Geometric form of the v3.2.2 keeper: *the unit was not destroyed; it was revealed as the fixed origin* — here literally the spine's integer lattice, the fixed point of the involution around which the towers reflect.

**(C4) Transpose involution and the throat's geometric location. The reduced-bead transpose is **unconditional**; the display/throat-location reading is **interpretive**. Robin origin — "the helix here is just one side; it can wind from the opposite side starting at 1/1 or −1/1 and going to infinity; this is where the throat is located".** **On reduced beads**, the reciprocal map $x \mapsto 1/x$ acts as the **index transpose**: bead $j$ of $\Gamma_n \mapsto$ bead $n$ of $\Gamma_j$ (height $j/n \mapsto n/j$, cylinder $1/n \mapsto 1/j$, phase $\zeta_n^{\,j} \mapsto \zeta_j^{\,n}$; reducedness is preserved since $\gcd(j,n) = 1$ is symmetric). **Reduced/unreduced guard (per audit):** for non-coprime pairs the winding entries $n/j$ (e.g. $4/2 = 2/1$) are an *unreduced bead-family display path*; the canonical residence denominator is obtained only after reducing $n/j$. The transpose rule is stated on reduced beads only; the viewer's full-$j$ threads are display, not canonical residence. The fixed rational is $1/1$, with $-1/1$ as its mirror on the I.3 signed sheet (G-signed: orientation register, not touched here). **Throat register declaration (per audit — never say "the throat" bare):** *in the family register, the throat is the unit-height plane* $z = 1$, threaded by every helix at phase $0$; *in the log-mirror register, the throat is the unit point* $1/1$, the tip/waist fixed by $x \leftrightarrow 1/x$. Consequences: the construction below the unit and the construction above the unit are one bead family, transpose-paired; the reciprocal winding of order $n$ starts at the throat and threads *down the cylinder family* — $n/(n{-}1)$ on $\Gamma_{n-1}$, $n/(n{-}2)$ on $\Gamma_{n-2}$, … — while rising, landing on the radius-one $\Gamma_1$ at $n/1$ (or on the spine only in a collapsed display) (the multiples ray of C1–C3); the v3.2.2 minimal witnesses appear as $2/3$ on $\Gamma_3 \leftrightarrow 3/2$ on $\Gamma_2$, the first interior transpose pair straddling the throat. Viewer realization: `farey_helix_family_super_.html` "Reciprocal winding (throat at 1/1)" toggle (2026-07-05). **Display registers (two, keep separate):** the *family register* places every rational on its denominator cylinder (radius $1/\mathrm{den}$; above-unit reduced nonintegers (denominator at least $2$) stay within radius $1/2$, while integers occupy the radius-one $\Gamma_1$, collapsing toward the spine); the *value register* places the bead of value $x$ at radius $x$ — the reciprocal side then lies on the cone $r = z$ carrying the universal character angle $2\pi x$, integers land on the $+X$ axis at $(n, 0, n)$, and the unit fractions $1/n$ already lie on the same cone below the throat (radius $1/n$ = height). One cone carries the whole exchange: unit fractions descend into the apex at $0$, reciprocals flare toward infinity, and the waist is the circle $r = 1, z = 1$ where the cone crosses the unit cylinder $C_1$ — the §9.1a $n = 1$ helix, previously "labeling convention only," acquiring a structural job as the throat cylinder (Robin's correction, 2026-07-05: "it moves to the center but not outward" — the family-register rendering was replaced by the value-register rendering for the reciprocal side). **Final display (Robin's selection, after comparison with the "where it sits in the cone" instrument — "I don't think the cone works that way"): the log-mirror register.** Value $x$ at height $1 + \ln x$, radius $|\ln x|$: the reciprocal map is an *exact reflection* through the unit tip $(0,0,1)$; pairs $x, 1/x$ share radius and mirror in height; the exchange is a tip-to-tip double cone whose waist is the single point $1/1$, matching the cone instrument's convention (unit at tip; reciprocal cone through the zero — the lower sheet passes through height $0$ toward value $0$ at $-\infty$). The value-register cone $r = z$ was rejected because it places the throat as a circle at height 1 rather than as the unit point, and cannot render reciprocal as reflection. Three display registers now on record: family (denominator cylinder), value (cone $r=z$), log-mirror (double cone, reciprocal = reflection); the log-mirror is the exponent-completion-native one (reciprocal $=$ negation $=$ reflection).

**(C5) Star-polygon reading (interpretive).** For reduced $a/b$, the residence $R(a/b) = (a/b)\mathbb{Z}$ read against $\Gamma_b$ is the stride-$a$ subsample of its beads: consecutive residence heights differ by $a/b$, consecutive phases by $\zeta_b^{\,a} = \zeta_b^{\,a \bmod b}$ — **the stride is read modulo $b$** (per audit; this matters for fractions above $1$, where $a > b$). Since $\gcd(a,b) = 1$ the phase orbit is all of $\mu_b$. The chord traversal is the star polygon $\{b/a\}$ with $a$ read modulo $b$, traced helically. Rmk 9.3c's substrate-level $\varphi$ — the second-neighbor/first-neighbor chord ratio on $\Gamma_5$ — is the $\{5/2\}$ pentagram instance of this general stride construction.

**Guards.** *G-signed (per Rmk II.5c):* this signs the residence axis (exponent range), not orientation/chirality; no contact with the kernel I.3 signed completion $\mathcal{A}_{\mathbb{Z}}^{\times}$. *G-cyclic:* scope is cyclic subgroups only; non-cyclic subgroups of $\mathbb{Q}$ (e.g. $\mathbb{Z}[1/2]$, the Steinitz/supernatural range) are out of scope — flag only, no OP opened. *G-lemma:* the passed Lemma 9.3h is not modified; this companion extends it through the origin and is auditable independently.

**(C6) Contact-locus identity chain (definitional; origin — Robin: "it does remind me a bit of the supercharacter viewer").** For each $n$, three registers name the same set. The residence set $n\mathbb{Z}$ (C1/C3; the viewer's multiples marks) restricted to positive integers equals the integer locus of ALG-1's divisor gate at $N = n$ ($\mathrm{Im}(z_1) = 0$ at integer spin $s \iff n \mid s$) and equals the signed-maximum set of the Ramanujan/supercharacter channel $c_n$ ($c_n(s) = \varphi(n) \iff n \mid s$; all other values are strictly smaller as signed quantities). Divisor contact rendered three ways: **residence** (geometric marks on the spine), **gate** (phasor readout), **peak** (harmonic channel). This is the residence-register face of Rmk 1.5c's same-divisor-two-readouts pairing and a third instance of II.23.8's four-readouts-of-one-winding discipline: position says where the channel lives, the supercharacter says what it measures, residence says when it fires.

<!-- id: RMK-9.3j-LOGMIRROR-PHASE-RIGIDITY | register: remark | status: interpretive (display-register reading; unconditional content underneath is 9.3i C1-C3) | provenance: original (dual of 9.3h(v) on the log-mirror register) | depends: 9.1a, 9.3h, 9.3i, II.5e | locked: Robin 2026-07-06 (item); v3.2.5 release LOCKED by Robin 2026-07-14 -->
**Remark 9.3j (Log-mirror phase rigidity — the dual of 9.3h(v), v3.2.5).**

Lemma 9.3h(v) reads phase rigidity in the *family register*: the family renders the single universal character $x \mapsto e^{2\pi i x}$ at radii $1/n$, and residence selects which heights are marked. The *log-mirror register* (Rmk 9.3i C4; II.5e D1, $L(x)=\ln x$) renders the *same* universal character $x \mapsto e^{2\pi i x}$ at radius $|L(x)|$ and height $1 + L(x)$: one curve, residence selecting the marks.

The two are the two faces of the §9.1a lift/collapse duality:

- The **family lift** unfolds *cyclic identity* — "which $\mathbb{Z}/n$ is this rational a phase of?" — a question with no canonical answer, hence a **family** of curves at radii $1/n$ (the "no canonical lift" doctrine of §9.1a).
- The **log-mirror** is a **lift of the collapse**: it takes each bead, collapses it to its spine value $x$, and re-lifts by the Archimedean grade — "how large is this rational?" — a question with exactly **one** answer, hence **one** curve. Bead position factors through the spine value alone: $\;\mathbf{F}(x) = \big(|L(x)|\cos 2\pi x,\; |L(x)|\sin 2\pi x,\; 1 + L(x)\big)$, a function of $x$, not of $n$.

**Consequence.** Every bead of every reciprocal-winding thread ($x \in \mathbb{Q}^+$; the map is defined only for positive values, $0$ and the signed sheet excluded), all orders, lies on the single curve $\mathbf{F}$. Any positive value realized on more than one (order, thread) has all its realizations coincide at the one point $\mathbf{F}(x)$; the realization count is window-dependent, the collapse point is not. The two radius laws are orthogonal — family radius $1/n$ (cyclic order) vs log-mirror radius $|L(x)|$ (Archimedean magnitude) — carried on the *same* phase $2\pi x$; arithmetic relations in both registers are read through the shared spine collapse, per the §9.1a consequence rule. *The family lift asks which cyclic group; the log-mirror lift asks how large. Same beads, same phase, two orthogonal radius laws — the two sides of one collapse.*

**Domain / reflection guard.** The log-mirror register is defined on positive values $x \in \mathbb{Q}^+$; $0$ and the signed sheet are outside this map. The reciprocal symmetry is the **log-profile** symmetry: $x \leftrightarrow 1/x$ preserves radius $|\ln x|$ and reflects height $1+\ln x$ across the unit level $z=1$. It is **not** in general a full point-reflection through the unit tip $(0,0,1)$ in $\mathbb{R}^3$, because the retained phase runs from $2\pi x$ to $2\pi/x$. Full 3D point-reflection holds at the fixed throat $x=1$ trivially ($\mathbf{F}(1)=(0,0,1)$ is the tip itself, zero radius); for $x\neq1$ it holds **iff** $x - 1/x \equiv \tfrac12 \pmod 1$. The invariant asserted here is **value-collapse**, not 3D reflection.

**Bridge to Rmk 9.3i(C4).** This clarifies the Rmk 9.3i(C4) "exact reflection through the unit tip" wording: the exact reflection is the log-profile symmetry — shared radius and mirrored height — not generally full 3D point-reflection once the retained phase $2\pi x$ is included, except at the fixed throat $x=1$ and the non-throat solutions $x - 1/x \equiv \tfrac12 \pmod 1$.

**Verification.** Companion scripts, per-file SHA-256: `verify_logmirror_collapse.py` `7ad96353086417c46405758b565c5c285d7727d68d04e6bf714e357d43bb13a2` (value-collapse, max deviation $0.0$ over 420 beads; orthogonal radius laws; Farey-tick corollary); `verify_reflection_guard.py` `2c4adc9282caf089973c8be1e226b96d48498a7118f3b2df0a45e45ff8747819` (log-profile reflection all $x>0$; throat-aware exact rational predicate); `check_1_6_witness.py` `134b50ee7fe20a9aae225a9a049290696a684a723ed075a62f47c1bc60bbd8b5` (window-dependence of the $1/6$ realization count). Viewer of record `farey_helix_family_super_.html` `30036119f14301335fe9e0aa1e020375aa6792f6dc35a9b5204831662c01cf0d`. Item locked Robin 2026-07-06; full provenance `fableous/locked/rmk_9_3j_LOCKED_kernel_insert.md`.

---

**Lemma 9.3a (No Accidental Spatial Intersections, preserved, unconditional).** For distinct $m, n \geq 2$, $\Gamma_m \cap \Gamma_n = \emptyset$; for all $n \geq 2$, $\Gamma_n \cap S = \emptyset$. Cylinders are disjoint; helices share no points in $\mathbb{R}^3$.

**Consequence.** Apparent crossings in 2D views are projection artifacts. Spine projections are intentional readout. Arithmetic relations are read through shared spine coordinates, Farey ordering, and phase identification — never through curve intersection.

<!-- id: NOTE-9.3a.1-CANONICAL-VS-TRANSLATED | register: note | status: structural | provenance: original | depends: 9.3a, 9.7 -->
**Note 9.3a.1 (Canonical concentric form vs multi-prime translated form, v2.7.13, preserved).** Lemma 9.3a applies to the canonical concentric-cylinder form of §9.1a. The multi-prime divisor-lattice embedding of Part II / II.14 translates each cylinder so that the unit lands on the spine; cylinders in that form share the spine-contact locus by construction and are not pairwise disjoint. The two forms are structurally complementary, not in conflict. *(Per Robin's verdict, the lemma and note remain together: the note is the scope boundary on the lemma's geometric regime.)*

**§8.7 Spinor–Tensor Decomposition of the Divisor Lattice (general representation half, preserved).** The Möbius function $\mu$ and the additive function $\Omega$ together decompose the divisor lattice into sectors with distinct algebraic character. The squarefree sublattice carries the full Möbius weight; the non-squarefree sublattice is Möbius-silent. This decomposition has the structure of a spinor–tensor grading.

<!-- id: DEF-8.35-SPINOR-AND-TENSOR-SECTORS | register: definitional | status: unconditional | provenance: adapted | depends: 8.17 -->
**Definition 8.35 (Spinor and Tensor Sectors, preserved).** The divisor lattice $\mathrm{Div}(N_0)$ decomposes as:

- *Spinor sector*: $\mathcal{S}(N_0) = \{q \in \mathrm{Div}(N_0) : \mu(q) \neq 0\}$ — squarefree divisors, carrying nonzero Möbius weight.
- *Tensor sector*: $\mathcal{T}(N_0) = \{q \in \mathrm{Div}(N_0) : \mu(q) = 0\}$ — non-squarefree divisors, containing at least one repeated prime factor.

**Proposition 8.36 (Möbius Chirality, preserved, unconditional).** The Möbius function grades the spinor sector into two chiralities: $\mu(q) = +1$ (even $\Omega$, even chirality) and $\mu(q) = -1$ (odd $\Omega$, odd chirality).

**Proposition 8.37 (Tensor Rank, preserved, unconditional).** $\Omega(q)$ stratifies $\mathrm{Div}(N_0)$ by tensor rank: scalar ($\Omega = 0$), vector ($\Omega = 1$), rank-$\Omega$ tensor for higher values, volume form at $\Omega = \Omega_{\max}$. Covering edges $q \to pq$ correspond to index-raising; descent corresponds to contraction.

The 720-specific instantiation of these structures — Propositions 8.38 (Bridge as Spinor Isomorphism), 8.39 (Double Cover via $\omega^{N_0/2} = -1$), and the spinor–tensor architecture at $\mathrm{Div}(720)$ — lives at Part V / V.13.

**§9.4 classical connection — Stern–Brocot tree (preserved):**

| Classical Object | Role in FVLT |
|---|---|
| **Stern–Brocot tree** | Binary tree of mediants [Ste58, Bro61]. Factorial shells sit at specific depths. |

---

<a name="kernel-L1721"></a>

## II.14 Multi-prime polygonal embedding

**Source:** Def 9.7, Lem 9.7a, Rmk 9.7e (v2.7.13).  
**v3.0 location:** Part II / II.14.  
**Status:** definitional / unconditional / interpretive (per-block).

The multi-prime embedding extends the single-cylinder helix of Part II / II.13 to realize $\mathrm{Div}(N)$ as a geometric lattice for $N$ with multiple prime factors, while keeping the unit anchored on the spine.

<!-- id: DEF-9.7-MULTI-PRIME-EMBEDDING | register: definitional | status: definitional | provenance: original | depends: 9.3, 9.3a -->
**Definition 9.7 (Multi-Prime Divisor-Lattice Embedding, v2.7.13, preserved).** For
$$
N \;=\; \prod_{i=0}^{m-1} p_i^{a_i}
$$
under canonical prime ordering $p_0 < p_1 < \cdots < p_{m-1}$, let
$$
n_i = a_i + 1, \qquad r_i = \frac{1}{n_i}, \qquad \varphi_i = \frac{2\pi i}{m}.
$$
The labeled multi-prime realization places each divisor $d \mid N$, with exponent vector $(e_0, e_1, \ldots, e_{m-1})$, at
$$
\mathbf{P}(d) \;=\; \sum_{i=0}^{m-1} r_i \!\left( \cos\!\left(\tfrac{2\pi e_i}{n_i} + \varphi_i\right) - \cos\varphi_i,\; \sin\!\left(\tfrac{2\pi e_i}{n_i} + \varphi_i\right) - \sin\varphi_i,\; e_i \right) \;\in\; \mathbb{R}^3.
$$
The displayed formula has weighted height $z(\mathbf P(d))=\sum_i e_i/n_i$, while the arithmetic grade is separately $\Omega(d)=\sum_i e_i$; these are different functions. The unit $1$ sits at the origin on the spine. Coordinates are a labeled point-multiset: distinct divisors can occupy the same point (for example, $10$ and $21$ in $\mathrm{Div}(210)$), so the map is not asserted to be an injective embedding into $\mathbb R^3$.

**Properties.** (i) Each prime $i$'s shifted helix passes through the spine at $z = 0$; the cylinder is centered at $(-r_i \cos\varphi_i, -r_i \sin\varphi_i)$ and has radius $r_i$, placing the spatial spine on its boundary as a tangent generator. (ii) Distinct prime cylinders share the spine-contact locus by construction; no pairwise-disjointness claim is made in the translated multi-prime form (cf. Part II / II.13 Note 9.3a.1). (iii) The mono-prime chain $\{1, p_i, p_i^2, \ldots, p_i^{a_i}\}$ traces prime $i$'s shifted helix. (iv) Weighted height $h(d)=\sum_i e_i/n_i$ is the spatial spine coordinate; arithmetic grade $\Omega(d)=\sum_i e_i$ remains a separate lattice label. Cyclic phases are the $(x,y)$ coordinates. The realization may merge distinct labeled vertices.

<!-- id: LEM-9.7a-HASSE-HELIX-CORRESPONDENCE | register: proved | status: unconditional | provenance: original | depends: 9.7 -->
**Lemma 9.7a (Hasse–Helix Correspondence, v2.7.13, corrected scope).** Under the labeled realization of Definition 9.7, a Hasse cover $d\to dp_i$ has the one-step displacement of prime $i$'s shifted helix with all other prime contributions fixed. Its spatial height rises by $1/n_i$; its separate arithmetic grade $\Omega$ rises by $1$. The prime-$i$ chain is the shifted-helix chord chain: relative to the concentric $\Gamma_{n_i}$ chord chain, it is rotated by the seat phase $\varphi_i$ and translated. It is a full spatial chord chain, not a planar regular polygon; its planar projection is a regular $n_i$-gon.

*Proof.* Only $e_i$ changes under the cover. Subtracting the two Definition 9.7 sums gives a rotated prime-$i$ chord with vertical component $r_i=1/n_i$; all other summands cancel. Independently, $\Omega(dp_i)-\Omega(d)=1$. Iterating with all other exponents zero gives the stated rotated and translated mono-prime chain. $\square$

> *The Hasse diagram is not overlaid on the helix family; it is the helix family read as a graph.*

The multi-prime embedding provides $\mathrm{Div}(N)$ as a geometric object; the cyclotomic-order stratification of the single phasor at positive integer spin $s$ provides a *spectral-side* readout of $\mathrm{Div}(s)$; it is a readout of the embedded $\mathrm{Div}(N)$ when $s=N$. For positive integer $s$, each gcd class $\{1\le M\le s : \gcd(s,M)=d\}$ for $d\mid s$ corresponds to a divisor row, with size $\varphi(s/d)$ in this complete residue window matching the cyclotomic-order count at that row. The embedding and ALG-2 read the divisor lattice through two different instruments — geometric and spectral — and the divisor index $d$ is the common labeling. See Algorithm Note ALG-2 (Cyclotomic Stratification of the Single-Phasor Curve at Integer Spin).

The edges of the embedded lattice — divisibility relations $N_1 \mid N_2$ — carry not only existence but ratio. For $N_1 \mid N_2 \mid s$, the angular winding of the continuous-$N$ phasor along $N_1 \to N_2$ at fixed spin $s$ is $\Delta\theta = \pi\ell(r-1)$ with $r = N_2/N_1$ and $\ell = s/N_2$, recovering $r$ as $(\Delta\theta/\pi)/\ell + 1$. Combined with the combinatorial atomicity test on $r$ in $\mathrm{Div}(s)$, this identifies the Hasse cover edges of the embedded lattice. The three readouts now act on the same lattice in parallel: ALG-1 supplies vertices, ALG-2 supplies cyclotomic strata, ALG-3 supplies edge ratios. See Algorithm Note ALG-3 (Continuous-Phasor Winding Recovery of Divisor Lattice Ratios).

<!-- id: RMK-9.7e-ARITHMETIC-CRYSTAL | register: remark | status: interpretive | provenance: original | depends: 9.7, 9.7b, 9.7c, 9.7d -->
**Remark 9.7e (Arithmetic-Crystal Vocabulary, v2.7.13, preserved, interpretive).** The §9.7 embedding renders $\mathrm{Div}(N)$ as a *graded arithmetic crystal*: a finite poset realized in $\mathbb{R}^3$ with weighted height $h=\sum_i e_i/n_i$ as the spatial stacking coordinate and $\Omega$ as a separate arithmetic grade; guaranteed cyclic rotations arise from the stabilizer of the ordered exponent profile under seat shifts (the constant profile has full cyclic symmetry), while any accidental extra symmetry needs a separate check, and apex defect $\delta_{\mathrm{apex}}(N)$ as a strain-like quantity whose squared-displacement form is energy-like. $\|A(N)\|^2$ has the form of a *dimensionless squared strain / energy-like defect*. The mechanical vocabulary is structurally faithful, not a claim of physical elasticity: there are no physical units, no constitutive law, and no stiffness tensor in the kernel object.

| profile | crystal vocabulary | structural meaning |
|---|---|---|
| constant multiplicity, closure | closed crystal | $\widehat{f}(-1) = 0$ via character orthogonality; apex on the spatial spine, with $\Omega$ retained as a separate grade |
| asymmetric multiplicity, $\delta_{\mathrm{apex}} > 0$ | strained crystal | $\widehat{f}(-1) \neq 0$; chord skeleton preserved but apex pulled off-axis |
| $T^3$ projection of strained crystal | crystal shadow | open-$\Omega$ direction collapsed; residual = apex defect under wrong basis |
| weighted-height realization with separately labeled $\Omega$ (Def 9.7) | crystal with rank restored | full strain visible as geometric quantity |

> *The multi-prime embedding renders $\mathrm{Div}(N)$ as a graded arithmetic crystal: constant multiplicity places the apex on the spatial spine, while apex defect measures multiplicity strain.*

**Note on crystallographic restriction (preserved).** For constant multiplicity profiles, the *unlabeled phase skeleton* has $m$-fold rotational symmetry around the spine. (Labeled divisor crystals carry distinct prime tags and are not literally rotation-invariant.) For $m \in \{1, 2, 3, 4, 6\}$ this matches the classical 2D crystallographic symmetries; for $m = 5, 7, \ldots$ the unlabeled skeleton sits in the *quasicrystalline* range. Whether this is coincidental or structural is open and worth flagging as a candidate connection between FVLT divisor lattices and quasicrystal phase structure. *Not a kernel claim; a candidate connection flagged for future work.*

<!-- id: RMK-9.7y-ROTATION-MULTIPLICATIVE-FAMILY | register: remark | status: unconditional (orbit/realization); interpretive (chiral-pair reading) | provenance: original | depends: 9.7, 9.7a, 9.7e, 9.7c.1, I.3(chi), gauge(§7/§II.12) -->


**Remark 9.7y (Rotation Orbit as a Multiplicative Integer Family, v3.1.23, new, unconditional).**
The cyclic group $C_m$ acts on the ordered exponent vector $(a_0, \ldots, a_{m-1})$ by seat
rotation. Re-evaluated against the **fixed** prime seats $p_0 < \cdots < p_{m-1}$, each distinct
orbit member is realized as an integer $\prod_i p_i^{a_{\rho(i)}}$, so the orbit is realized as a
family of $|C_m\text{-orbit}|$ integers sharing one abstract profile (multiset) — and the orbit size
may be a proper divisor of $m$ for a periodic vector, as the example below shows. Under §9.7 a cyclic relabel is
a rigid rotation of the embedded crystal about the $\Omega$-spine (Lemma 9.7a / Def 9.7 $m$-fold
structure); orbit members are the same crystal at $m$ rotational seats, and every rotation-invariant
readout — $\delta_{\mathrm{apex}}$, the magnitude spectrum $\{|\widehat{f}(k)|\}$, the unlabeled
abstract Hasse graph — is constant on the orbit (the prime-labeled axes move).

This is the $C_m \leq S_m$ sub-action of the permutation gauge (§7 / §II.12 acts on prime-axis labels
at a fixed lens), made arithmetic: the gauge orbit is a concrete set of integers, not only a
relabeling. When the reverse is not cyclically equivalent (the necklace is chiral), reversal gives
the chiral partner (handedness flip $\chi$, Part I / I.3); the $C_m$-orbit and its reverse then form
a **chiral pair** of orbits sharing the magnitude spectrum with
$k \leftrightarrow -k$ exchanged (the dihedral-orientation action of the companion lock
`lock_record_2026-06-07_apex-defect-winding-orientation`). An achiral necklace (reverse a rotation of
itself) is its own partner.

**Example.** Doubled-$(4,2,1)$ atom, primes $\{2,3,5,7,11,13\}$, period $3 \Rightarrow$ orbit size $3$:

| exponent vector | $N$ | class |
|---|---|---|
| $(4,2,1,4,2,1)$ | $2{,}719{,}276{,}560$ | A |
| $(1,4,2,1,4,2)$ | $70{,}147{,}227{,}150$ | A |
| $(2,1,4,2,1,4)$ | $115{,}457{,}842{,}500$ | A |
| $(1,2,4,1,2,4)$ | $272{,}150{,}628{,}750$ | B (reverse) |
| $(2,4,1,2,4,1)$ | $15{,}108{,}633{,}540$ | B |
| $(4,1,2,4,1,2)$ | $5{,}356{,}150{,}800$ | B |

All six share profile $(4,4,2,2,1,1)$ and $\delta_{\mathrm{apex}} = 0$ (Cor 9.7c.1).

**Scope (guard).** The orbit is the **cyclic-shift class** only. The full profile multiset
$(4,4,2,2,1,1)$ has $6!/2^3 = 90$ arrangements; the rotation is one orbit among them, not the profile
space.
<!-- id: DEF-9.7o-WINDING-ONLY-REVERSAL | register: definitional | status: definitional | provenance: original | depends: 9.7 -->
**Definition 9.7o (Winding-Only Reversal, v3.1.8, new).** The *winding-only reversal* $W$ of the §9.7 embedding sends each divisor $d \mid N$ to
$$
\mathbf{P}_W(d) \;=\; \sum_{i=0}^{m-1} r_i \!\left( \cos\!\left(-\tfrac{2\pi e_i}{n_i} + \varphi_i\right) - \cos\varphi_i,\; \sin\!\left(-\tfrac{2\pi e_i}{n_i} + \varphi_i\right) - \sin\varphi_i,\; e_i \right) \;\in\; \mathbb{R}^3.
$$
That is, per-prime helical advancement direction flips ($2\pi e_i / n_i \mapsto -2\pi e_i / n_i$) while the azimuthal anchor $\varphi_i = 2\pi i/m$ is held fixed. The weighted spatial height $h=\sum_i e_i/n_i$ and the separate arithmetic grade $\Omega$ are unchanged.

**Distinction from the kernel's three involutions** (Part I / I.3 closing paragraph). $W$ is *not* chirality $\chi$ at the geometric realization level: chirality flips the entire angular argument of the per-prime phasor (Part II / II.6 §4.4 parity), which under the embedding sends both winding and anchor through complex conjugation — geometrically a reflection $(x, y, z) \mapsto (x, -y, z)$ of the embedding coordinates. This reflection is the realization used both by $\chi$ and by the signed-completion orientation convention of Part I / I.3 (negative atoms carry $\theta \mapsto -\theta$); the kernel declares the two involutions distinct and leaves their coupling to post-v3.0 scope (Part I / I.3). $W$ flips only the winding part. It is also not Weyl $w$ (a representation-readout-level operation per §G companion-spine) or signed completion itself (an atlas-level operation per I.3). $W$ is an alternative embedding map, not a $\mathbb{Z}/2$ involution on $\mathcal{A}_\mathbb{Z}^\times$, and it is named here as a probe of §9.7 geometry rather than as a fourth involution alongside the three.

<!-- id: LEM-9.7o-TENSOR-SECTOR-SUPPORT | register: proved | status: unconditional | provenance: original | depends: 9.7, DEF-9.7o-WINDING-ONLY-REVERSAL -->
**Lemma 9.7o (Tensor-Sector Support of Winding-Only Reversal, v3.1.8, new, unconditional).** Let $N = \prod_{i=0}^{m-1} p_i^{a_i}$ with $m \geq 1$. The winding-only reversal $W$ acts as the identity on the §9.7 embedding of $\mathrm{Div}(N)$ if and only if $N$ is squarefree (all $a_i = 1$).

*Proof.* The per-prime helix of prime $p_i$ has $n_i = a_i + 1$ beads at angles $2\pi k / n_i$ for $k \in \{0, 1, \ldots, a_i\}$. Under $W$, the bead at exponent $e_i$ has angle $-2\pi e_i / n_i$ (anchor $\varphi_i$ unchanged across the comparison).

**($\Leftarrow$)** Suppose $N$ is squarefree, so $a_i = 1$ and $n_i = 2$ for every prime. Each per-prime helix has only two beads: $e_i = 0$ at angle $0$ (unchanged under $W$, since $-0 \equiv 0$) and $e_i = 1$ at angle $\pi$ (sent by $W$ to $-\pi \equiv \pi \pmod{2\pi}$). Both beads are bead-wise fixed; summing per-prime contributions, $\mathbf{P}_W(d) = \mathbf{P}(d)$ for every $d \mid N$.

**($\Rightarrow$)** Suppose $N$ is not squarefree, so $a_i \geq 2$ and $n_i \geq 3$ for at least one index $i_0$. On the $i_0$-th helix the bead at $e_{i_0} = 1$ has angle $2\pi / n_{i_0} \in (0, 2\pi/3]$, sent by $W$ to $-2\pi / n_{i_0}$. Since $0 < 4\pi / n_{i_0} \leq 4\pi/3 < 2\pi$, the angles $2\pi / n_{i_0}$ and $-2\pi / n_{i_0}$ are distinct modulo $2\pi$, so the two beads occupy distinct points on the $i_0$-th cylinder. The divisor $d_0 = p_{i_0}$ (exponent vector $e_i = \delta_{i, i_0}$) therefore has $\mathbf{P}_W(d_0) \neq \mathbf{P}(d_0)$. $\square$

**Three equivalent readings of the iff (atom level).** Cf. Part II / II.13 §8.7 spinor–tensor decomposition (Def 8.35, Prop 8.36): $N$ is squarefree iff $\mu(N) \neq 0$ iff the top divisor $N$ lies in the spinor sector. The Lemma states that $W$ is the identity on the whole embedding of $\mathrm{Div}(N)$ exactly when the atom $N$ is squarefree, and moves at least one divisor exactly when $\mu(N) = 0$. This is a statement about the atom $N$, not about the divisor sets of Def 8.35: divisor by divisor, $W$ can move squarefree divisors and fix non-squarefree ones (in $\mathrm{Div}(900)$ it moves $2, 3, 5, 6, 10, 15$ and fixes $1, 30, 900$; in $\mathrm{Div}(4)$ it moves both $2$ and $4$).

> *Winding-only reversal is silent on squarefree (spinor-sector) atoms and active on non-squarefree (tensor-sector) atoms. Where chirality $\chi$ (the §4.4 parity flip at the geometric realization, distinct from signed completion, Part I / I.3) acts on every atom — flipping helices and reflecting cylinder positions together — $W$ acts only where there is internal multiplicity structure to flip.*

**Mechanical reading.** $W$ on the divisor $(e_0, \ldots, e_{m-1})$ has the planar phases that the canonical realization gives a different exponent vector, while retaining the original height: for $e_i \geq 1$, the per-prime bead at $e_i$ goes to the bead at $n_i - e_i$; for $e_i = 0$, the bead stays. At squarefree axes ($n_i = 2$), $n_i - e_i = 1 = e_i$ when $e_i = 1$, so the per-prime permutation is the identity; at non-squarefree axes ($n_i \geq 3$), the per-prime permutation is non-trivial. The Lemma is the lattice-level statement of this per-prime bead-fixing fact.

---

<a name="kernel-L1836"></a>

## II.15 Apex defect and cancellation

**Source:** Def 9.7b, Lem 9.7c, Rmk 9.7d (v2.7.13).  
**v3.0 location:** Part II / II.15.  
**Status:** definitional / unconditional / interpretive (per-block).

<!-- id: DEF-9.7b-APEX-DEFECT | register: definitional | status: definitional | provenance: original | depends: 9.7 -->
**Definition 9.7b (Apex Defect, v2.7.13, preserved).** Let $N$ have exponent-multiplicity profile $f: \mathbb{Z}/m \to \mathbb{C}$ defined by
$$
f(i) = \frac{e^{-2\pi i/n_i} - 1}{n_i}.
$$
Under the canonical prime phasing $\varphi_i = 2\pi i/m$ of Definition 9.7, the apex's complex displacement from the spine in the $(x, y)$ plane is
$$
A(N) \;=\; \sum_{i=0}^{m-1} f(i) \cdot e^{2\pi i \cdot i/m} \;=\; m \cdot \widehat{f}(-1).
$$
The **apex defect** of $N$ is
$$
\delta_{\mathrm{apex}}(N) \;:=\; |A(N)|^2.
$$
Equivalently, $\delta_{\mathrm{apex}}(N)$ is the squared $L^2$-norm of the first phase-weighted Fourier coefficient of the exponent-multiplicity profile, and equivalently the squared distance of $\mathbf{P}(\mathrm{apex}(N))$ from the spine.

> *Apex defect is the Plancherel residual of multiplicity asymmetry under canonical prime phasing.*

> *Register note (see "How to read this document"): phase readouts here are roots-of-unity statements first. A displayed $\delta_{\mathrm{apex}} = 0.000000$ is the decimal shadow of an exact cancellation ($\widehat{f}(-1) = 0$, Lem 9.7c); a near-integer such as $\delta_{\mathrm{apex}}(\mathrm{Sp}_6) = 1.9961\ldots$ is a cyclotomic value, not a decimal identity (Lem 9.7q).*

<!-- id: LEM-9.7c-CANCELLATION-LAW | register: proved | status: unconditional | provenance: original | depends: 9.7b -->
**Lemma 9.7c (Cancellation Law for Apex Defect, v2.7.13, preserved, unconditional).** The apex defect $\delta_{\mathrm{apex}}(N)$ vanishes exactly when $\widehat{f}(-1) = 0$. In particular, for $m\geq2$, $\delta_{\mathrm{apex}}(N) = 0$ for every $N$ whose multiplicity profile is constant ($a_i \equiv k$ for some $k \geq 1$ and all $i \in \{0, \ldots, m-1\}$).

*Proof.* The first claim is immediate from $\delta_{\mathrm{apex}}(N) = |A(N)|^2 = m^2 |\widehat{f}(-1)|^2$. For the second, if $a_i \equiv k$, then $n_i \equiv k+1$ and $f(i) \equiv (e^{-2\pi i/(k+1)} - 1)/(k+1)$ is constant in $i$, call it $c$. Then $A(N) = c \sum_{i=0}^{m-1} e^{2\pi i \cdot i/m} = 0$ by orthogonality of the trivial character with the first nontrivial character on $\mathbb{Z}/m$ for $m \geq 2$. For $m=1$, the first Fourier mode is the trivial mode and constant-profile closure does not follow; for $N=1$, $m=0$ and this Fourier formula is outside its domain. $\square$

**Verified examples (numerical, via the helix-lattice viewer instrument, preserved):**

| $N$ | profile | $m$ | $\delta_{\mathrm{apex}}$ | reading |
|---|---|---|---|---|
| $30 = 2 \cdot 3 \cdot 5$ | $(1,1,1)$ | $3$ | $0.000000$ | constant / squarefree closure |
| $900 = 2^2 \cdot 3^2 \cdot 5^2$ | $(2,2,2)$ | $3$ | $0.000000$ | constant / non-squarefree closure |
| $1001 = 7 \cdot 11 \cdot 13$ | $(1,1,1)$ | $3$ | $0.000000$ | complement-cube closure |
| $30030 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11 \cdot 13$ | $(1,1,1,1,1,1)$ | $6$ | $0.000000$ | squarefree six-prime closure |
| $720 = 2^4 \cdot 3^2 \cdot 5$ | $(4,2,1)$ | $3$ | $0.892582$ | asymmetric residual |
| $2520 = 2^3 \cdot 3^2 \cdot 5 \cdot 7$ | $(3,2,1,1)$ | $4$ | $1.141346$ | asymmetric residual |
| $720720 = 2^4 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13$ | $(4,2,1,1,1,1)$ | $6$ | $1.864204$ | full asymmetric residual |

**Discussion (preserved).** Squarefree $N$ is the canonical $k = 1$ case of constant-multiplicity closure. Other nonconstant profiles may vanish by Fourier cancellation accidents — specific arithmetic combinations of the $n_i$ values producing $\widehat{f}(-1) = 0$ even though $f$ is non-constant — but these are phase-profile coincidences rather than the structural closure family. The constant-profile family is the canonical structural source of closure; non-constant cancellation, when it occurs, requires separate verification.

<!-- id: NOTE-9.7x-UNIT-AS-SHARED-ORIGIN | register: note | status: interpretive | provenance: original | depends: 9.7, 9.7h, 9.7a, 9.7b, 9.7c, II.2, II.8 -->
**Note 9.7x (The Unit as Shared Origin — Absence Given a Position, v3.1.21, new, interpretive).**

The `+1` in $n_i = a_i + 1$ is the identity state made visible. A prime-power fiber $p^a$ does not carry exponent set $\{1, \ldots, a\}$; it carries $\{0, 1, \ldots, a\}$ — $a{+}1$ states — because the prime can be *absent*, and absence is not nothing: it is the unit contribution $p^0 = 1$. The prime-2 fiber of $\mathrm{Div}(720)$ thus projects to a pentagon as the complete exponent cycle of $2^4$, whose closing vertex $e = 0$ is $2^0 = 1$. The product $\tau(N) = \prod_i (a_i + 1)$ then reads as the number of ways each prime can be present, *including not present*.

One object, two readings: the **Hasse reading** is the exponent chain ordered from absence to full multiplicity ($1 \to p \to \cdots \to p^a$); the **helix/phase reading** is the closed root-of-unity fiber $\zeta_{n_i}^{0}, \ldots, \zeta_{n_i}^{a_i}$, where $\zeta_{n_i}^{0} = 1$ is the vertex that closes the polygon.

$\mathrm{Div}(N)$ is a bounded graded lattice suspended between two extremal corners. The **bottom** $\bot$, $e = (0, \ldots, 0)$, $\prod_i p_i^0 = 1$: all fibers absent, the shared origin of every fiber, spine contact guaranteed (Def 9.7 properties). The **apex** $\top$, $e = (a_1, \ldots, a_m)$, $\prod_i p_i^{a_i} = N$: all fibers saturated, where spine contact is *not* guaranteed — return to the spine at its own weighted height for a closed crystal (not to the unit point), displacement (apex defect $\delta_{\mathrm{apex}}$, Def 9.7b / Lemma 9.7c) for a strained one.

*The atlas is built by giving absence a position; the apex records what full presence does with that anchoring — closure or strain.*

The unit is therefore load-bearing in four registers at once: **arithmetic** — the multiplicative identity $1$; **order** — the bottom element $\bot$ of $\mathrm{Div}(N)$; **geometry** — the shared spine anchor where every zero-exponent fiber state coincides; **harmonic** — the trivial supercharacter channel $c_1 \equiv 1$ (Part II / II.2, II.8), the constant/DC baseline the rest of the spectrum is read against. The unit is the one object that is the same thing in every register — which is what an anchor is.

Consequence for the framework: dropping $1$ does not remove a trivial element; it removes the order-bottom, the origin of the exponent cube, the common seat of every fiber, and the spine contact that makes closure definable (closure means the apex returns to the spatial spine occupied by the unit, generally at a different height). The proper/improper-divisor convention, legitimate elsewhere, is ill-fitting for this construction: FVLT begins where every prime is absent and the product is still present as identity.

<!-- id: RMK-9.7d-COMPRESSED-SHADOW | register: remark | status: interpretive | provenance: original | depends: 9.7, 9.7b -->
**Remark 9.7d (Compressed-Shadow Framing, v2.7.13, preserved, interpretive).** A pure-$T^3$ readout of $\mathrm{Div}(N)$ collapses the open $\Omega$-spine into cyclic closure: graded ascent compresses into the same toroidal coordinate as cyclic phase. Under that compression, multiplicity asymmetry remains present in the geometry but loses its hierarchical coordinate. What remains is a residual that cannot be absorbed into cyclic phase.

This residual was visible empirically in the February 2026 market-data viewer as a $12.5\%$ Hasse-residual term in chord-distance MDS over $22$ tickers structured by $\mathrm{Div}(N_0)$. Apex defect is the candidate right-basis diagnostic for this residual — open $\Omega$-spine with shift-and-rotate embedding, Definition 9.7 — where the residual has a name, a sign, and a vanishing condition. The identification with the February 2026 residual remains *diagnostic rather than theorem-level* until the normalization between chord-distance residual and $\delta_{\mathrm{apex}}$ is fixed.

> *$T^3$ residual was not error. It was the compressed shadow of open-$\Omega$ multiplicity imbalance.*

The §9.7 readout decomposes cleanly into three first-class structural components: $T^3$ / cyclic (closure, seam, phase, cross-section); open $\Omega$ spine (hierarchy, rank, Hasse ascent, residual); helix chord skeleton (cover relation as geometry). These three are not independent visualizations of one object; they are the three structural components, simultaneously legible only in the multi-prime embedding of Definition 9.7.

<!-- id: COR-9.7c.1-PERIODIC-CANCELLATION | register: proved | status: unconditional | provenance: original | depends: 9.7b, 9.7c, 9.7e, 9.7p, 9.3a(register) -->


**Corollary 9.7c.1 (Periodic-Profile Cancellation, v3.1.23, new, unconditional).**
Let $N$ have multiplicity profile $a: \mathbb{Z}/m \to \mathbb{Z}_{\geq 1}$ and suppose $a$ is
periodic with a **proper** period $d \mid m$, $d < m$ (i.e. $a_{i+d} = a_i$ for all $i$). Then
$\delta_{\mathrm{apex}}(N) = 0$.

*Proof.* $f(i) = (e^{-2\pi i/n_i}-1)/n_i$ inherits the period $d$, so $\widehat{f}(k) = 0$
unless $(m/d) \mid k$. Since $m \equiv 0$ and hence $m-1 \equiv -1 \pmod{m/d}$ with $m/d \geq 2$,
$(m/d) \nmid (m-1)$, so $\widehat{f}(-1) = 0$; apply Lemma 9.7c. $\square$

The constant-profile case of Lemma 9.7c is the $d = 1$ instance (every nonzero harmonic absent).
This carves the periodic profiles out of Lemma 9.7c's "other nonconstant profiles may vanish by
Fourier cancellation": for a **proper period** the vanishing is **structural**, not a phase-profile
accident — it is the same character-orthogonality on $\mathbb{Z}/m$ that closes the constant crystal.
In the roots-of-unity register (v3.1.18): the $m=6$, $d=3$ case factors as
$A(N) = \big(\sum_{i=0}^{2} f(b_i)\,\omega_6^{\,i}\big)(1 + \omega_6^{3}) = 0$ since $\omega_6^{3} = -1$
— the register note's own example $1 + \omega_6^3 = 0$.

> *A proper period in the multiplicity profile closes the crystal: the apex defect vanishes
> structurally, the constant profile being the period-1 case.*

**Coarseness complement (interpretive).** $\delta_{\mathrm{apex}}$ reads only $\widehat{f}(\pm 1)$
(Def 9.7b); a proper-period-$d$ profile carries its content on harmonics that are multiples of
$m/d$ (for $m=6, d=3$: $k = 2, 4$). The apex scalar is therefore structurally **blind** to a
period-$d$ crystal — a period-doubling blind spot, distinct from the tensor-sector coarseness of
Rmk 9.7p but of a piece with it: the scalar samples one harmonic, and a periodic crystal displaces
its content away from it. The embedded figure (Def 9.7) is not closed in the colloquial sense — it
rotates — but the first-harmonic readout cannot register the turn.

**Canonical example (numerical, helix-lattice viewer).** $N = 2{,}719{,}276{,}560 = 2^4 \cdot 3^2
\cdot 5 \cdot 7^4 \cdot 11^2 \cdot 13$, exponent vector $(4,2,1,4,2,1)$, profile $(4,4,2,2,1,1)$,
$m = 6$, period $d = 3$: $\delta_{\mathrm{apex}} = 0$ (positive/winding/global all $0$), with live
spectrum at $k = 2$ ($1.889531$) and $k = 4$ ($1.200390$).
<!-- id: RMK-9.7p-APEX-DEFECT-COARSENESS | register: remark | status: interpretive | provenance: original | depends: 9.7b, 9.7c, 9.7e, DEF-9.7o-WINDING-ONLY-REVERSAL, 8.7 -->
**Remark 9.7p (Apex-Defect Coarseness Relative to Tensor-Sector Support, v3.1.8, new, interpretive).** The §9.7 closure/strain partition (Rmk 9.7e, Lem 9.7c) is a *geometric* readout of multiplicity structure via $\delta_{\mathrm{apex}}$; the §V.13 §8.7 spinor/tensor decomposition is an *algebraic* readout of the same multiplicity structure via Möbius silence. Together with Lemma 9.7o (Part II / II.14), they form a three-cell structure on $\mathcal{A}_\mathbb{N}$ at $m \geq 2$:

| | Closed ($\delta_{\mathrm{apex}} = 0$) | Strained ($\delta_{\mathrm{apex}} > 0$) |
|---|---|---|
| **Spinor** (squarefree, $\mu \neq 0$) | $\mathrm{Div}(30)$, $\mathrm{Div}(210)$, $\mathrm{Div}(2310)$, $\mathrm{Div}(30030)$, $\mathrm{Div}(1001)$, $\ldots$ | *empty* |
| **Tensor** (non-squarefree, $\mu = 0$) | $\mathrm{Div}(900)$ profile $(2,2,2)$, $\mathrm{Div}(216)$ profile $(3,3)$, $\mathrm{Div}(44100)$ profile $(2,2,2,2)$, $\ldots$ | $\mathrm{Div}(720)$, $\mathrm{Div}(360)$, $\mathrm{Div}(12)$, $\mathrm{Div}(2520)$, $\ldots$ |

The spinor + strained cell is empty by Lem 9.7c: squarefree $\implies$ constant profile $(1, 1, \ldots, 1) \implies \widehat{f}(-1) = 0$ by character orthogonality at $m \geq 2$. The other three cells are populated. The *single-axis* case ($m = 1$, Lem 9.7c outside its scope) is a separate viewer category and not part of this grid.

**Lemma 9.7o resolves the tensor + closed cell that $\delta_{\mathrm{apex}}$ cannot.** $W$ acts non-trivially on every tensor-sector atom (Lem 9.7o), so $W$-action distinguishes spinor + closed from tensor + closed by acting on the latter and not the former. $\delta_{\mathrm{apex}}$, by contrast, agrees on the two cells: both have $\delta_{\mathrm{apex}} = 0$. Stated geometrically: *winding-only reversal is a strictly finer closure-detector than the apex-defect scalar.* The apex-defect scalar samples one Fourier mode of the multiplicity profile; $W$-action probes the full embedding.

**Canonical witness.** $N = 900 = 2^2 \cdot 3^2 \cdot 5^2$, profile $(2, 2, 2)$:
- $\mu(900) = 0$ — tensor sector;
- $\delta_{\mathrm{apex}}(900) = 0$ — closed by Lem 9.7c (constant profile);
- $W$ moves **24 of 27 divisors** — non-identity by Lem 9.7o ($n_i = 3$ for every prime, so each helix has three beads with $W$ swapping $e_i = 1 \leftrightarrow e_i = 2$).

The three fixed divisors are the diagonal constant-exponent divisors with exponent vectors $(0,0,0)$, $(1,1,1)$, and $(2,2,2)$ — divisor values $1$, $30$, $900$. The nonzero fixed cases are not per-prime fixed beads: on each $n_i = 3$ helix, $W$ swaps $e_i = 1 \leftrightarrow e_i = 2$. They are fixed only after summing the three equal-profile prime contributions, by the same rotational cancellation that makes the profile closed (Lem 9.7c).

**Reading.** The kernel's existing geometric readout ($\delta_{\mathrm{apex}}$) and algebraic readout (Möbius) for the multiplicity boundary disagree at one cell. $\delta_{\mathrm{apex}}$ closes the boundary along the closure axis by character-orthogonality cancellation; the cancellation happens algebraically inside the Fourier coefficient and erases the cell's distinguishability at the scalar level. $W$-action sees what the scalar averages away — it reads multiplicity from the per-prime bead-permutation side rather than from the Fourier-sum side. The two readouts are complementary, and Lemma 9.7o makes that complementarity precise.

> *The scalar $\delta_{\mathrm{apex}}$ is a detector, not the operation it samples. Winding-only reversal supplies the geometric operation that is non-trivial exactly on tensor-sector atoms ($\mu(N) = 0$, Lemma 9.7o); the apex defect supplies the closure scalar whose zero set includes the tensor-closed sub-cell.*

<!-- id: RMK-9.7z-CHI-W-COINCIDENCE | register: remark | status: unconditional (κ-palindromic sufficiency; at-most-two states) + open (weighted-height multiset necessity) + interpretive (coupling / closure-crosscut framing) | provenance: original | depends: 9.7, DEF-9.7o-WINDING-ONLY-REVERSAL, 9.7p, 9.7c, 9.7c.1, 9.7y, I.3(chi) -->
**Remark 9.7z (Chirality–Winding Coincidence on the §9.7 Realization, v3.1.24, corrected scope).**

In the §9.7 embedding, the winding-only reversal W (Def 9.7o) and the chirality reflection χ
(Part I / I.3, (x,y,z) ↦ (x,−y,z)) induce the **same unlabeled point-multiset, and the
four orientation states (W,χ) ∈ {±1}² yield at most two embedded point-multisets (possibly one), when
the exponent profile is κ-palindromic**, where κ(s) = (−s) mod m is the azimuth seat-reflection in
the canonical ascending-prime seat order (n_{κ(s)} = n_s for all s).

W ≠ χ as labeled maps (Def 9.7o): χ is full conjugation of the phase plane, W flips winding only,
and they move different node sets. The coincidence is at the **unlabeled point-multiset** level.
Sufficiency: under κ-palindromy the seat-reflection coordinate permutation σ_κ (σ_κ e)_t = e_{κ(t)}
satisfies Z(σ_κ e; W=−1) = conj Z(e; W=+1) and preserves both Ω and the printed weighted height $h=\sum_i e_i/n_i$ because $n_{\kappa(i)}=n_i$, so the W-image equals the χ-image;
hence Wχ is the internal symmetry, and V₄ = ⟨W,χ⟩ acts on the figure through a ℤ/2 quotient with
kernel containing ⟨Wχ⟩; it can be all of V₄ in an achiral one-state case. The former Ω=1 necessity argument does not apply to the literal spatial point-multiset because its printed height is weighted and does not isolate Ω=1. κ-palindromy is a proved sufficient condition here; necessity is an open proof obligation.

**Closure-crosscut (governing axis is κ-palindromy, not closure).** κ-palindromy holds for strained
κ-palindromic profiles (δ_apex > 0) and fails for non-κ-palindromic closed profiles, so the
coincidence is not cell-confined. Its bearing on the closure/strain partition (Rmk 9.7e, Lem 9.7c,
Cor 9.7c.1) is the κ-palindromic ∩ closed slice: there the body may retain a distinguishable handed partner, subject to its actual stabilizer, even though
δ_apex = 0 — **apex closure does not imply achirality**. This sharpens Rmk 9.7p: δ_apex = m²|\widehat f(−1)|²,
and |·|² discards the argument that carries the handedness sign — the same chirality-blindness
Rmk 9.7y records when a chiral pair shares the magnitude spectrum with k ↔ −k exchanged. One
principle: magnitude-spectrum readouts are chirality-blind by construction; the embedded figure
may retain handedness; W and χ act on it according to the profile stabilizer.

**Guards.**
(i) W is a §9.7 embedding probe, not one of the kernel's three ℤ/2 involutions (Def 9.7o closing
    paragraph). This does not advance the deferred χ / w / signed-completion coupling program.
(ii) κ (azimuth reflection s ↦ −s mod m, fixes seat 0) is **not** Rmk 9.7y's necklace reversal
    (s ↦ m−1−s). They agree on constant profiles and differ generally (m=6: κ asks a₁=a₅, a₂=a₄;
    reversal asks a₀=a₅, a₁=a₄, a₂=a₃). Do not conflate.
(iii) κ-palindromy is seat-order-relative (canonical ascending-prime order), not an intrinsic
    prime-label symmetry; it imports no squarefree-automorphism symmetry (Lemma I.5.3 firewall).
(iv) All statements concern the unlabeled embedded point-multiset; divisors keep their prime tags.

**Witnesses.** Constant (2,2,2,2,2,2) = Div(30030²): closed, κ-palindromic, coincidence holds;
fixed locus = reflection plane Im Z = 0 (141 nodes), spine x=y=0 (93 nodes), unit and apex the two
guaranteed anchors. Div(900) profile (2,2,2) is the three-prime instance (Rmk 9.7p witness).
Counter-witnesses (closed, not κ-palindromic, coincidence fails): (4,2,1,4,2,1) [the Cor 9.7c.1
doubled atom], (3,1,2,3,1,2). Padded ambient-seat example (strained, κ-palindromic under the six-seat convention):
(2,1,0,2,0,1), δ_apex = 1. This vector has zero-exponent seats and is not a canonical positive prime-support profile under Definition 9.7; its canonical four-seat image requires separate recomputation.

**Status.** κ-palindromic sufficiency: unconditional by σ_κ with matching polygon orders and weighted heights. Necessity for the literal weighted-height unlabeled point-multiset is open. The four states yield at most two under this sufficiency condition, possibly one; coupling and closure-crosscut framing remain interpretive.
Historical lock: `lock_record_2026-06-09_chi-W-coincidence` (Route A bijection retained for sufficiency; Route B necessity does not establish the active weighted-height point-multiset converse).

**Test boundary.** A κ-palindromic profile with W-image ≠ χ-image would refute the stated sufficient condition. A non-κ-palindromic profile with equality would refute the stronger historical iff, now open; the Ω=1 spatial injectivity step is not used in the active claim.


<!-- id: LEM-9.7q-CYCLOTOMIC-BOUND | register: proved | status: unconditional | provenance: original | depends: 9.7b -->
**Lemma 9.7q (Cyclotomic Field-of-Definition Bound for Apex Defect, v3.1.16, new, unconditional).** For any §9.7 atom $N = \prod_{i=0}^{m-1} p_i^{a_i}$ with exponent profile $(a_0, \ldots, a_{m-1})$ and polygon orders $n_k = a_k + 1$, the apex defect $\delta_{\mathrm{apex}}(N) = |A(N)|^2$ from Def 9.7b satisfies

$$\delta_{\mathrm{apex}}(N) \;\in\; \mathbb{Q}(\zeta_L) \cap \mathbb{R}, \qquad L = \mathrm{lcm}(m,\, n_0,\, n_1,\, \ldots,\, n_{m-1}).$$

$L$ is the **ambient conductor bound** for $\delta_{\mathrm{apex}}(N)$, not necessarily its minimal cyclotomic conductor; the actual conductor of $\delta_{\mathrm{apex}}(N)$ may be a proper divisor of $L$.

*Proof.* $\omega = e^{2\pi i/m} \in \mathbb{Q}(\zeta_m)$. Each $f(k) = (e^{-2\pi i/n_k} - 1)/n_k \in \mathbb{Q}(\zeta_{n_k})$. Both are contained in $\mathbb{Q}(\zeta_L)$, hence $A(N) = \sum_k f(k) \omega^k \in \mathbb{Q}(\zeta_L)$. Complex conjugation acts on $\mathbb{Q}(\zeta_L)$ as $\zeta_L \mapsto \zeta_L^{-1}$, so $\bar{A}(N) \in \mathbb{Q}(\zeta_L)$, and $\delta_{\mathrm{apex}}(N) = A(N) \cdot \bar{A}(N) \in \mathbb{Q}(\zeta_L)$. Real-valuedness then descends $\delta_{\mathrm{apex}}(N)$ to $\mathbb{Q}(\zeta_L) \cap \mathbb{R}$. $\blacksquare$

**Worked instance: SP6# ($\mathrm{Sp}_6$).** For $N = \mathrm{Sp}_6 = 2^6 \cdot 3^5 \cdot 5^4 \cdot 7^3 \cdot 11^2 \cdot 13$, profile $(6,5,4,3,2,1)$, polygon orders $n_k = (7,6,5,4,3,2)$, $m = 6$:

$$L(\mathrm{Sp}_6) \;=\; \mathrm{lcm}(6, 7, 6, 5, 4, 3, 2) \;=\; 420.$$

The closed form (verified at 60 dps in `sp6_apex_defect.py`) is

$$\mathrm{Re}\,A = -\frac{1}{6} - \frac{2\sin^2(\pi/7)}{7} + \frac{2\sin(\pi/5)\cos(\pi/30)}{5}$$
$$\mathrm{Im}\,A = \frac{1+3\sqrt{3}}{4} - \frac{\sin(2\pi/7)}{7} - \frac{2\sin(\pi/5)\sin(\pi/30)}{5}$$
$$\delta_{\mathrm{apex}}(\mathrm{Sp}_6) \;=\; (\mathrm{Re}\,A)^2 + (\mathrm{Im}\,A)^2 \;=\; 1.99610291533920158\ldots$$

Each summand's individual conductor divides 420: $\sqrt{3} \in \mathbb{Q}(\zeta_{12})$, $\sin(\pi/5), \cos(\pi/30), \sin(\pi/30) \in \mathbb{Q}(\zeta_{60})$, $\sin^2(\pi/7) \in \mathbb{Q}(\zeta_7)$, $\sin(2\pi/7) \in \mathbb{Q}(\zeta_{28})$. The closeness $\delta_{\mathrm{apex}}(\mathrm{Sp}_6) \approx 2$ (gap $\approx 3.9 \times 10^{-3}$) is decimal coincidence in this specific cyclotomic combination, not an algebraic identity.

**Staircase ambient-bound table.** For superprimorial staircase profiles $\mathrm{Sp}_n$ (Rmk 9.7l):

| $n$ | polygon-order multiset | $L(\mathrm{Sp}_n)$ |
|---|---|---:|
| 1 | $\{2\}$ | $2$ |
| 2 | $\{2,3\}$ | $6$ |
| 3 | $\{2,3,4\}$ | $12$ |
| 4 | $\{2,3,4,5\}$ | $60$ |
| 5 | $\{2,3,4,5,6\}$ | $60$ |
| 6 | $\{2,3,4,5,6,7\}$ | $420$ |
| 7 | $\{2,3,4,5,6,7,8\}$ | $840$ |
| 8 | $\{2,3,4,5,6,7,8,9\}$ | $2520$ |

**Generalization (bounded).** The apex displacement $A(N)$ and its rational expressions remain in $\mathbb Q(\zeta_L)$, $L=\mathrm{lcm}(m,n_0,\ldots,n_{m-1})$. Separate real coordinates of $\mathbf P(d)$ are contained in $\mathbb Q(\zeta_{\mathrm{lcm}(L,4)})$, since extracting real and imaginary parts may require adjoining $i$. Rational expressions in these real coordinates obey that enlarged bound. Metric lengths and other radical expressions are algebraic over this field but need not lie in a specified cyclotomic field.

> *The apex defect of a §9.7 atom lies in the real subfield of $\mathbb{Q}(\zeta_L)$, where $L = \mathrm{lcm}(m, n_0, \ldots, n_{m-1})$ — the lcm of the azimuthal order $m$ and the polygon orders $n_k$. The minimal conductor may be a proper divisor of $L$. Metric invariants may enlarge the conductor through $\sqrt{\cdot}$; they do not all share this exact ambient bound.*

<!-- id: RMK-9.7r-CASUS-IRREDUCIBILIS-THRESHOLD | register: remark | status: interpretive | provenance: original | depends: 9.7b, 9.7l, 9.7q -->
**Remark 9.7r (Casus-Irreducibilis Threshold at $\mathrm{Sp}_6$, v3.1.16, new, interpretive).** The candidate total planar prime-fiber polygon perimeter $P_{\rm fiber}(N) = 2\sum_i \sin(\pi/n_i)$ (sum of $n_i$ planar side lengths $2\sin(\pi/n_i)/n_i$, counting each fiber separately; not the perimeter of the spatial Hasse graph or necessarily of the planar Minkowski envelope) lives in $\mathbb{Q}(\zeta_{L_P}) \cap \mathbb{R}$ where $L_P = \mathrm{lcm}_i(c_i)$ and $c_i$ is the cyclotomic conductor of $\sin(\pi/n_i)$:
- $c_i = 1$ if $n_i \in \{1, 2, 6\}$ (the sine is rational: $0, 1, 1/2$)
- $c_i = 12$ if $n_i = 3$ ($\sqrt{3}/2$)
- $c_i = 8$ if $n_i = 4$ ($\sqrt{2}/2$)
- $c_i = 4 n_i$ for odd $n_i \geq 5$ (e.g., $c_i = 20$ at $n_i = 5$, $c_i = 28$ at $n_i = 7$)
- $c_i = 2 n_i$ for even $n_i \geq 8$ in general (case-by-case)

The exact ambient conductors $L$ (apex defect, Lemma 9.7q) and $L_P$ (perimeter) **differ in general**. At SP6#: $L = 420$ but $L_P = \mathrm{lcm}(1, 12, 8, 20, 1, 28) = 840$, because $\sin(\pi/4) = \sqrt{2}/2$ requires $\mathbb{Q}(\zeta_8)$ and $8 \nmid 420$.

**General prime-support coincidence is false.** The apex bound $L = \mathrm{lcm}(m, n_0, \ldots, n_{m-1})$ contains the azimuthal order $m$, while the perimeter formula depends only on the polygon orders $n_k$ and some polygon orders contribute rational perimeter terms ($n_k \in \{1, 2, 6\}$). Counterexample: for squarefree $N = p_1 p_2 \cdots p_7$ with $m = 7$ and all $n_k = 2$, the apex ambient bound is $L = \mathrm{lcm}(7, 2) = 14$ — prime support $\{2, 7\}$ — but the perimeter is $P(N) = 2 \cdot 7 \cdot \sin(\pi/2) = 14 \in \mathbb{Q}$ with $L_P = 1$ and prime support $\varnothing$. The two prime supports do not coincide.

**Staircase prime-support threshold.** For staircase profiles $\mathrm{Sp}_n$, however, the casus-irreducibilis threshold for the two invariants does occur at the same atom. The polygon-order multiset is $\{2, \ldots, n+1\}$ (Rmk 9.7l), so prime $7$ first enters the apex ambient bound $L(\mathrm{Sp}_n)$ and the perimeter field $L_P(\mathrm{Sp}_n)$ at $\mathrm{Sp}_6$. $\mathrm{Sp}_6$ is therefore the first staircase whose polygon-order support forces the real $7$-cyclotomic subfield into the paired apex/perimeter discussion. Equivalently, the real $7$-cyclotomic subfield appears, for example through the degree-three generator $2\cos(2\pi/7)$, which satisfies

$$x^3 + x^2 - 2x - 1 \;=\; 0.$$

The SP6# apex closed form additionally contains conductor-$28$ sine terms such as $\sin(2\pi/7)$, beyond the conductor-$7$ content reachable via $\cos(2\pi/7)$.

> *The general prime-support coincidence between apex and perimeter ambient bounds is false. For the staircase family specifically, the casus-irreducibilis threshold — the smallest $\mathrm{Sp}_n$ where prime $7$ first enters both ambient bounds — is $\mathrm{Sp}_6$.*

---

<a name="kernel-L2071"></a>

## II.16 CRT fibered presentation

**Source:** Rmk 9.7h (v2.7.14); Rmk 9.7f general-congruence half (v2.7.13).  
**v3.0 location:** Part II / II.16.  
**Status:** interpretive / unconditional (per-block).

<!-- id: RMK-9.7h-CRT-FIBERED-PRESENTATION | register: remark | status: interpretive | provenance: original | depends: 2.2e, 9.7, 9.7a, 9.7f -->
**Remark 9.7h (CRT Fibered Presentation of the Multi-Prime Embedding, v2.7.14, preserved).** Under the §9.7 embedding, $\mathrm{Div}(N)$ is rendered as a Minkowski sum of prime-power fibers. For $N = \prod_i p_i^{a_i}$, the $i$-th prime contributes a lifted $n_i$-bead helix chain whose $(x,y)$ projection is a regular polygonal fiber, where $n_i = a_i + 1$, traced by the exponent coordinate $e_i \in \{0, \ldots, a_i\}$. Choosing any coprime partition of the prime axes as base axes and fiber axes (in the sense of Part I / I.8 Rmk 2.2e), the fiber axes present as translated polygonal fibers over the base. Thus the product decomposition
$$
\mathrm{Div}(N) \;\cong\; \prod_i \mathrm{Div}(p_i^{a_i})
$$
becomes visible as fibered polygon geometry.

For $N = 720 = 2^4 \cdot 3^2 \cdot 5$, the prime-$2$ fiber projects to a pentagon (the regular $5$-gon traced by $e_2 \in \{0, 1, 2, 3, 4\}$ on cylinder radius $r_2 = 1/5$), translated over the $3 \times 2$ base supplied by primes $3$ and $5$, giving $5 \cdot 3 \cdot 2 = 30$ labeled divisor positions (coordinate distinctness is a separate question).

> *The §9.7 embedding makes the divisor product structure geometrically explicit: each prime-power factor appears as a lifted chain whose planar projection is a translated regular polygon, and the divisor lattice is the Minkowski sum of these fibers. Coprime joins (Part I / I.8 Rmk 2.2e) correspond to fibered restrictions of this geometry.*

This is the geometric face of the CRT/product split already used by the harmonic register; Garcia-mode CRT decomposition operates on the same factorization algebraically, but no Garcia-specific machinery is assumed here.

<!-- id: RMK-9.7f-BASIS-COMPLEMENT-CONGRUENCE | register: remark | status: interpretive | provenance: original | depends: 2.2e, 9.7, 9.7b -->
**Remark 9.7f (Basis/Complement Crystal Congruence and Joined Objects, v2.7.13, general-congruence half preserved here).**

**Boolean cube congruence.** Two integers with identical multiplicity profile and identical $m$ produce identical embedded crystals under Definition 9.7: the embedding formula sees primes only through $n_i = a_i + 1$ and through their canonical-ordering index $i$ for phase. The general statement is that any two integers $N_1$ and $N_2$ with the same multiplicity profile and the same number of primes $m$ embed as the same crystal, indistinguishable except through prime labeling.

**Joined objects.** When $\gcd(N_1, N_2) = 1$, Rmk 2.2e (Part I / I.8) gives the order-isomorphism $\mathrm{Div}(N_1 N_2) \cong \mathrm{Div}(N_1) \times \mathrm{Div}(N_2)$ as graded posets. Read geometrically under Definition 9.7 with $m = m_1 + m_2$ primes, the embedded figure of $\mathrm{Div}(N_1 N_2)$ is the *Minkowski sum* of two sub-figures: one carrying $N_1$'s profile on its inherited seat subset $I_1$, one carrying $N_2$'s profile on the complementary inherited seat subset $I_2$ of the total $m$-seat canonical prime order (first/remaining applies only when every prime of $N_1$ precedes every prime of $N_2$). Hasse cover edges separate cleanly by side: covers within basis primes and covers within complement primes never mix.

The 720/1001 instantiation — basis cube over $\{2, 3, 5\}$, complement cube over $\{7, 11, 13\}$, joined Minkowski sum in $720720 = 720 \cdot 1001$, and strain non-additivity $\delta_{\mathrm{apex}}(720720) = 1.864204 \neq 0.892582 + 0$ — lives at Part V / V.4.

---

<a name="kernel-L2101"></a>

## II.17 Crystal-graph readout

**Source:** Rmk 9.7j (v2.7.14); §G companion-spine routing pointer.  
**v3.0 location:** Part II / II.17.  
**Status:** unconditional / interpretive (per-block).

<!-- id: RMK-9.7j-CRYSTAL-GRAPH-IDENTIFICATION | register: remark | status: interpretive | provenance: original | depends: 2.2a.1, 9.7, 9.7a, 9.7h -->
**Remark 9.7j (Crystal-Graph Identification of $\mathrm{Div}(N)$, v2.7.14, preserved).** For $N = \prod_{i=1}^{m} p_i^{a_i}$, the divisor lattice $\mathrm{Div}(N)$ carries the structure of the **colored product crystal** of the tensor product
$$
V_{a_1/2} \otimes V_{a_2/2} \otimes \cdots \otimes V_{a_m/2}
$$
under the commuting action of $\mathfrak{sl}_2^{\oplus m}$ (the Levi subalgebra with one $\mathfrak{sl}_2$ factor per prime). Each prime contributes:

- a *crystal factor*: the length-$(a_i + 1)$ chain $|{-a_i/2}\rangle, |{-a_i/2 + 1}\rangle, \ldots, |a_i/2\rangle$, the crystal basis of the spin-$a_i/2$ irreducible representation of $\mathfrak{sl}_2$;
- a *weight identification*: the exponent $e_i \in \{0, 1, \ldots, a_i\}$ corresponds to the weight $m_i = e_i - a_i/2$;
- a pair of *Kashiwara operators* $\tilde{e}_{p_i}, \tilde{f}_{p_i}$ acting along the $i$-th weight string. Multiplication by $p_i$ is the coefficient-free raising operator $\tilde{e}_{p_i}$; division by $p_i$ is the coefficient-free lowering operator $\tilde{f}_{p_i}$.

The total $\Omega$-sum $\Omega(d) = \sum_i e_i(d)$ corresponds to the total weight $M(d) = \Omega(d) - \Omega_{\max}/2$. Divisor $1$ is the lowest-weight state, divisor $N$ is the highest-weight state, $\Omega$-slices are fixed-$M$ subspaces.

> *Each prime contributes a Kashiwara crystal chain of length $a_i + 1$; the divisor lattice is the colored product of these chains, with primes labeling commuting Kashiwara operator families.*

**No-deep-Kashiwara caveat (preserved).** This identification uses Kashiwara's framework (crystal bases, $\tilde{e}_i/\tilde{f}_i$ operators, crystal graphs, weight functions) only in the trivial-tensor-product case where the $m$ $\mathfrak{sl}_2$ actions commute. The non-trivial Kashiwara tensor-product rule (signature-sequence algorithm for diagonal $\mathfrak{sl}_2$-action) is **not** invoked, because the product structure of $\mathrm{Div}(N)$ corresponds to $\mathfrak{sl}_2^{\oplus m}$ acting by commuting factors, not to a single diagonal $\mathfrak{sl}_2$.

**Finite Hasse Hilbert realization.** $\mathrm{Div}(N)$ realizes $H_{\mathrm{Hasse}}(N)=\ell^2(\mathrm{Div}(N)) \cong \bigotimes_i \mathbb{C}^{a_i+1}$ with divisor $d = \prod_i p_i^{e_i}$ corresponding to the exponent-vector basis state $|e_1, \ldots, e_m\rangle$. Each prime $p_i$ contributes one bounded finite representation factor of spin $j_i = a_i/2$ when the optional $\mathfrak{sl}_2$ weighting is declared; the cap $0 \leq e_i \leq a_i$ is finite-dimensional. The same finite sector therefore carries three active addresses for each state: divisor (arithmetic), spin/representation weight (Hilbert/representation), and crystal vertex (combinatorial/operator). It is not a Fock space unless a future project supplies a genuine one-particle space and symmetric-algebra construction.

**Four-register square.** The crystal-register reading parallels Rmk 2.2a.1's difference/slope duality (Part IV / IV.6): coefficient-free Kashiwara moves $\tilde{e}_i, \tilde{f}_i$ play, in the representation register, the same structural role that forward differences play in the Newton register. Passing to $J_\pm$ or $U_q(\mathfrak{sl}_2)$ operator coefficients is a weighted lift, just as passing from Newton differences to standard polynomial coefficients introduces factorial-denominator basis-change costs. Both registers are *fraction-free* at the integer-step level; both pick up weights or denominators only when lifted to a continuous or weighted formulation. This closes a four-register square — Newton/difference, Taylor/slope, Kashiwara/crystal, Hilbert/spin — with coefficient-free native step and weighted lift occupying the same structural position in each pair.

*Status: Unconditional for the technical correspondence between $\mathrm{Div}(N)$'s product structure and the product crystal of $\mathfrak{sl}_2^{\oplus m}$. Interpretive for the framework-bridge: Kashiwara is cited as math-address for an existing structure, not as a source of theorems $\mathrm{Div}(N)$ inherits. No result currently displayed by §9.7 or the helix-lattice trainer depends on a Kashiwara theorem beyond the framework's defining axioms.*

<!-- id: RMK-9.7j.1-SYMMETRIC-CHAIN-DECOMPOSITION | register: remark | status: unconditional (classical, cited) + interpretive (address) | provenance: adapted-classical | depends: 9.7j -->
**Remark 9.7j.1 (Symmetric Chain Decomposition by the Diagonal Tensor Rule).** Let $N = p_1^{a_1} \cdots p_m^{a_m}$ with $p_1 < \cdots < p_m$. Write a divisor as its exponent vector $e$. Set $\Omega_{\max} = \sum_i a_i$, let $W_r$ be the number of divisors with $\Omega = r$, and let $M = \Omega - \Omega_{\max}/2$ be the total weight of Rmk 9.7j.

**Declared structure.** This remark *declares* a second structure on the finite Hasse Hilbert space $H_{\mathrm{Hasse}}(N) = \bigotimes_i \mathbb{C}^{a_i+1}$: the **diagonal $\mathfrak{sl}_2$**, the restriction of Rmk 9.7j's $\mathfrak{sl}_2^{\oplus m}$ to its diagonal. Use the integer form on each factor:

- $E|e\rangle = (a-e)|e+1\rangle$;
- $F|e\rangle = e|e-1\rangle$;
- $H|e\rangle = (2e-a)|e\rangle$.

Then set $E = \sum_i E_i$, and likewise $F$ and $H$. This structure is added alongside 9.7j. It does not replace or correct 9.7j's commuting-factor reading, and 9.7j's caveat stays true of 9.7j.

**Bracket rule** (the $\mathfrak{sl}_2$ crystal tensor rule, written as parentheses):

1. The word of $e$ is $1^{e_1} 0^{a_1-e_1} \cdots 1^{e_m} 0^{a_m-e_m}$.
2. Read $0$ as "(" and $1$ as ")", and read the word from left to right: pair each $1$, in turn, with the nearest unpaired $0$ to its left.
3. $\tilde{E}$ flips the leftmost unpaired $0$, multiplying by that prime.
4. $\tilde{F}$ flips the rightmost unpaired $1$, dividing by that prime.

$\tilde{E}$ and $\tilde{F}$ are the crystal operators of $B(a_1) \otimes \cdots \otimes B(a_m)$ of the diagonal $\mathfrak{sl}_2$, in ascending prime order under Sage's tensor convention (check S-02).

1. **Strings are symmetric saturated chains.** Every string, $d_0 < \tilde{E}d_0 < \cdots < \tilde{E}^{y} d_0$ with $\tilde{F}d_0$ undefined, is a saturated chain. Each step multiplies by one prime, and $\Omega(\mathrm{bottom}) + \Omega(\mathrm{top}) = \Omega_{\max}$. The strings partition $\mathrm{Div}(N)$, so they form a symmetric chain decomposition.
2. **Counts.** The number of strings starting at rank $r$ is $W_r - W_{r-1}$ for $2r \le \Omega_{\max}$, and $0$ otherwise. The number of strings is $W_{\lfloor \Omega_{\max}/2 \rfloor}$. Hence $\mathrm{Div}(N)$ is rank-symmetric, rank-unimodal and Sperner.
3. **Module decomposition.** As diagonal $\mathfrak{sl}_2$-modules,
   $$H_{\mathrm{Hasse}}(N) \cong \bigoplus_{2r \le \Omega_{\max}} V_{(\Omega_{\max}-2r)/2}^{\oplus (W_r - W_{r-1})}.$$
4. **Strings index the summands; they do not span them.** Each string labels one irreducible summand of the right spin. If $N$ has two or more distinct primes ($m \ge 2$), the basis vectors $|d\rangle$ along a string **never** span an $E,F$-invariant subspace.
   - *Proof.* Let $S$ be a string with bottom $d_0$. $S$ has exactly one element at each rank it covers, and $E$ and $F$ act with positive coefficients on distinct basis vectors.
     - If two or more primes can be raised at $d_0$, then $E|d_0\rangle$ has two or more terms one rank up, and at most one of them lies in $S$.
     - If exactly one prime $j$ can be raised, then every other exponent is at its maximum $a_i \ge 1$. Since $m \ge 2$, $F|d_0\rangle$ contains $|d_0/p_i\rangle$ for some $i \ne j$. That vector lies one rank below the bottom of $S$.
     - No prime can be raised only at $d_0 = N$, which is never a bottom.
   - At $N = 6$, the strings are $\{1, 2, 6\}$ and $\{3\}$, and $E|3\rangle = |6\rangle$. The spin-$0$ summand is spanned by $|2\rangle - |3\rangle$: in the declared integer form, $E(|2\rangle - |3\rangle) = |6\rangle - |6\rangle = 0$ and $F(|2\rangle - |3\rangle) = |1\rangle - |1\rangle = 0$.
   - For $m = 1$, the single string is all of $\mathrm{Div}(N)$, which is invariant.
   - *Corroboration:* S-03c (the check spec's Appendix B list) and S-03d (every $N \le 20000$ with $m \ge 2$: 60,980 strings, 0 invariant spans).
5. **Order.** The strings depend on the declared prime order; their length multiset is fixed by $W$.

*Example.* For $N = 720 = 2^4 \cdot 3^2 \cdot 5$ there are six strings:

- $1<2<4<8<16<48<144<720$
- $3<6<12<24<72<360$ and $5<10<20<40<80<240$
- $9<18<36<180$ and $15<30<60<120$
- $45<90$

So $H_{\mathrm{Hasse}}(720) \cong V_{7/2} \oplus 2V_{5/2} \oplus 2V_{3/2} \oplus V_{1/2}$.

*Status: Unconditional (classical, cited) for claims 1–3 and 5. de Bruijn, van Ebbenhorst Tengbergen and Kruyswijk (1951) prove the symmetric chain decomposition of divisor lattices. The bracket construction for products of chains is standard; Greene and Kleitman (1976) give the Boolean-lattice case. It is Kashiwara's tensor-product rule for $\mathfrak{sl}_2$ crystals; see the survey arXiv:1809.00114. Interpretive for the address: the kernel's $M$ and $H_{\mathrm{Hasse}}(N)$ carry this decomposition. Claim 4 is an elementary precision statement, proved above for $m \ge 2$ and corroborated by S-03c and S-03d. No new theorem is claimed. This is the first kernel item that uses the crystal tensor rule, and it says so.*

*Evidence.* The checks S-01 to S-03d and the Lean checks L-01 to L-03 are in `docs/investigations/RMK_9_7j_1_symmetric_chains_2026-11-03/`. The Lean link is pinned in the item index `kernel/post-v3.3.1/ITEMS_ADDED.json`; it covers finite instances ($N = 720$, $30030$, $720720$) and general rank lemmas only, and does not prove this remark in general.

<a name="kernel-L2177"></a>

### §G companion-spine routing note (terse, per Robin's File 1 verdict 1)

The §G companion-spine body (Phase 1.a complete, May 2026) carries the formal representation-readout content: $q$-deformation via $U_q(\mathfrak{sl}_2)$, Weyl reflection $w$ declared distinct from §C chirality $\chi$, and the candidate Weyl-reflection-via-$R$-matrix route for §E.4 phase-transport resolution. The §G body remains routed to companion-spine in v3.0; its core finite representation content is covered by Part II / II.17 (Rmk 9.7j crystal-graph) and Part V / V.13 (§8.7 spinor-tensor 720-specific use). The old Part II / II.22 Fock branch is preserved below only as non-normative research/history. Body inclusion is post-v3.0 scope, contingent on Chris register-discipline verdict.

---

<a name="kernel-L2183"></a>

## II.18 Local-comb and position-awareness invariants

**Source:** Rmk 9.7k (v2.7.14); Note 9.7m invariant-check half (v2.7.14).  
**v3.0 location:** Part II / II.18.  
**Status:** unconditional / interpretive (per-block).

<!-- id: RMK-9.7k-LOCAL-COMB-INVARIANT | register: remark | status: unconditional | provenance: original | depends: 9.7, 9.7h, 9.7j -->
**Remark 9.7k (Local-Comb Cardinality Invariant, v2.7.14, preserved, unconditional).** Let $N>1$ and $d \in \mathrm{Div}(N)$ with $N = \prod_{i=1}^{m} p_i^{a_i}$ and $m\geq1$. For the unit atom $N=1$, set $\mathrm{comb}(1)=\{1\}$ separately. The *local comb* at $d$ is the union of the $m$ prime strands through $d$:
$$
\mathrm{comb}(d) \;=\; \bigcup_{i=1}^{m} \left\{\, d \cdot p_i^{k - e_i(d)} \;:\; 0 \leq k \leq a_i \,\right\}
$$
where $e_i(d)$ is the $i$-th exponent of $d$. Each strand contributes $a_i + 1$ members; the selected divisor $d$ is shared by all $m$ strands, contributing $m - 1$ redundant counts. Hence:
$$
|\mathrm{comb}(d)| \;=\; \sum_{i=1}^{m}(a_i + 1) - (m - 1) \;=\; 1 + \sum_{i=1}^{m} a_i \;=\; 1 + \Omega_{\max}(N).
$$

The local-comb cardinality is **constant across selection**: every divisor in $\mathrm{Div}(N)$ has a local comb of size $1 + \Omega_{\max}$, with only the comb's *orientation* (which strand position $d$ occupies on each strand) varying by selected divisor.

> *Every divisor in $\mathrm{Div}(N)$ has the same local prime-action neighborhood cardinality, $1 + \Omega_{\max}$. The selection determines orientation, not size.*

The multiset of strand orders $\{a_i + 1\}_{i=1}^{m}$ — the polygon-order multiset of Rmk 9.7h (Part II / II.16) — is likewise invariant under selection. Selection changes which vertex of each polygon is the shared anchor, not which polygons appear.

In the crystal-graph language of Rmk 9.7j (Part II / II.17), the local comb is the orbit-closure of $d$ under single-color reachability by iterating the partial Kashiwara raising/lowering maps wherever defined:
$$
\mathrm{comb}(d) \;=\; \bigcup_{i=1}^{m} \langle \tilde{e}_{p_i},\, \tilde{f}_{p_i} \rangle \cdot d.
$$
Its cardinality $1 + \Omega_{\max}$ is the size of the single-factor-orbit closure for any basis vertex of the colored product crystal — a property of the product structure independent of the chosen vertex.

<!-- id: NOTE-9.7m-POSITION-AWARENESS | register: note | status: interpretive | provenance: original | depends: 9.7, 9.7h, 9.7j, 9.7k, 9.7l -->
**Note 9.7m (Position-Awareness as Anti-Hallucination Property, v2.7.14, preserved — invariant-check half).** The structural facts of Rmk 9.7h (polygon-order multiset, Part II / II.16), Rmk 9.7k (constant local-comb cardinality $1 + \Omega_{\max}$, above), and Rmk 9.7l (characteristic signatures for distinguished families, Part III / III.7) together supply *position-awareness*: a computational or interpretive agent situated at a divisor $d \in \mathrm{Div}(N)$ can verify its claimed location against known local invariants.

Three locally-checkable invariants are available for any $d \in \mathrm{Div}(N)$:

- **Cardinality**: $|\mathrm{comb}(d)| = 1 + \Omega_{\max}$, identical for every selection in the same lattice.
- **Polygon-order multiset**: $\{a_i + 1\}_{i=1}^{m}$, identical for every selection in the same lattice — a lattice-level signature.
- **Strand-position vector**: $(e_i(d))_{i=1}^{m}$, distinctive to $d$ — locating $d$ uniquely within the polygon assembly.

A system that claims to be at divisor $d$ but reports a local neighborhood inconsistent with these invariants has demonstrably misidentified its position. The first two invariants are necessary profile-consistency checks and do not identify prime labels or the integer atom (for example, $\mathrm{Div}(6)$ and $\mathrm{Div}(10)$ share them). With trusted ordered prime support and factorization, the exponent vector identifies the selected divisor. These comparisons take $O(m)$ arithmetic operations on supplied exponent data; factoring, large-integer arithmetic, and obtaining that data are outside this count.

The *anti-hallucination application* of this invariant check — proactive position-verification by AI agents operating on FVLT-substrate data — lives at Part VI / VI.13.

<!-- id: NOTE-C3eII1-PRIME-RANK-REGISTER | register: note | status: interpretive | provenance: original | depends: 9.7l, K.2 -->
**Note C3e-II.1 (The Prime-Rank Register, v3.1.4, new).** The *profile register* records the unordered exponent multiset $\{a_i\}$ — what a single unweighted divisor-lattice shape delivers, invariant under permutation of which prime carries which exponent, since $G_N \cong P_{a_1+1} \,\square\, \cdots \,\square\, P_{a_m+1}$ and Cartesian product is commutative (C3e; Thm K.2). The *prime-identity register* records the full labeled exponent assignment — $N$ itself — equivalently prime-rank together with *prime-support*, the bare name-set $\{p_1, \ldots, p_m\}$ (cf. Rmk 9.7l, Part III / III.7). Between them lies the *prime-rank register*: exponent behavior against prime-size order $p_1 < p_2 < \cdots$, retaining rank position without requiring transport of named prime identity. C3e rules out recovering prime identity from a single unweighted lattice shape; it does not rule out aggregate rank effects. For fixed prime $p$ and the uniform distribution on integers $1\le n\le X$, $\mathbb E_X[v_p(n)]=X^{-1}\sum_{k\ge1}\lfloor X/p^k\rfloor\to1/(p-1)$ as $X\to\infty$; a different finite ensemble requires its own law. This natural-density tendency illustrates decreasing average exponent mass with prime size but does not by itself prove an extremal profile theorem. In extremal families — highly composite numbers and the superprimorial staircase — this pressure appears as non-increasing exponents on initial prime segments, the anti-correlation rule already used in Rmk 9.7l's scope-of-characterization. Prime-rank and prime-support are independent refinements of profile, with prime-identity their join: a diagnostic sensitive to descending exponent structure should be audited as a rank-register readout, not mistaken for an identity-register readout, and may transport along rank-order tasks even where identity-transport fails.

> *The profile register is the unordered exponent multiset; the prime-identity register is the labeled integer. The prime-rank register lies between them — it remembers order by prime size without remembering labels — and naming it prevents the false binary that a readout is either profile-level or identity-level.*

This note bounds the transport claim of Part VI / VI.6 §10.8(c): profile-class transport carries the profile register and stops at the prime-rank register, the first finer layer.

---

<a name="kernel-L2233"></a>

## II.19 Closure-of-description readout

**Source:** Rmk 1.5b closure-half (v2.7.10); Rmk 1.6b (v2.7.10).  
**v3.0 location:** Part II / II.19.  
**Status:** interpretive.

The closure-of-description readout is the readout-side companion of the coordinate-substrate / closure-substrate distinction (Part I / I.10). Where I.10 names the substrate-level dichotomy, here we install the readout machinery.

<!-- id: RMK-1.5b-CLOSURE-SUBSTRATE | register: remark | status: interpretive | provenance: original | depends: 1.4, 2.2 -->
**Remark 1.5b (Closure-of-Description Substrate, v2.7.10, preserved — closure-half).** The closure-of-description substrate $\Lambda_{\mathrm{desc}}(O, \Sigma, I)$ arises from a Galois connection on derivation operators. Given:

- $O$ — a set of *objects* (e.g., divisors, walk visits, walk transitions);
- $\Sigma$ — a set of *predicates / derivations* describing properties of objects;
- $I \subseteq O \times \Sigma$ — the *incidence relation*: $oI\sigma$ iff object $o$ satisfies predicate $\sigma$;

the Galois connection
$$
A' \;=\; \{\sigma \in \Sigma : \forall o \in A,\; oI\sigma\}, \qquad B' \;=\; \{o \in O : \forall \sigma \in B,\; oI\sigma\}
$$
maps subsets of $O$ to subsets of $\Sigma$ and back. The closure $A \mapsto A''$ on subsets of $O$ defines the *closure-of-description substrate* $\Lambda_{\mathrm{desc}}(O, \Sigma, I)$ as the lattice of closed sets.

**Canonical recovery.** When $\Sigma$ is the set of prime-power divisibility predicates over the join-irreducibles of $\mathrm{Div}(N)$, the closure substrate $\Lambda_{\mathrm{desc}}$ is isomorphic to $\mathrm{Div}(N)$ — the order-ideal representation theorem [Bir40] recovers the coordinate substrate from its description.

**Non-canonical extensions.** When $\Sigma$ is observation-derived — walker history, lens state, atom/jump/zero classification (Part IV / IV.4 Rmk 9.3f), per-visit attributes (Rmk 1.6b below) — $\Lambda_{\mathrm{desc}}$ diverges from $\mathrm{Div}(N)$ and provides genuinely new structure. Naming follows the framework's principle of description over prescription: the closure substrate describes the structure of *what can be said about* the objects, not a prescription about what to do with them.

<!-- id: RMK-1.6b-THREE-OBSERVATION-CONTEXTS | register: interpretive | status: interpretive | provenance: original | depends: 1.5, RMK-1.5b-CLOSURE-SUBSTRATE, 2.2c, 9.3f -->
**Remark 1.6b (Three Observation Contexts, v2.7.10, preserved).** Trainer-derived attributes attach at three distinct levels of primitive object. Each level supports its own $\Lambda_{\mathrm{desc}}$. Conflating the levels yields invalid closure structure.

- **Node context.** $O_{\mathrm{node}} := \mathrm{Div}(N)$. Attributes: intrinsic structural properties (domain class, $\omega(n)$, $\Omega(n)$, pairCoords, lensStatus($L$)($n$), and predicates definable over the lattice structure). Persistent across walks. The closure lattice $\Lambda_{\mathrm{desc}}(O_{\mathrm{node}}, \Sigma_{\mathrm{node}}, I_{\mathrm{node}})$ captures which sets of nodes cohere under shared structural descriptions.
- **Visit context.** $O_{\mathrm{visit}} := $ ordered pairs $(k, n_k)$ drawn from a trajectory $T = (n_0, n_1, \ldots, n_T)$. Attributes: per-event properties (was-target, was-revisit-of-prior-value, lens-state-at-visit, $k$th-revisit-of-this-value, time-since-last-visit-of-this-value). Specific to a single trajectory.
- **Transition context.** $O_{\mathrm{trans}} := $ ordered triples $(k, n_k, n_{k+1})$. Attributes: per-move properties (layer ∈ {atom, jump, zero} from Rmk 9.3f, prime-used, polynomial expression, sign-flip). Specific to a single trajectory.

**Three questions answered:**
- (a) What *structural classes of nodes* exist (intrinsic, trajectory-independent)?
- (b) What kinds of *visit-events* recur within a walk (per-trajectory)?
- (c) What kinds of *moves* recur within a walk (per-trajectory)?

Each induces its own $\Lambda_{\mathrm{desc}}$ when computed. Cross-context queries require constructing a fourth context whose objects span a chosen domain and whose attributes are pulled across levels; merging existing ones is not permitted.

**Data-structure separation.** LatticeNode carries node-context attributes (computed at lattice construction), WalkerVisit carries visit-context attributes (populated during walking), WalkerTransition carries transition-context attributes (populated per step). The reserved attributes slots in the v0.2 walker schema (WalkerVisit.attributes, WalkerTransition.attributes) are the kernel-grounded entry point for $\Lambda_{\mathrm{desc}}$ overlay computation in subsequent trainer versions.

---

<a name="kernel-L2276"></a>

## II.20 Monoidal functor structure

**Source:** §11, Def 11.1, Def 11.2, Thm 11.3, Rmk 11.4, Cor 11.5 (v2.7.14).  
**v3.0 location:** Part II / II.20.  
**Status:** definitional / research-scoped (v3.2.0 correction).

<!-- id: DEF-11.1-CATEGORY-SEQ | register: definitional | status: definitional | provenance: original | depends: none -->
**Definition 11.1 (Seq data and proposed concatenation, research-scoped).** Objects are finite sequences $X=(x_0,\ldots,x_{L-1})$ over $\mathbb R$ or $\mathbb C$; concatenation and the empty sequence give an object-level monoid. The phrase 'length-preserving maps' does not specify morphisms, identities, composition, or concatenation on morphisms, so a category or monoidal category is not yet defined here. A functor claim must first choose that structure.

<!-- id: DEF-11.2-CATEGORY-TRITRAJ | register: definitional | status: definitional | provenance: original | depends: none -->
**Definition 11.2 (TriTraj data and proposed concatenation, research-scoped).** Candidate objects are finite trilattice trajectories $T=(c(0),\ldots,c(L-1))$ with $c(t)=(c_{719}(t),c_{720}(t),c_{721}(t))$. Morphisms, identities, composition, the phase-continuity seam rule, and tensor action on morphisms remain undeclared. Thus 'TriTraj' is a proposed target setting, and Research Note 11.3 does not invoke an established monoidal category.

<!-- id: THM-11.3-FVLT-AS-STRICT-MONOIDAL-FUNCTOR | register: proposed | status: research | provenance: original | depends: none -->
**Research Note 11.3 (Strict Monoidal Functor Claim, v3.2.0 downgraded).** The legacy claim that $F: \mathrm{Seq} \to \mathrm{TriTraj}$ is strict monoidal is not active theorem authority without fully declared hypotheses for anchoring, normalization, and concatenation indexing. A restricted absolute-index feature map can be studied by declaring those choices explicitly; arbitrary windowed energies do not inherit boundary independence merely from the formula for $c_q(t)$.

*Status:* research/provisional. The previous proof sketch ignored sample inclusion, reanchoring, normalization, and concatenation index shifts.

<!-- id: RMK-11.4-CONTRAST-WITH-DFT | register: remark | status: unconditional | provenance: original | depends: none -->
**Remark 11.4 (Contrast with DFT, v3.2.0 scoped).** The DFT depends on the total sequence length $N$, and windowing choices matter. FVLT's absolute-position Ramanujan features can avoid some DFT-style spectral-leakage mechanisms under declared support and indexing conventions, but the v3.2.0 baseline does not claim that FVLT windowed energies avoid all boundary artifacts or never require tapering.

<!-- id: COR-11.5-WINDOW-BOUNDARY-INDEPENDENCE | register: superseded | status: superseded-as-stated | provenance: original | depends: 5.5f -->
**Windowed Energy Contract 11.5 (v3.2.0 correction; old corollary superseded as stated).** A windowed statistic must be written $E_{q,W}^{\mathrm{line}}$ or $E_{q,W}^{\mathrm{full}}$ and must declare: support $W$; whether sample indices use absolute coordinates or are reanchored at the window origin; normalization; and taper policy, including the choice of no taper if that is intended. Universal boundary-independence, window-size-insensitivity, and no-taper claims are not active theorems in this baseline. The `depends` entry 5.5f of this item is a source label with no item in this kernel.

---

<a name="kernel-L2301"></a>

## II.21 Virasoro modes and the coprime restriction

<a name="kernel-L2303"></a>

### Ambient polynomial Virasoro action

**Lean-verified theorem.** Take the rational polynomial Fock space with vacuum $1$. For $j>0$, creation is multiplication by $X_j$ and annihilation is $j\partial_{X_j}$. The zero oscillator vanishes; $X_0$ is a spectator. Normal ordering gives ambient modes $L_m$. Only finitely many mixed terms act on a given polynomial, and their action stabilizes as the cutoff increases. For all integers $m,n$ and every polynomial $v$,

$$
[L_m,L_n]v=(m-n)L_{m+n}v+
\mathbf{1}_{m+n=0}\frac{m^3-m}{12}v.
$$

The charge is one. The oscillator identity $[L_m,a_k]v=-k\,a_{m+k}v$ determines the bracket up to a scalar; evaluating on the vacuum fixes that scalar. The proof covers polynomials of every finite degree, including arbitrary rational superpositions. A completed Hilbert Fock space requires a common domain for the unbounded modes and their products. [Mode stabilization](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/virasoro-polynomial/PolynomialModes.lean#L64) · [Oscillator relation](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/virasoro-polynomial/SignedCCR.lean) · [Full commutator](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/virasoro-polynomial/VirasoroPolynomial.lean#L15) · [Kernel replay](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/virasoro-polynomial/REPLAY.txt)

**Filtering the oscillators.** If both positive labels in each oscillator pair must be coprime to $N$, the vacuum coefficient at mode $m>0$ is
$$
\frac12\sum_{\substack{1\le j<m\\(j,N)=(m-j,N)=1}}j(m-j).
$$
For even $N$, mode 2 gives $1/2$ and every odd mode gives zero. Modes 2 and 3 would then require different central charges. On shell 720, the filtered values at 2, 3, and 8 are $1/2,0,7$; the ambient values are $1/2,2,42$. This obstruction applies to imposing coprimality inside the operators. [Vacuum calculation and obstruction](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/virasoro-conductor-readout/VirasoroVacuumBridge.lean#L43) · [720 evaluations](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/virasoro-conductor-readout/VacuumCharge.lean#L79)

<a name="kernel-L2320"></a>

### Historical §12 coprime Virasoro proposal


**Source:** §12.1, §12.2, Def 12.1, Thm 12.2, Cor 12.3, Rmk 12.3a, Thm 12.4, Thm 12.5, Rmk 12.6, Thm 12.7 (v2.7.14).  
**v3.0 location:** Part II / II.21.  
**Status:** non-normative research/history (v3.2.0 quarantine).

> **NON-NORMATIVE RESEARCH/HISTORICAL BRANCH.** The Section 12 material is preserved for provenance, but it is removed from active theorem status. Individual items below are reclassified as arithmetic fact, proposed construction, open dependency, superseded statement, or false as stated. Do not use this branch as release-authority for FVLT v3.2.0.

The Witt algebra **witt** has generators $\{L_m : m \in \mathbb{Z}\}$ with brackets $[L_m, L_n] = (m - n) L_{m+n}$. The coprime restriction installs an arithmetic obstruction.

<!-- id: DEF-12.1-COPRIME-WITT-SUBALGEBRA | register: proposed | status: proposed-construction | provenance: original | depends: none -->
**Definition 12.1 (Coprime Witt Span, proposed construction; old 'subalgebra' name superseded).** For modulus $n$:
$$
\mathrm{witt}_n^{\mathrm{cop}} \;=\; \mathrm{span}\{L_k : \gcd(k, n) = 1\}.
$$
This is **not** a subalgebra in general: the bracket $[L_j, L_k]$ lands at index $j + k$, which may not be coprime to $n$.

<!-- id: THM-12.2-SUMSET-OBSTRUCTION-AT-N-720 | register: arithmetic-fact | status: active-arithmetic-fact | provenance: original | depends: none -->
**Arithmetic Fact 12.2 (Sumset Obstruction at $n = 720$, retained).** Let $U = K(720)$. Then $(U + U) \cap U = \emptyset$. Every sum of two elements of $U$ is even, hence divisible by $2$, hence not coprime to $720$.

*Proof.* All elements of $K(720)$ are odd (since $2 \mid 720$ implies every coprime is odd). The sum of two odd integers is even. An even integer shares factor $2$ with $720$. Hence no sum of coprimes is coprime. $\square$

<!-- id: COR-12.3-COPRIME-VIRASORO-QUOTIENT-ABELIAN | register: superseded | status: open-dependency | provenance: original | depends: 12.2 -->
**Superseded Statement 12.3 (quotient abelianness not active).** The legacy claim that $\mathrm{witt}_{720}^{\mathrm{cop}} / I_{720}$ is abelian is not active in v3.2.0: $I_{720}$ is not defined here as an ideal with the needed quotient properties.

<!-- id: RMK-12.3a-EVEN-N-SUMSET-OBSTRUCTION | register: arithmetic-fact | status: active-arithmetic-fact | provenance: original | depends: 12.2 -->
**Remark 12.3a (Even-$N$ sumset obstruction, arithmetic fact retained).** This is not specific to $720$. The sumset obstruction $(U + U) \cap U = \emptyset$ holds for every even $N$, since coprime residues mod any even integer are all odd. The stronger quotient conclusion is not active without a defined quotient/ideal. The $S_6$ material remains in its own group/factorial register (Part V / V.16).

<!-- id: THM-12.4-HEISENBERG-STRUCTURE | register: open-dependency | status: open | provenance: original | depends: 12.3 -->
**Open Dependency 12.4 (Heisenberg Structure, not active).** If a future project defines and verifies the required quotient/central extension, it may ask whether the quotient algebra is isomorphic to a generalized Heisenberg algebra of dimension $\varphi(720) + 1 = 193$, with
$$
[L_k, L_{-k}] \;=\; \frac{c}{12}(k^3 - k) C, \qquad [L_j, L_k] \;=\; 0 \text{ for } j + k \neq 0.
$$

<!-- id: THM-12.5-NO-SL-EMBEDDING | register: open-dependency | status: open | provenance: original | depends: 12.2, 12.3 -->
**Open Dependency 12.5 (No $\mathfrak{sl}_2$ Embedding, not active).** The no-embedding claim depends on the unproved quotient algebra and is not active theorem authority in v3.2.0.

<!-- id: RMK-12.6-STRUCTURAL-FEATURE-OF-OBSTRUCTION | register: arithmetic-fact | status: interpretive | provenance: original | depends: 12.3a -->
**Remark 12.6 (Structural feature of the obstruction, scoped).** The sumset obstruction arises because $K(n)$ for even $n$ consists entirely of odd residues. The further gauge-algebra conclusion is research-only pending the quotient definitions above.

<!-- id: THM-12.7-DEGENERATION-TRICHOTOMY | register: research-proposal | status: research | provenance: original | depends: 12.2, 12.4, 12.5, 13.15, 13.3, 13.5, 13.6, 14.2, 14.3, 14.4c, 3.14, 3.16, 3.17, 8.40 -->
**Research Proposal 12.7 (Degeneration Trichotomy, not active).** The even-modulus sumset obstruction and the legacy Heisenberg proposal (Thm 12.4) respond differently to the three limit operations of the framework (Part VII / VII.5). Only the parity arithmetic is active in v3.2.0; the algebra column below is historical/research shorthand.

| Limit | Sumset obstruction | Algebra | Diagnostic content |
|---|---|---|---|
| $\rho \to 0$ (Vernier) | Preserved | legacy Heisenberg proposal, not active | Clinamen sector empties |
| $k! \to \infty$ (factorial) | Preserved at every level | legacy pro-Heisenberg proposal, not active | Modes grow; parity fixed |
| $p \to \infty$ (prime) | Vanishes | legacy Witt-recovery proposal, not active | Full bracket structure not established here |
| $\xi \in \mathbb{R}$ (continuous) | Undefined | No algebra | No discrete structure |

The factorial and prime limits diverge because factorials are even and (odd) primes are odd: the parity of $N$ is the bifurcation point. The Witt algebra can never be reached along the factorial path.

*Status: research/provisional in v3.2.0. The old unconditional status is superseded because several referenced items are now open dependencies: Vernier from Theorem 3.14 (a source label with no item in this kernel) + Theorem 13.3 (Part II / II.5 + II.22); factorial from parity of $k!$ + Theorem 12.2; prime from Cauchy–Davenport + Theorem 14.2 (Part VII / VII.5); continuous from Remark 8.40 (a source label with no item in this kernel; Part II / II.4 limit-discussion).*

---

<a name="kernel-L2377"></a>

## II.22 Fock states, conductor measurement, and the historical coprime proposal

<a name="kernel-L2379"></a>

### Fock states and conductor measurement

**One-particle energy.** For a complex signal of positive period $N$, write $\alpha_k=\widehat{x}(k)/N$ using the negative-sign forward DFT and encode $F_x=\sum_k\alpha_k X_k$. Write $U_N$ for the unit frequency bins and $P$ for their Fourier projector. Acting on $F_x$, the sum of the number operators $X_k\partial_{X_k}$ over $U_N$ selects $F_{Px}$, retaining its amplitudes and phases. The full top-conductor energy in sum normalization is $N\sum_{k\in U_N}|\alpha_k|^2$. On shell 720 there are 192 unit bins. For real signals, conjugate symmetry permits 96 representatives with multiplier 1440. A general complex signal requires the full sum. [General sector theorem](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/one-particle-fock/DualFock.lean#L61) · [720 energy and pairing](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/one-particle-fock/FockCheck.lean#L195)

**When the viewer measures.** Form both ambient compositions, subtract, reduce oscillator labels modulo 720, and read the degree-one coefficients at unit bins. The bracket $[L_1,L_{-1}]$ sends both $X_7$ and $X_3X_4$ to fourteen times their respective inputs. On $X_7$, the route through label 8 returns 56 and the route through 6 returns 42. Both intermediate labels are discarded by the conductor mask; their difference returns to bin 7. On $X_3X_4$ the full output is $14X_3X_4$, whose degree-one readout is zero. [Ordered paths](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/virasoro-conductor-readout/ReadoutExamples.lean#L27) · [Two-particle state and shell readout](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/virasoro-polynomial/VirasoroPolynomial.lean#L26)

For any rational linear idempotent $P$ on polynomial states, putting $P$ between the two modes changes the bracket by two signed return paths:
$$
[PL_mP,PL_nP]=P[L_m,L_n]P-PL_m(1-P)L_nP+PL_n(1-P)L_mP.
$$
The two procedures agree exactly when the complementary contributions agree. [Compression theorem](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/virasoro-polynomial/PolynomialCompression.lean#L8) · [Equality criterion](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/virasoro-conductor-readout/ConductorReadout.lean#L32)

**Dual Fock on coprime shells.** For coprime periods $a,b$, lift a signal from each factor to the product shell by CRT. The full top-conductor energy of their pointwise product is the product of the two top-conductor energies. The sum of the lifted signals has zero top-conductor energy when both periods exceed one. Thus $720\cdot1001=720720$ has $192\cdot720=138240$ primitive bins, or 69120 opposite-frequency pairs. These are counts of frequencies. The general coherent-state tensor lift and Stone–von Neumann uniqueness for the historical FVLT construction remain open. [Product theorem](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/one-particle-fock/DualCRT.lean#L115) · [Additive theorem](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/one-particle-fock/DualAdditive.lean#L55) · [Bin count](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/one-particle-fock/DualCounts.lean#L26) · [CRT replay](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/one-particle-fock/DUAL_REPLAY.txt)

<a name="kernel-L2393"></a>

### Historical §13 coprime Fock proposal


**Source:** §13 entirety: §13.1–§13.8 + Summary (v2.7.14).  
**v3.0 location:** Part II / II.22.  
**Status:** non-normative research/history (v3.2.0 quarantine).

> **NON-NORMATIVE RESEARCH/HISTORICAL BRANCH.** The Section 13 material is preserved for provenance but removed from active theorem status. It must not be used as a Fock theorem, Stone-von Neumann theorem, number-operator theorem, or Hasse-Hilbert identification in this baseline.

Per Rule 10 (do not collapse §13 into Rmk 9.7j), the full §13 Fock-branch content is carried as provenance here, independent of the crystal-graph readout of Part II / II.17.

<!-- id: RMK-II.22a-QUANTUM-FORMAL-REGISTER-DISCIPLINE | register: remark | status: interpretive | provenance: original | depends: II.23.2, II.3a, II.3b, 8.19, 7.1, 5.3, II.22 -->
**Remark II.22a (Quantum-Formal Register Discipline, v3.1.21, new, interpretive).**

FVLT is **quantum-formal, not quantum-physical**. The active baseline uses complex amplitudes, conjugation, inner products, Parseval grading for exact-conductor subspaces, and tensor-product factorization where defined. Fock-space occupation and canonical commutation structure are preserved only as research/historical proposals in this branch. This is not a claim that divisor lattices are physical quantum systems, nor that FVLT inherits physical resources — wavefunction collapse, particle ontology, or quantum-computational superposition. The claim is formal: the same Hilbert/Fock/tensor machinery appears as a measurement language for arithmetic channels.

In this register several correspondences are identities, not metaphors:

| Quantum-formal structure | FVLT instantiation | Kernel locus | Status grade |
| --- | --- | --- | --- |
| Superposition over basis modes | A signal decomposes across exact-conductor subspaces indexed by divisors $q \mid N$; Parseval decomposes total energy by $E_q^{\mathrm{full}}$ | Harmonic Hilbert register; Thm 4.6 | active for $H_{\mathrm{harm}}(N)$ |
| Occupation / measurement energy | proposed top-conductor occupation reading | Legacy Thm 13.12; Cor. 13.13 | research-only / not active |
| Bra/ket conjugation | The Vernier gearbox walls form an exact conjugate pair $z_2(s) = \overline{z_1(s)}$ at every integer signal index for integer $t_1$; hence $z_1 z_2 = \lvert z_1\rvert^2$ (Hermitian norm) is exact on that locus. The canonical $t_1 = t_2 = 1$ curve is the $(N{-}1, N{+}1)$ gearbox; extends to real $n_3$ (Rmk 7.1) | Lem. II.23.2 | proved, unconditional (exact on the integer-$s$, integer-$t_1$ locus) |
| Tensor product / composite system | Prime-power axes factor the signature register; $C_N \cong \bigotimes_{p^a \,\Vert\, N} C_{p^a}$, equivalently $C_N(q,\sigma) = \prod_i C_{p_i^{a_i}}(e_i, s_i)$ | Rmk II.3a; Rmk II.3b; Thm 8.19 | theorem-backed / unconditional (boxed in II.3b) |
| Entanglement | Would require non-factorizing amplitudes or states across prime axes | not established | open / not claimed |

The tensor-product row is **not** an entanglement claim. The CRT / prime-axis factorization demonstrates *separability*: it supplies the arena in which an entanglement analogue could be posed, but does not exhibit entanglement. A genuine FVLT entanglement analogue would require a signal, state, or channel-amplitude distribution that fails to factor across the prime-power axes.

Notation: generic quantum amplitudes are written $\lvert\psi\rangle = \sum_j c_j \lvert j\rangle$, **not** $\sum_j \alpha_j \lvert j\rangle$ — $\alpha$ is the FVLT scale exponent (v3.1.20 lock). (The kernel's own $\alpha_j(x)$ for coprime amplitudes in Def 13.8 / Thm 13.12 is a distinct residual collision, deferred to a later local notation pass — see changelog.)

**Disciplined statement.** FVLT instantiates quantum-formal mathematics from divisibility, but does not claim quantum physics. Superposition, conjugation, and declared tensor-product structures are formal tools in the arithmetic measurement register; occupation/Fock claims are research-only, and physical quantum interpretation remains out of scope.

<a name="kernel-L2425"></a>

### II.22.1 Normalized generators

<!-- id: DEF-13.1-COPRIME-MODE-PAIRS | register: arithmetic-fact | status: active-arithmetic-fact | provenance: original | depends: none -->
**Definition 13.1 (Coprime Mode Pairs, arithmetic count retained).** The coprime mode set is
$$
\mathcal{M}(N) \;=\; \{k \in K(N) : 1 \leq k \leq N/2\}.
$$
For $N = 720$: $\varphi(720)=192$ and paired modes $=96$. For $N = 1001$: $\varphi(1001)=720$ and paired modes $=360$. For $N = 720720$: $\varphi(720720)=138240$ and paired modes $=69120$. Each $k_j \in \mathcal{M}(N)$ pairs with $N - k_j$ when the pairing convention is defined.

<!-- id: DEF-13.2-NORMALIZED-OPERATORS | register: proposed-construction | status: false-as-stated | provenance: original | depends: 13.1 -->
**Definition 13.2 (Normalized Creation and Annihilation Operators, proposed; singular as stated).** For each $k_j \in \mathcal{M}(N)$ the legacy formula was:
$$
a_j \;=\; \frac{L_{N-k_j}}{\sqrt{(c/12)(k_j^3 - k_j)}}, \qquad a_j^\dagger \;=\; \frac{L_{k_j}}{\sqrt{(c/12)(k_j^3 - k_j)}}.
$$

**v3.2.0 singularity note:** the denominator $k_j^3-k_j$ vanishes at $k_j=1$, and $1 \in \mathcal{M}(720)$. Therefore this normalization is singular as stated and cannot support an active CCR theorem.

<!-- id: THM-13.3-CCR | register: open-dependency | status: open | provenance: original | depends: 12.2, 12.4 -->
**Open Dependency 13.3 (Canonical Commutation Relations, not active).** The proposed normalized operators would have to satisfy
$$
[a_j, a_k^\dagger] \;=\; \delta_{jk} C, \qquad [a_j, a_k] \;=\; [a_j^\dagger, a_k^\dagger] \;=\; 0
$$
for all $j, k \in \{1, \ldots, 96\}$.

*Legacy proof sketch, not active.* Direct substitution into the proposed Heisenberg bracket (Open Dependency 12.4) would be required. The cross-bracket argument also depends on quotient structure beyond the active parity arithmetic. $\square$

<!-- id: RMK-13.4-SUMSET-ROLE | register: research-history | status: historical-provisional | provenance: original | depends: 12.2, 13.3 -->
**Remark 13.4 (Role of the Sumset Obstruction, historical/provisional).** The vanishing of all off-diagonal brackets is a direct consequence of $(U + U) \cap U = \emptyset$. Without this arithmetic constraint, cross-mode couplings would arise, and the algebra would not be Heisenberg. The evenness of $K(720)$-sums — forced by $2 \mid 720$ — is the mechanism that decouples the $96$ modes. The CCR inheritance claim is not active in v3.2.0 pending repair of the quotient and normalization.

<a name="kernel-L2454"></a>

### II.22.2 The Fock space

<!-- id: DEF-13.5-COPRIME-FOCK-SPACE | register: proposed-construction | status: research-proposal | provenance: original | depends: 13.3 -->
**Definition 13.5 (Coprime Fock Space, proposed construction).** Let $w_1, \ldots, w_{96}$ be formal variables indexed by $\mathcal{M}(720)$. The Fock space is the symmetric algebra
$$
\mathcal{F}(N) \;=\; \mathbb{C}[w_1, \ldots, w_{96}]
$$
with $a_j^\dagger \mapsto w_j \cdot$ and $a_j \mapsto \partial/\partial w_j$. The vacuum state is $|0\rangle = 1 \in \mathcal{F}(N)$.

<!-- id: THM-13.6-STONE-VON-NEUMANN | register: open-dependency | status: open | provenance: classical | depends: 13.3, 13.5, 13.7 -->
**Open Dependency 13.6 (Stone–von Neumann at Factorial Level, not active).** No Stone–von Neumann conclusion is invoked in v3.2.0 because the Heisenberg algebra and representation hypotheses have not been established for this branch.

<!-- id: RMK-13.7-BARGMANN-FOCK | register: research-history | status: historical-provisional | provenance: classical | depends: 13.5, 13.6 -->
**Remark 13.7 (Bargmann–Fock realization, proposed/historical).** This is the Bargmann–Fock realization [Foc32, Bar61]. The polynomial $w_1^{n_1} \cdots w_{96}^{n_{96}}$ represents the state with $n_j$ excitations in mode $k_j$.

<a name="kernel-L2469"></a>

### II.22.3 Signal-to-state map

<!-- id: DEF-13.8-COPRIME-AMPLITUDE | register: proposed-construction | status: research-proposal | provenance: original | depends: 13.1 -->
**Definition 13.8 (Coprime Amplitude, proposed).** For signal $x[t]$ of length $L$ and coprime mode $k_j$, the displayed finite sum is a discrete-time Fourier transform evaluated at frequency $k_j/N$; it is a standard length-$L$ DFT bin only when $Lk_j/N$ is an integer modulo $L$. Its interpretation as a mode projection requires a declared sampling period and inner product:
$$
\alpha_j(x) \;=\; \frac{1}{L} \widehat{X}(k_j/N), \qquad \widehat{X}(f) \;=\; \sum_{t=0}^{L-1} x[t] e^{-2\pi i f t}.
$$

<!-- id: DEF-13.9-COHERENT-STATE | register: proposed-construction | status: research-proposal | provenance: original | depends: 13.5, 13.8 -->
**Definition 13.9 (Coherent State Encoding, proposed; restricted).** The exponential is generally an infinite series, so its formal target is the completion $\widehat{\mathcal F}(N)=\mathbb C[[w_1,\ldots,w_{96}]]$, not the polynomial algebra $\mathcal F(N)$; a Hilbert/Bargmann target would additionally require a norm and convergence proof. Thus the proposed formal map is $\Phi_{+1}:\ell^2(\mathbb Z_L)\to\widehat{\mathcal F}(N)$:
$$
|x\rangle \;=\; \exp\!\left(\sum_{j=1}^{96} \alpha_j(x) a_j^\dagger\right) |0\rangle.
$$
The map is at most a proposed encoding of the coprime-mode subspace; signals differing in non-coprime harmonics map to the same state, so it is not a general signal encoding.

<!-- id: RMK-13.10-ALPHA-PARAMETER-RELATION | register: research-history | status: historical-provisional | provenance: original | depends: 5.1, 5.2, 13.9 -->
**Remark 13.10 (Relation to $\alpha$-Parameter, historical/provisional).** The amplitude exponent $\alpha$ (Part II / II.7 Definition 5.1) was proposed to govern the *scale* of the encoding: $\alpha = +1$ forward (amplitudes $N \alpha_j$), $\alpha = 0$ kernel (unit amplitude), $\alpha = -1$ inverse ($\alpha_j / N$). The transform duality $Z(s; +1) \cdot Z(s; -1) = |Z(s; 0)|^2$ would become the coherent-state identity $\langle x; -1 | x; +1 \rangle = \|x; 0\|^2$ only after the coherent-state construction is supplied.

<a name="kernel-L2487"></a>

### II.22.4 Subspace energy as number operator

<!-- id: DEF-13.11-MODE-NUMBER-OPERATOR | register: proposed-construction | status: research-proposal | provenance: original | depends: 13.2, 13.5 -->
**Definition 13.11 (Mode Number Operator, proposed construction).** In the legacy branch, $\hat{n}_j = a_j^\dagger a_j$ and $\hat{N}_{\mathrm{cop}} = \sum_{j=1}^{96} \hat{n}_j$. This is not active until the proposed operators and Fock construction are supplied.

<!-- id: THM-13.12-E_Q-AS-NUMBER-OPERATOR | register: open-dependency | status: open | provenance: original | depends: DEF-ENERGY-FULL, 13.5, 13.11 -->
**Open Dependency 13.12 ($E_q$ as Number Operator, not active).** The legacy claim attempted to identify top-conductor energy with total coprime occupation:
$$
E_N^{\mathrm{full}}(x) \;\stackrel{?}{=}\; \langle x | \hat{N}_{\mathrm{cop}} | x \rangle \;=\; \sum_{j=1}^{96} |\alpha_j(x)|^2.
$$
This is research-only: $E_N^{\mathrm{full}}$ and $E_N^{\mathrm{line}}$ must be distinguished, and the proposed Fock representation is not established.

<!-- id: COR-13.13-DIVISOR-AS-FOCK-GRADING | register: superseded | status: superseded-as-stated | provenance: original | depends: DEF-ENERGY-FULL, 13.12 -->
**Superseded Statement 13.13 (Divisor Decomposition as Fock Grading, not active).** The active Parseval decomposition is $\sum_{q \mid N} E_q^{\mathrm{full}}(x)=\|x\|^2$ in $H_{\mathrm{harm}}(N)$. Translating it into a Fock-space grading requires a future Fock construction and is not established here.

<a name="kernel-L2502"></a>

### II.22.5 The pipeline as Fock-space operations

<!-- id: DEF-13.14-PINCH-PROJECTION | register: proposed-construction | status: research-proposal | provenance: original | depends: 13.5 -->
**Definition 13.14 (Pinch Projection, proposed construction).** A pinch point at $s_* = N(k + 1/2)$ corresponds to the envelope zero where all energy resides in the clinamen channel. The legacy branch proposed a pinch projector $\Pi_{\mathrm{pinch}}$ acting on a Fock space by projecting onto the clinamen sector; that Fock-space action is not active in v3.2.0.

<!-- id: THM-13.15-UNITARITY-LIFTING | register: open-dependency | status: open | provenance: original | depends: 4.6, 13.5, 13.14 -->
**Open Dependency 13.15 (Unitarity Lifting, not active).** The legacy claim asserted that the Vernier unitarity identity (Part II / II.6 Thm 4.6) lifts to Fock space: the per-mode energy partition decomposes as
$$
|\alpha_j|^2 \;=\; |\alpha_j^{(Z)}|^2 + |\alpha_j^{(C)}|^2
$$
with $|\alpha_j^{(C)}|^2 = |\alpha_j|^2 \sin^2(\pi k_j / N)$ in the clinamen sector. The total identity $|Z|^2 + |C|^2 = 4$ holds.

<!-- id: RMK-13.16-WHY-FOCK | register: research-history | status: historical-provisional | provenance: original | depends: none -->
**Remark 13.16 (Why the Fock Proposal Was Considered, historical/interpretive).** The legacy branch proposed that the pipeline could inherit representation-theoretic guarantees. In v3.2.0 those guarantees are not active: Stone–von Neumann, number-operator structure, and monoidal lift all depend on unrepaired branch claims.

<a name="kernel-L2517"></a>

### II.22.6 Monoidal structure in Fock space

<!-- id: THM-13.17-COHERENT-STATE-TENSOR-PRODUCT | register: open-dependency | status: open | provenance: original | depends: 11.3, 13.5, 13.9 -->
**Open Dependency 13.17 (Coherent State Tensor Product, not active).** The legacy claim asserted that the monoidal functor property (Part II / II.20 Thm 11.3) lifts to Fock space: for concatenated signals $x \otimes x'$,
$$
|x \otimes x'\rangle \;=\; |x\rangle \otimes |x'\rangle.
$$
This inherits the downgraded monoidal/window claim and is not active in v3.2.0.

<!-- id: RMK-13.18-FOURIER-FOCK-CONTRAST | register: remark | status: interpretive | provenance: original | depends: none -->
**Remark 13.18 (Contrast with Fourier–Fock, historical/provisional).** In standard QFT, the Fock space is built from plane-wave modes $e^{ikx}$ with continuous rotational symmetry. The legacy FVLT branch proposed a Fock space built from coprime harmonics $e^{2\pi i k t/N}$ with discrete multiplicative symmetry. The contrast remains a historical research prompt; no FVLT Fock construction is active in v3.2.0.

<a name="kernel-L2529"></a>

### II.22.7 Primorial classification in Fock space

<!-- id: THM-13.19-OCCUPANCY-REGIME | register: research-proposal | status: research | provenance: original | depends: 8.8, 13.5 -->
**Research Proposal 13.19 (Occupancy Regime Classification, not active).** For operating shell $N$ with primorial sampling $M = \prod B$, the coprime sector occupancy varies inversely with $|\Sigma(M, N)|$. Geometric richness correlates with coprime compression efficiency; arithmetic richness correlates with divisor-layer diagnostics.

<!-- id: RMK-13.20-FOCK-DUALITY | register: research-history | status: historical-provisional | provenance: original | depends: 8.8 -->
**Remark 13.20 (Geometric–Arithmetic Inversion as Fock Duality, research/historical).** The legacy branch proposed reading Thm 8.8(b) (a source label with no item in this kernel) — the inverse correlation between geometric coverage and arithmetic resolution — as a statement about which sector of a Fock space carries energy versus how finely that sector is internally structured. This remains a historical research prompt, not an active energy-conservation or Fock-duality theorem.

<!-- id: RMK-13.21-PRACTICAL-DIAGNOSTIC | register: research-history | status: historical-provisional | provenance: original | depends: none -->
**Remark 13.21 (Practical Diagnostic, research/historical).** The legacy diagnostic proposal was to compute $\Sigma(M, N)$ from $\gcd(M, N)$, read off the geometric class, and determine before any Fock computation whether a coprime compressor or the full divisor decomposition is the appropriate tool. The non-Fock geometric-class readout remains separately governed by its active kernel loci.

<a name="kernel-L2540"></a>

### II.22.8 Dual Fock space and mode embedding

<!-- id: DEF-13.22-DUAL-FOCK-SPACE | register: proposed-construction | status: research-proposal | provenance: original | depends: 13.5, 13.1 -->
**Definition 13.22 (Dual Fock Space, proposed construction).** For the generator product $\mathrm{Pr} = 1001$, the legacy branch proposed an analogous dual Fock space on the dual coprime mode set $\mathcal{M}(1001)$ with $|\mathcal{M}(1001)| = \varphi(1001)/2 = 360$. The paired-mode count is active arithmetic; the dual Fock construction is not active.

<!-- id: THM-13.23-MODE-EMBEDDING | register: false-as-stated | status: superseded-as-stated | provenance: original | depends: none -->
**False-as-Stated Claim 13.23 (Mode Embedding, superseded).** The active arithmetic counts are $\varphi(720)=192$ with paired modes $96$, $\varphi(1001)=720$ with paired modes $360$, and $\varphi(720720)=138240$ with paired modes $69120$. The legacy 192-count assertion for $K(720720)$ is false and is not active; the exact superseded wording is preserved in the bibliography history layer.

<!-- id: RMK-13.24-INTERPRETATION | register: research-history | status: historical-provisional | provenance: original | depends: none -->
**Remark 13.24 (Interpretation, superseded/provisional).** The legacy $96$-mode operational story is a 720-local proposal, not a statement about the full $720720$ top-conductor mode set. Any future comparison with the complement's $360$ paired modes must account for $69120$ paired modes at $720720$; the old $264$ interaction-mode narrative is superseded. The torus-walk readings at $t_2 = 720$ or $t_2 = 1001$ are preserved as historical prompts, not active Fock-space conclusions.

<!-- id: RMK-13.25-DUAL-CONSERVATION | register: research-history | status: historical-provisional | provenance: original | depends: 13.22, 13.23 -->
**Remark 13.25 (Dual Conservation, research/historical).** The proposed Fock spaces $\mathcal{F}(720)$ and $\mathcal{F}^\vee(1001)$ do not carry an active Stone–von Neumann result in this baseline. The CRT factorization $c_{720720}(s) = c_{720}(s) \cdot c_{1001}(s)$ (Thm 8.19) remains an active Ramanujan-sum fact outside this branch. The proposed one-particle inventories contain $96 + 360 = 456$ paired mode labels. No finite Fock-space dimension is inferred.

<a name="kernel-L2554"></a>

### Legacy summary of identifications (non-normative)

| FVLT Object | Legacy Fock-space proposal |
|---|---|
| Coprime Heisenberg algebra $\mathfrak{h}_N$ | CCR algebra (Thm 13.3) |
| Coherent state encoding $\Phi_{+1}$ | Bargmann–Fock map (Def 13.9, Rmk 13.7) |
| Subspace energy $E_q^{\mathrm{full}}(x)$ | proposed number-operator expectation (legacy Thm 13.12; not active) |
| Divisor decomposition | proposed Fock-space grading (legacy Cor 13.13; not active) |
| Pinch projection | Clinamen-sector projector (Def 13.14) |
| Vernier unitarity | Per-mode partition (Thm 13.15) |
| Monoidal functor | Coherent tensor product (Thm 13.17) |
| Dual generator structure | Dual Fock space $\mathcal{F}^\vee(\mathrm{Pr})$ (Def 13.22, Rmk 13.25) |

<a name="kernel-L2567"></a>

## II.23 Measurement Instrument

**Source:** v3.1.7 (measurement-layer precipitation, 2026-05-20 session). Predecessor anchors: Rmk 1.5b (Coordinate vs Closure-of-Description Substrate, Part II / II.2 + Part II / II.19); Rmk 1.5c (Same Divisor, Two Readouts, Part II / II.3); Rmk 1.6b (Three Observation Contexts, Part II / II.19); §5.4 (Geometry vs Measurement, Part II / II.9); II.5 (Vernier interference system); III.11 (Goldbach resonance atlas); ALG-1, ALG-2, ALG-3 (Part VII / VII.2).
**v3.0 location:** Part II / II.23 (new in v3.1.7).
**Status:** definitional / unconditional / interpretive / empirical (per-block).

The measurement instrument names the operational layer between the substrate (Parts I–V) and applications (Part VI). The substrate fixes what is measurable; the instrument names how measurements are taken and scored. Rmk 1.5b / Rmk 1.6b distinguish coordinate, closure, and description substrates with their respective observation contexts; §5.4 distinguishes the geometry register from the measurement register. II.23 sits in the measurement register, in the third observation context (Rmk 1.6b): instruments applied to data over a declared operating shell, with $\mathrm{Div}(720)$ only as the worked 720-shell instance.

<a name="kernel-L2575"></a>

### II.23.1 Measurement primitives

<!-- id: DEF-II.23.1-MEASUREMENT-PRIMITIVES | register: definitional | status: definitional | provenance: original | depends: II.4, II.8, II.13 -->
**Definition II.23.1 (Measurement primitives, v3.1.7, corrected operational scope).** Let $x$ be a sampled signal and let an instrument declare a common ordered sample set $s=0,\ldots,T$, windows, normalization, and three complex feature maps $y_q(s)=F_{q,w_s}(x)$ for $q\in\{N-1,N,N+1\}$. The classical Ramanujan sum $c_q(t)$ is a function of an integer index $t$; $F_{q,w_s}$ must specify how the signal is paired with such a kernel, especially for $q=N\pm1$ which generally do not divide $N$. The following formulas are defined for the declared feature trajectory $y(s)=(y_{N-1}(s),y_N(s),y_{N+1}(s))$; without that operator they are protocol placeholders rather than numerical invariants of an arbitrary signal.

**(i) Spine adherence γ.** Given the declared finite feature trajectory $y(s)$ and Euclidean norm on $\mathbb C^3$, let $\pi_W$ project onto the two wall coordinates $q=N\pm1$. Define wall-projected path length divided by full path length:
$$
\gamma(x) \;=\; \frac{\sum_{s=0}^{T-1}\|\pi_W(y(s+1)-y(s))\|_2}{\sum_{s=0}^{T-1}\|y(s+1)-y(s)\|_2}.
$$
Set $\gamma=0$ by convention for a constant trajectory (zero total length). Otherwise $0\le\gamma\le1$ by projection contraction. High/low values describe relative wall-coordinate motion in this declared feature space; a Möbius-class interpretation requires the separate class assignment below.

**(ii) Trilattice entropy $H_T$.** Shannon entropy of the trilattice Möbius distribution. With $\mu$-class counts $n_- = |\{i : \mu = -1\}|$, $n_0 = |\{i : \mu = 0\}|$, $n_+ = |\{i : \mu = +1\}|$, total $T = n_- + n_0 + n_+$:
$$
H_T(x) \;=\; -\sum_{c \in \{-, 0, +\}} \frac{n_c}{T} \log_2 \frac{n_c}{T}.
$$
Range $H_T \in [0, \log_2 3]$. $H_T = 0$ = perfect locking to one μ-class; $H_T = \log_2 3$ = uniform across three classes.

**(iii) Harmonic Contrast.** For trilattice $(N-1, N, N+1)$, the totient-ratio
$$
\mathrm{HC}(N) \;=\; \frac{\varphi(N-1) + \varphi(N+1)}{2\,\varphi(N)}.
$$
HC reads how much room the composite center $N$ makes for the walls $N \pm 1$. Values: $\mathrm{HC}(30) = 29/8 = 3.625$ (wide channel, primorial center); $\mathrm{HC}(38) = 5/3 \approx 1.667$ (narrow channel). HC is a structural property of $N$ independent of the data $x$; it sets the measurement-quality envelope at that shell.

**(iv) Time arrow $\Delta|c|$.** Discrete derivative of channel magnitude across step:
$$
\Delta|c|(s) \;=\; |y_N(s+1)|-|y_N(s)|.
$$
$\Delta|c| > 0$ = channel accumulating energy; $\Delta|c| < 0$ = releasing. Sign-pattern over $s$ is the local time arrow at the central channel.

**(v) μ-class assignment.** For each signal index $s$, assign the dominant Ramanujan sum among $\{c_{N-1}(x), c_N(x), c_{N+1}(x)\}$:
$$
\mu\text{-class}(s) \;=\; \mathrm{tie}_{\min}\arg\max_{q \in \{N-1,N,N+1\}}|y_q(s)|.
$$
The argmax returns a channel index, not a Möbius value. Use a declared deterministic tie rule (for example, the least $q$ among maximizers) to partition observations by channel $q\in\{N-1,N,N+1\}$. If $\mu$-class counts $(n_-,n_0,n_+)$ are wanted for the entropy above, aggregate those selected channels by their actual $\mu(q)$; the resulting counts need not equal the three channel counts. The readout also requires an explicitly declared signal-to-channel operator and window when $q=N\pm1$ does not divide $N$.

These five primitives are the operational scoring layer for any signal $x$ passed through the FVLT instrument at shell $N$. They are definitional, not theorem-bearing.

<a name="kernel-L2612"></a>

### II.23.2 Vernier conjugate-pair lemma

<!-- id: LEM-II.23.2-VERNIER-CONJUGATE-PAIR | register: proved | status: unconditional | provenance: original | depends: II.5 -->
**Lemma II.23.2 (Vernier Conjugate-Pair Lemma, v3.1.7, new, unconditional).** Let $n_3 \geq 2$ be an integer, let $t_1 \in \mathbb{Z}$ and $t_2 \in \mathbb{R}$, and let $r > 0$. Define gearbox indices
$$
k_1 \;=\; n_3 t_1 - t_2, \qquad k_2 \;=\; n_3 t_1 + t_2,
$$
and associated phasors
$$
z_j(s) \;=\; r \cdot e^{i k_j s \pi / n_3}, \qquad j \in \{1, 2\}, \quad s \in \mathbb{R}.
$$
Then at every integer $s$:
$$
z_2(s) \;=\; \overline{z_1(s)}.
$$
The two phasors are exact complex conjugates at every integer signal index.

*Proof.* Compute
$$
z_1(s) \;=\; r \cdot \exp\!\left(i \cdot (n_3 t_1 - t_2) \cdot \frac{s \pi}{n_3}\right) \;=\; r \cdot e^{i s t_1 \pi} \cdot e^{-i s t_2 \pi / n_3}.
$$
At integer $s$ with integer $t_1$, the product $s t_1$ is an integer, so $e^{i s t_1 \pi} = (-1)^{s t_1} \in \{+1, -1\} \subset \mathbb{R}$. Therefore
$$
z_1(s) \;=\; r \cdot (-1)^{s t_1} \cdot e^{-i s t_2 \pi / n_3}.
$$
By identical computation,
$$
z_2(s) \;=\; r \cdot (-1)^{s t_1} \cdot e^{+i s t_2 \pi / n_3} \;=\; \overline{z_1(s)}. \qquad \square
$$

**Corollary II.23.2.1 (Q-residual collapse).** At every integer signal index $s$ with integer $t_1$, the imaginary parts of the gearbox pair sum to zero:
$$
\Im(z_1(s)) + \Im(z_2(s)) \;=\; 0.
$$
More generally, for arbitrary real $s$,
$$
\Im(z_1(s)) + \Im(z_2(s)) \;=\; 2r \sin(s t_1 \pi) \cos(s t_2 \pi / n_3),
$$
which vanishes whenever $s t_1 \in \mathbb{Z}$.

<!-- id: RMK-II.23.2a-RELATION-TO-II.5 | register: remark | status: interpretive | provenance: original | depends: II.5, II.23.2 -->
**Remark II.23.2a (Relation to II.5, v3.1.7, new, interpretive).** Part II / II.5 already states the integer-spin symmetry $\Im(z_1 + z_2) = 0$ for the $(N-1, N+1)$ gearbox — i.e., the $t_1 = t_2 = 1$ reduction — and identifies the $(n_3 t_1 \pm t_2)$ two-parameter family as exposed by FVLT Fourier instrumentation. Lemma II.23.2 generalizes the integer-spin imaginary-part symmetry to the **exact conjugate-pair identity** at all integer $t_1$ and arbitrary real $t_2$, $n_3$, $r$. The $(t_1, t_2)$ range extension to $[-100, +100]$ in `fvlt_fourier_final.html` activates the gearbox-moving factorization-search mode that was previously locked into the small-wedge polygon-trace regime by the $[0, 10]$ range — same formula, expanded resolution.

<!-- id: RMK-II.23.2b-TWO-LAYERS | register: remark | status: interpretive | provenance: original | depends: II.23.2, II.23.3 -->
**Remark II.23.2b (Two layers visible in 3D, one in 2D, v3.1.7, new, interpretive).** The Q-residual collapse (Cor II.23.2.1) is a property of the gearbox formula alone — structurally invariant to the arithmetic content (primality, totient, Möbius value) at the walls $N \pm 1$. It is the **gearbox layer** of the Vernier instrument. Everything that distinguishes defended from leaky configurations (II.23.3) lives at the arithmetic-content layer that rides on top of the gearbox layer. The 2D Vernier projection surfaces only the gearbox layer; the 3D Ramanujan helix renderer surfaces both (II.23.3 geometric reading). The instrument is a differential instrument in the sense of detecting arithmetic-content difference against a guaranteed-conjugate-pair geometric mirror.

<!-- id: COR-II.23.2.2-PAIRED-VERNIER-ALIGNMENT-LOCUS | register: proved | status: unconditional | provenance: original | depends: II.23.2 -->
**Corollary II.23.2.2 (Paired Vernier Alignment Locus).**
In the paired Vernier gearbox
$$z_1 = r\,e^{i(n_3 t_1 - t_2)s\pi/n_3}, \qquad z_2 = r\,e^{i(n_3 t_1 + t_2)s\pi/n_3},$$
with $n_3 > 0$, $r$ real and nonzero, and $t_2 \neq 0$, put $A = t_1 s\pi$ and
$B = t_2 s\pi / n_3$, so that $\theta_1 = A - B$ and $\theta_2 = A + B$. Then:

**(i) (Factorization.)** $\mathrm{Im}(z_1 + z_2) = 2r \sin(A)\cos(B)$.

**(ii) (Exact conjugacy locus.)** $z_2 = \bar z_1 \iff e^{2iA} = 1 \iff t_1 s \in \mathbb{Z}$.
The equivalence uses $r \neq 0$; at $r = 0$ conjugacy holds vacuously
(degenerate disappearance branch, not a structural readout).

**(iii) (Containment.)** Conjugacy implies Q-residual collapse
$\mathrm{Im}(z_1 + z_2) = 0$ — the $\sin$ branch $\sin A = 0$.

**(iv) (Roots-of-unity taxonomy.)** In the nondegenerate scope above,
$$\mathrm{Im}(z_1+z_2)=0 \iff e^{2iA}=1 \ \text{or}\ e^{2iB}=-1.$$
Thus Q-residual collapse is a doubled-phase roots-of-unity test: the alignment
branch hits the trivial root $1$ on the doubled alignment phase and gives
conjugacy; the spread branch hits $\zeta_2=-1$ on the doubled spread phase
and gives cancellation without conjugacy unless it also lies on the alignment
lattice.

**(v) (Properness by witness.)** The containment is proper: the $\cos$ branch
$\cos B = 0$ cancels without pairing. Normalized canonical-parameter witness
$(n_3, t_1, t_2, s, r) = (3, 1, 1, 3/2, 1)$: $\mathrm{Im}(z_1 + z_2) = 0$ while
$|z_2 - \bar z_1| = 2$. More generally, for real nonzero $r$, this witness has
$|z_2 - \bar z_1| = 2|r|$. The witness family persists at the rim:
$(721, 1, 1, 721/2, 1)$ at $n_1 = 6$.

**(vi) (Parity absorption at the canonical reference.)** At $t_1 = t_2 = 1$ the
$\cos$-branch points are $s = n_3(2k+1)/2$, $k \in \mathbb{Z}$. For even $n_3$
these are integers, hence on the alignment lattice: the Q-residual zero locus
and the conjugacy locus coincide on even-$n_3$ slices. For odd $n_3$ they are
half-odd and off-lattice, with $\sin A = \pm 1$: properness is a parity
phenomenon at the canonical reference. In the roots-of-unity language, parity decides
whether the $\zeta_2$ spread-phase hit is absorbed into the $1$ alignment-phase
lattice or remains a genuine off-lattice Q-zero.

*Proof.* $\theta_1 + \theta_2 = 2A$, so $z_2 = \bar z_1 \iff e^{i\theta_2} =
e^{-i\theta_1} \iff e^{i(\theta_1+\theta_2)} = 1 \iff e^{2iA} = 1 \iff
2t_1 s\pi \in 2\pi\mathbb{Z} \iff t_1 s \in \mathbb{Z}$, using $r \neq 0$ to
cancel the modulus. (i) is the product-to-sum identity
$\sin(A-B) + \sin(A+B) = 2\sin A \cos B$. Since $r \neq 0$, (i) vanishes
iff $\sin A = 0$ or $\cos B = 0$; equivalently, $\sin A = 0 \iff e^{2iA}=1$
and $\cos B = 0 \iff e^{2iB}=-1$; this proves (iv). (iii) is immediate
from (i)–(ii). For (v), at $(3,1,1,3/2)$: $A = 3\pi/2$, $B = \pi/2$, so $\cos B = 0$ and
$e^{2iA} = e^{3i\pi} = -1 \neq 1$; and in general $|z_2 - \bar z_1| =
|r|\,|e^{2iA} - 1| = 2|r|\,|\sin A|$, which equals $2|r|$ at every odd-$n_3$
canonical witness since $A$ is there a half-odd multiple of $\pi$. For (vi):
$t_1 s = n_3(2k+1)/2 \in \mathbb{Z} \iff 2 \mid n_3$. $\square$

**Scope relation.** Lemma II.23.2's recorded scope — integer $s$, integer $t_1$,
real $t_2$ — is the specialization of (ii) via $s \in \mathbb{Z},\, t_1 \in
\mathbb{Z} \Rightarrow t_1 s \in \mathbb{Z}$. This corollary promotes the
instrument's docstring condition $t_1 \cdot s \in \mathbb{Z}$ to kernel
strength. It is entered as a **gated scope extension**: the program carried
the stronger statement; the kernel did not, and does not retro-claim it as
having been resident at full strength.

**Register discipline.** This corollary uses the current roots-of-unity register
discipline: $s$, $t_1s$, and $t_2s/n_3$ are numeric / integrality conditions;
$\pi$ appears only as period normalization; no degree measure is introduced.


<!-- id: RMK-II.23.2c-TWO-COLLAPSE-REGISTERS | register: remark | status: unconditional + interpretive | provenance: original | depends: II.23.2, II.23.2.1, II.23.2.2, II.5a, ALG-1 -->
**Remark II.23.2c (Two Collapse Registers).**
The term *collapse* is register-sensitive.

**Q-residual collapse** means the vanishing of $|\mathrm{Im}(z_1 + z_2)|$
in the paired Vernier gearbox. On the conjugate-pair branch this is caused by
the alignment condition $t_1 s \in \mathbb{Z}$ (Cor II.23.2.2(ii)); in the
canonical $t_1 = 1$ reference this is the integer-spin readout. Cancellation
is not identical with conjugacy: the $\cos$ branch $\cos(t_2 s\pi/n_3) = 0$
also gives Q-residual zero without pairing (Cor II.23.2.2(v)), so off-lattice
Q-zeros must not be read as conjugate-pair witnesses. At the canonical
reference these off-lattice Q-zeros occur only at odd $n_3$ (half-odd $s$);
at even $n_3$ the $\cos$ branch is absorbed into the alignment lattice
(Cor II.23.2.2(vi)).

**Divisor-contact readout** is separate: it asks when an individual phasor
lands on the real axis. In the integer scan register this gives
$n_3 \mid t_2 s$; at the canonical reference $t_1 = t_2 = 1$ it specializes
to $n_3 \mid s$, so the readable finite atom is $\mathrm{Div}(s)$
(Rmk II.5a, ALG-1). The integer scan never meets the $\cos$ branch's
off-lattice points; the continuous Q-residual readout does.

Thus before readout, an atom is an $s$-indexed phase potential inside a
bounded factorial shell: $s$ fixes the atom's identity, while
existence-as-readable-set is readout-relative. At $s = 0$, selection vanishes
and the bounded shell returns all admissible $n_3$; at $n_3 \leq 0$ there is
no phasor object — the denominator container is outside the phasor domain;
the instrument's null-return guard implements the exclusion.

<a name="kernel-L2753"></a>

### II.23.3 Bracket classification taxonomy

<!-- id: DEF-II.23.3-BRACKET-TAXONOMY | register: definitional | status: definitional | provenance: original | depends: II.23.1 -->
**Definition II.23.3 (Bracket classification, v3.1.7, new).** At any even $N \geq 4$, the trilattice walls $N - 1$ and $N + 1$ are both odd. Define the *bracket class* of the trilattice $(N-1, N, N+1)$ by the primality of the walls:

- **TWIN** — both $N - 1$ and $N + 1$ are prime (defended channel);
- **LEFT_PRIME** — $N - 1$ prime, $N + 1$ composite (leaky bracket, left wall defended);
- **RIGHT_PRIME** — $N + 1$ prime, $N - 1$ composite (leaky bracket, right wall defended);
- **NULL** — neither wall prime (no defense).

The taxonomy is a partition of even $N \geq 4$.

<!-- id: RMK-II.23.3a-MOD-4-WALLS | register: proved | status: unconditional | provenance: original | depends: II.23.3 -->
**Remark II.23.3a (Mod-4 conjugate pairing of walls, v3.1.7, new, unconditional).** For every even $N$, the walls $N - 1$ and $N + 1$ are odd integers differing by $2$, hence sit in opposite mod-$4$ classes:
- If $N \equiv 0 \pmod 4$, then $N - 1 \equiv 3$ and $N + 1 \equiv 1 \pmod 4$.
- If $N \equiv 2 \pmod 4$, then $N - 1 \equiv 1$ and $N + 1 \equiv 3 \pmod 4$.

The mod-$4$ conjugate-pair structure is therefore a property of even $N$ alone, *independent of primality*. The bracket class determines how much of the structure is **populated**: TWIN realizes the mod-$4$ conjugate pair on both sides; LEFT_PRIME / RIGHT_PRIME populates one side only; NULL populates neither.

<a name="kernel-L2772"></a>

### II.23.4 Chebyshev-cell interpretation

<!-- id: RMK-II.23.4-CHEBYSHEV-CELL | register: remark | status: interpretive | provenance: original | depends: II.23.3, III.11 -->
**Remark II.23.4 (Chebyshev-cell reading of the bracket taxonomy, v3.1.7, new, interpretive).** Chebyshev's bias is the observation that among small primes, more lie in residue class $3 \pmod 4$ than in class $1 \pmod 4$ — a fact governed by the zeros of the Dirichlet $L$-function $L(s, \chi_4)$, the simplest non-trivial Dirichlet character. The bias is not a fact about primes in any unmediated sense; it is a fact about primes as **read through the specific Fourier instrument at $q = 4$**.

By Rmk II.23.3a, every trilattice at even $N$ has its walls in opposite mod-$4$ classes. For TWIN brackets with $N - 1 \equiv 1, N + 1 \equiv 3 \pmod 4$ (or the reverse), both poles of the $q=4$ Dirichlet decomposition are realized at the local cell $(N-1, N, N+1)$. The bracket taxonomy reads as **localized observational quality of the $q=4$ prime race**:

- **TWIN** = clean Chebyshev observation point (both poles populated, mod-$4$ conjugate pair fully realized);
- **LEFT_PRIME / RIGHT_PRIME** = degraded observation (only one pole populated, conjugate-pair geometry intact but observation single-sided);
- **NULL** = geometry intact, no observation.

The pattern of TWIN / LEFT / RIGHT / NULL brackets along the $N$-axis is the *spatial form of the Chebyshev race itself*: a sequence of localized cells of varying observational quality. The Harmonic Contrast formula (II.23.1.iii) supplies the **quality metric** for each cell — how much room the composite center makes for the prime walls when they exist.

This recasts the framework's role: FVLT does not analyze arithmetic progressions $\{n : n \equiv a \pmod q\}$; it is the geometric form of the instrument that makes them visible. The indicator $\mathbf{1}_{n \equiv a \pmod q}$ for $a$ coprime to $q$ is exactly $(1/\varphi(q)) \sum_\chi \overline{\chi(a)} \chi(n)$ — a sum of Dirichlet characters. Set-theoretically the residue classes exist regardless; analytically, they become visible to counting only through the Fourier representation. The kernel's character / supercharacter machinery (II.2, II.8) is the same kind of Fourier instrument operating at fixed finite $N$. $\mathrm{Div}(720)$ is what the Fourier instrument reads when asked what arithmetic progressions are visible at this resolution.

<a name="kernel-L2787"></a>

### II.23.5 Goldbach–Arnold-tongue layer

<!-- id: RMK-II.23.5-ARNOLD-TONGUE | register: remark | status: interpretive | provenance: original | depends: III.11, II.23.2 -->
**Remark II.23.5 (Arnold-tongue reading of Goldbach pairs, interpretive).** For even $N\geq4$, a Goldbach pair $\{p,q\}$ with $p+q=N$ provides two prime-indexed inputs. The measurement picture models a possible phase-locked region near $p/N$ with approximate width $1/\sqrt{pq}$; this is a modeling convention, not a consequence of Theorem 6.2, whose cross-channel purity claim is open in Part III / III.11. No signal coherence follows from pair existence alone.

This is the **Arnold-tongue reading** of the Goldbach atlas. In the dynamical systems literature, Arnold tongues are phase-locked regions in parameter space; here the parameter is rational $p/N$ and the tongues are seeded by Goldbach pairs. Tongue occupancy gives an operational, interpretive classification of data:

- A signal whose energy concentrates in one tongue is locked to a specific Goldbach pair.
- A signal whose energy spreads across many tongues is broadly Goldbach-coherent.
- A signal whose energy avoids tongues is Goldbach-incoherent at the operating shell.

The Arnold-tongue reading is interpretive — it is a measurement-level perception that bridges III.11's substrate-level resonant-pair definition to the operational scoring of data. The width $1/\sqrt{pq}$ is a model estimate (geometric mean of $1/p$ and $1/q$ channel widths from II.8); a sharper width analysis is open. See open problems, Part VII / VII.7.

<!-- id: RMK-II.23.5a-GOLDBACH-COMPLEMENT-AS-CONJUGATION | register: remark | status: unconditional (orbit identity) + conditional-on-Goldbach (prime fiber) | provenance: adapted (classical cyclotomic conjugation identity) over original (FVLT seating, (N,1,p,2) specialization, sigma_{-1}-orbit reading, prime-filter split) | depends: II.23.2, II.23.3a, II.23.5, III.11, 9.3b -->
**Remark II.23.5a (Goldbach complement as cyclotomic conjugation; prime-selected σ₋₁-orbits in μ_N, new).**

Let $N \ge 2$, let $\zeta_N = e^{2\pi i/N}$, and let $C_N : t \mapsto N - t$ be the additive-complement involution on $\mathbb{Z}/N\mathbb{Z}$. Then
$$
\zeta_N^{\,C_N(t)} \;=\; \zeta_N^{-t} \;=\; \overline{\zeta_N^{\,t}}.
$$
Additive complement on exponents is complex conjugation on the phase register — equivalently the Galois action $\sigma_{-1} \in \mathrm{Gal}(\mathbb{Q}(\zeta_N)/\mathbb{Q})$, $\zeta_N \mapsto \zeta_N^{-1}$. Among Galois actions, $\sigma_{-1}$ is the *distinguished* operation native to both the additive register ($\mathbb{Z}/N$) and the multiplicative register ($\mu_N$) for the complement relation; it is nontrivial iff $N > 2$.

Consequently every decomposition $p + q = N$ determines the $\sigma_{-1}$-orbit
$$
\{\zeta_N^{\,p},\, \zeta_N^{\,q}\} \;=\; \{\zeta_N^{\,p},\, \zeta_N^{-p}\} \;\subset\; \mu_N .
$$
A Goldbach pair is **not an atlas edge**; it is a $\sigma_{-1}$-orbit whose two exponent representatives survive the prime filter $\{\,p : p\text{ prime and } N - p \text{ prime}\,\}$. The orbit geometry is unconditional and prime-blind; the Goldbach depth lives entirely in the selection, not in the geometry. The Arnold-tongue layer (Rmk II.23.5) may decorate the surviving orbits but does not establish their existence or density.

**Seat within Lemma II.23.2.** This is the Vernier Conjugate-Pair Lemma at $(n_3, t_1, t_2, s) = (N, 1, p, 2)$, read on $\mu_N$. The $(N, 1, p)$ gearbox has indices $k_1 = N - p = q$, $k_2 = N + p$; at $s = 2$ the pair evaluates to $\{\zeta_N^{\,q}, \zeta_N^{\,p}\}$, since $N + p \equiv p \pmod N$. The $s = 2$ seat is unconditional and prime-blind. By contrast, the $s = 1$ half-turn slice is *not* a universal exclusion: it coincides with the same $\mu_N$-orbit exactly on the locus $p = N/3$ (when $3 \mid N$). That coincidence never survives the Goldbach prime filter, since then $q = 2N/3 = 2 \cdot (N/3)$ is even and composite. Thus on the prime-surviving Goldbach fiber, $s = 1$ does not read the pair, while $s = 2$ does. The alignment locus $t_1 s \in \mathbb{Z}$ (Cor II.23.2.2(ii)) places every integer $s$ — $s = 2$ included — on the alignment lattice, so the orbit is a genuine conjugate-pair *alignment-branch* witness, never a $\cos$-branch off-lattice Q-zero. It satisfies the Rmk II.23.2c guard by construction.

**Unification with the wall taxonomy.** II.23.2 / II.23.3a pairs *straddle* $N$ as $(N \mp p)$; Goldbach pairs *sum* to $N$ as $(p, N - p)$. On $\mu_N$ these are the same two roots of unity. The gearbox-wall reading (walls $N \pm 1$, and the moving gearbox generally) and the interior-complement reading are one relation reduced mod $N$.

**Orbit size and the $-1$ bead.** The orbit is genuinely two-element iff $N \nmid 2p$, i.e. $p \not\equiv 0,\, N/2$. The only fixed point is the degenerate chord $p = q = N/2$: the antipodal bead $-1 = \zeta_N^{\,N/2}$, which exists iff $N$ is even (Rmk 9.3b, parity of cyclic lift). It is prime-selected only when $N/2$ is prime, i.e. $N = 2 \cdot (\text{prime})$. The action $\sigma_{-1}$ exists for every $N$; the $-1$ bead does not.

**Trace (metric shadow).** The real pair-sum is $\zeta_N^{\,p} + \zeta_N^{-p} = 2\cos(2\pi p/N)$, the two-term conjugation orbit sum (relative trace into the real fixed field). This is a signed real trace — a display shadow, not the chord coordinate. The chord $z \to \bar z$ has constant real part and is *vertical* in the standard complex plane; any horizontal rendering is an axis/display convention. The midpoint real coordinate is $\cos(2\pi p/N)$.

**Status.** Orbit identity: **unconditional** (specialization of the unconditional Lemma II.23.2). Prime-surviving fiber: **conditional on Goldbach**, inheriting Thm 6.3 — existence/coverage of prime-surviving orbits is the conditional part. Tongue-width sharpening for the surviving orbits ($1/\sqrt{pq}$ model, Rmk II.23.5) remains **open** (Part VII / VII.7).

> *The additive complement is cyclotomic conjugation; Goldbach pairs are the prime-surviving $\sigma_{-1}$-orbits.*

**Register discipline.** Phases are roots of unity; $\sigma_{-1} : \zeta_N \mapsto \zeta_N^{-1}$ is the object, $2\cos(2\pi p/N)$ its metric trace. $\pi$ appears only as period normalization; no degree measure is introduced.

<!-- id: RMK-II.23.5b-GALOIS-CONNECTIONS-MEET-AT-COMPLEMENT | register: remark | status: unconditional (complement/conjugation) + definitional (prime filter) + conditional-on-Goldbach (coverage) + open (density) | provenance: original | depends: II.23.5a, 1.5b, 9.7q, 9.7n, 9.3b, III.11 -->
**Remark II.23.5b (Galois connections meet at complement; Goldbach begins at prime survival, new).**

The divisor atlas, FCA concept lattices, and the field-theoretic Galois correspondence are three faces of one order-theoretic pattern: an antitone passage between two ordered registers, with closure appearing in the composites and the fixed/closed objects forming a lattice. The atlas is recovered as a concept lattice through the closure-of-description Galois connection (Rmk 1.5b, canonical recovery via Birkhoff [Bir40]); $\mathbb{Q}(\zeta_N)/\mathbb{Q}$ carries the subgroup$\leftrightarrow$subfield correspondence with Galois group $(\mathbb{Z}/N\mathbb{Z})^\times$.

For the cyclotomic phase register, the additive-complement involution
$$
C_N : t \mapsto N - t
$$
is transported to $\zeta_N^{\,t} \mapsto \zeta_N^{-t}$, namely the Galois action $\sigma_{-1}$ (II.23.5a). The subgroup $\langle \sigma_{-1} \rangle$ fixes the maximal real subfield
$$
\mathbb{Q}(\zeta_N)^+ = \mathbb{Q}\!\left(\zeta_N + \zeta_N^{-1}\right).
$$
A conjugate pair is **not** a fixed object of the correspondence — the fixed object is the field $\mathbb{Q}(\zeta_N)^+$. The pair $\{\zeta_N^{\,p}, \zeta_N^{-p}\}$ is $\langle\sigma_{-1}\rangle$-*stable*, and its real orbit-sum $\zeta_N^{\,p} + \zeta_N^{-p} = 2\cos(2\pi p/N)$ *lies in* the fixed field — the same real-subfield home as the integer-spin Vernier readout (ALG-2) and the apex defect (Lem 9.7q). This seats the Goldbach chord geometry exactly: the additive complement is cyclotomic conjugation.

The geometry is closed under the Galois action; the prime filter is not. Prime-survival is a predicate on the integer representatives $p$ and $N - p$, not a property detected by the cyclotomic field lattice, the divisor lattice of $N$, or the $\sigma_{-1}$-orbit closure. Apart from the degenerate pair $p = q = N/2$ — where $p \mid N$, the antipodal bead $-1 = \zeta_N^{\,N/2}$ (Rmk 9.3b) — Goldbach primes are units mod $N$, and the cyclotomic machine treats prime and composite unit exponents as the same species of phase object.

The wall is native-closure-specific, and must be stated as such: FCA is universal — every finite lattice is a concept lattice — so one can always build an artificial formal context carrying a "prime-survives" attribute whose concept lattice trivially sees the filter. The claim is therefore **not** that no closure sees prime-survival, but that

> no closure operator native to the divisor atlas, the cyclotomic field correspondence, or the $\sigma_{-1}$ phase action detects prime-survival without importing primality as an external predicate.

This is the native-closure discipline of Note 9.7n applied to the additive register: closures are unconditional inside their arithmetic substrate, and the primality predicate is outside all three substrates in play here.

Therefore FCA and the Galois correspondence hand over the complement geometry unconditionally. Goldbach begins precisely where that native closure stops: at the requirement that both additive complements land in the externally selected set of primes.

**Status.** Complement/conjugation identity: **unconditional**. Prime-selected fiber: **definitional**. Global nonempty coverage for all even $N$: **conditional on Goldbach** (III.11 / Thm 6.3). Density / tongue-width sharpening: **open**.

**Register note.** Three $\sigma$-glyphs meet at this seat and stay distinct (cf. v3.1.20): the Galois automorphism $\sigma_{-1}$ (this remark), the exponent signature $\sigma(n)$, and the FCA derivation-predicate $\sigma$ (Rmk 1.5b). The boundary is exactly the refusal to let the additive complement register and the multiplicative primality register collapse into one closure.

> *Closure reaches conjugation, not Goldbach.*

<a name="kernel-L2860"></a>

### II.23.5c — Centered Goldbach Phasor Trajectory; Common-Carrier Factorization

<!-- id: COR-II.23.5c-CENTERED-GOLDBACH-PHASOR-TRAJECTORY | register: corollary | status: unconditional (finite-sum identity, including empty fiber) + definitional (prime-selected index set) + not-claimed (coverage/density) | provenance: adapted (classical centered exponential-pair identity) over original (FVLT summed-trajectory seat and register split) | depends: II.23.2, II.23.5a, II.23.5b, III.11, VI.3a -->
**Corollary II.23.5c (Centered Goldbach phasor trajectory; common-carrier factorization).**  
Let `N ≥ 4` be even and define one representative for each unordered Goldbach decomposition by

\[
\mathcal P_N
=\{\,p\in\mathbb P:2\le p\le N/2,\ N-p\in\mathbb P\,\}.
\]

For real spin `s`, define the prime-selected phasor trajectory

\[
G_N(s)
=\sum_{p\in\mathcal P_N}
\left(
e^{2\pi i ps/N}+e^{2\pi i(N-p)s/N}
\right).
\]

Put `a_p=N/2-p`, so the corresponding pair is

\[
p=N/2-a_p,\qquad N-p=N/2+a_p.
\]

Then, for every real `s`,

\[
G_N(s)=e^{i\pi s}R_N(s),
\qquad
R_N(s)=2\sum_{p\in\mathcal P_N}
\cos\!\left(\frac{2\pi a_ps}{N}\right)\in\mathbb R.
\]

*Proof.* For each `p∈P_N`,

\[
e^{2\pi i(N/2-a_p)s/N}+e^{2\pi i(N/2+a_p)s/N}
=2e^{i\pi s}\cos\!\left(\frac{2\pi a_ps}{N}\right).
\]

Summing the identity proves the result. This is Lemma II.23.2 at
`(n₃,t₁,t₂)=(N/2,1,a_p)`, summed over the externally prime-selected offsets. `□`

**Consequences.** If `g(N)=#P_N` is the number of unordered Goldbach representations counted by the panel, then

\[
G_N(0)=2g(N).
\]

For every integer `m`, `G_N(m)` is real; for every integer `m`, `G_N(m+1/2)` is purely imaginary. Each pair is a centered two-tooth comb about `N/2`; all pairs share the carrier `e^{iπs}`, while the gap `2a_p=(N-p)-p` controls its real amplitude. The equal pair `p=N/2` is included with `a_p=0` and contributes `2e^{iπs}`.

**Empty-fiber guard.** The identity remains true when `P_N` is empty, in which case `G_N≡0`. The corollary therefore makes no Goldbach-coverage claim.

**Interference register.** “Constructive” and “destructive” interference mean only addition and cancellation of complex vectors in this finite sum. No physical-wave, quantum, probability or pair-count implication follows from `|G_N(s)|` at a selected spin.

**Status.** Common-carrier factorization: **unconditional**. Prime selection: **definitional/external**. Nonempty coverage for all even `N`: **not claimed here** and remains conditional under III.11 / Thm 6.3. Density or asymptotics: **not claimed**.

---

<a name="kernel-L2922"></a>

### II.23.5d — Continuous Coprime Reference; Integer Ramanujan Reduction

<!-- id: DEF-II.23.5d-CONTINUOUS-COPRIME-REFERENCE | register: definition-plus-proposition | status: definitional (continuous interpolation) + unconditional (pair factorization and integer Ramanujan reduction) + comparator-only (no bound) | provenance: adapted (classical Ramanujan sum) over original (FVLT continuous-reference seat and carrier comparison) | depends: 5.7a, II.23.5a, II.23.5c -->
**Definition–Proposition II.23.5d (Continuous coprime reference; integer Ramanujan reduction).**  
For `N≥2`, let

\[
U_N=\{\,k\in\{1,\ldots,N-1\}:\gcd(k,N)=1\,\}.
\]

Define the continuous coprime reference

\[
\widetilde c_N(s)
=\sum_{k\in U_N}e^{2\pi i ks/N},
\qquad s\in\mathbb R.
\]

The kernel notation `\widetilde c_N` distinguishes this continuous trigonometric polynomial from both the classical integer-argument Ramanujan sum `c_N` and the complement involution `C_N:t↦N-t` of Rmk II.23.5a. The viewer label `C_N(s)` is a display alias only.

For every integer `m`,

\[
\widetilde c_N(m)=c_N(m).
\]

For `N>2`, choose `U_N^+` to contain exactly one representative `k<N/2` from each pair `{k,N-k}` in `U_N`. Then

\[
\widetilde c_N(s)
=e^{i\pi s}Q_N(s),
\qquad
Q_N(s)=2\sum_{k\in U_N^+}
\cos\!\left(\frac{2\pi(N/2-k)s}{N}\right)\in\mathbb R.
\]

For `N=2`, `\widetilde c_2(s)=e^{i\pi s}`, so the same carrier statement holds with `Q_2(s)=1`.

*Proof.* The integer reduction is the defining finite exponential sum for `c_N(m)`. For the carrier factorization, pair each unit `k` with `N-k` and apply the centered-pair identity of II.23.5c. `□`

**Continuous-domain guard.** At noninteger `s`, `\widetilde c_N(s)` is a continuous trigonometric polynomial; the integer Ramanujan closed forms, Möbius values and divisor/gcd formulas must not be applied to it as though `s` were an integer.

**Reference-not-envelope guard.** The yellow path is a full coprime reference on the same carrier. It is neither an envelope nor an upper/lower bound for the prime-selected path.

**Unit-fiber guard.** Every nondegenerate Goldbach pair `p≠N-p` has `gcd(p,N)=gcd(N-p,N)=1`; otherwise the prime divisor common to one endpoint and `N` also divides the other, forcing the equal pair. Thus the nondegenerate green teeth lie in the coprime reference set. The equal pair `p=N/2`, when prime, is not a unit modulo `N` and is not contained in the yellow coprime set.

**Status.** Continuous interpolation: **definitional**. Pair factorization and integer reduction: **unconditional**. Rmk 5.7a supplies a separate known-spectrum calibration for the coprime indicator, with sum power and mean power distinguished there; neither calibration power enters this continuous reference or its proof. This item adds only the continuous viewer trajectory and its register guards. No comparison bound or prime-distribution claim is made.

---

<a name="kernel-L2972"></a>

### II.23.5e — Normalized Goldbach Local-Factor Gauge

<!-- id: DEF-II.23.5e-NORMALIZED-GOLDBACH-LOCAL-FACTOR | register: measurement-comparator | status: unconditional (finite product identities) + adapted-classical (Hardy-Littlewood local factor) + heuristic-context (pair-density interpretation) + not-claimed (count/coverage/phasor magnitude) | provenance: adapted | depends: II.23.5b, II.23.5c, VI.3a -->
**Definition II.23.5e (Normalized Goldbach local-factor gauge; singular-series normalization guard).**  
For any positive integer `r`, define the finite local-factor function `Lambda_G(r)` by the following product. Its Goldbach-comparator use below is restricted to even `N≥4`; the extension to odd `r` is solely to make `Lambda_G(rad_odd(N))` well-defined:

\[
\Lambda_G(r)
=\prod_{\substack{p\mid r\\p>2}}
\frac{p-1}{p-2},
\]

with the empty product equal to `1`. This is a positive rational depending only on the odd squarefree radical of `r`:

\[
\Lambda_G(r)=\Lambda_G(\mathrm{rad}_{\mathrm{odd}}r)\ge1.
\]

*Edit record (successor draft; REPAIR14-PR60-LAMBDAG, accepted 2026-10-28).* The two displays above, and the sentence between them, were changed from $\Lambda_G(N)$, $p \mid N$, "the odd squarefree radical of `N`" and $\mathrm{rad}_{\mathrm{odd}}N$ to $\Lambda_G(r)$, $p \mid r$, "the odd squarefree radical of `r`" and $\mathrm{rad}_{\mathrm{odd}}r$, so that the displayed variable matches "for any positive integer `r`". The mathematics, the standing and the native tag are unchanged; the uses below at even $N$ are the same function at $r = N$. The historical attestation (ATTESTED, machine PASS) and the 2026-10-12 item lock recorded in Part VII / VII.2a cover the original locked bytes, which displayed $\Lambda_G(N)$; they do not automatically attest this successor text.

Under the standard Hardy–Littlewood normalization for nonzero even `N`, the full Goldbach/prime-pair singular series is

\[
\mathfrak S(N)=2C_2\Lambda_G(N),
\qquad
C_2=\prod_{p>2}
\left(1-\frac{1}{(p-1)^2}\right).
\]

Therefore the released panel's product is `Λ_G(N)`, the **normalized odd-prime local multiplier**, not the full singular series `S(N)`.

At `N=120=2^3·3·5`,

\[
\Lambda_G(120)
=\frac{3-1}{3-2}\frac{5-1}{5-2}
=2\cdot\frac43
=\frac83
=2.666\ldots .
\]

**Gauge interpretation.** `Λ_G(N)` records the relative local-congruence multiplier contributed by odd primes dividing `N` in the classical Goldbach density heuristic. It is a shell-level arithmetic comparator. It is not the phasor magnitude `|G_N(s)|`, not an “interference amplitude,” not an exact expected pair count, and not evidence that `P_N` is nonempty.

**UI-authority guard.** Bar colors, thresholds such as `>2` or `>1.3`, and phrases such as “highly constructive” are display policy, not kernel mathematics. A kernel-conformant label is “Normalized Goldbach local factor” with readout “local congruence multiplier.”

**Status.** Finite-product definition and radical invariance: **unconditional**. Relation to the classical singular-series factor: **adapted classical provenance**. Pair-density reading: **heuristic/comparator tier**. Exact count, coverage and equality with trajectory magnitude: **not claimed**.

**Provenance note.** The standard normalization appears, for example, as equation (1.1) in D. A. Goldston and A. I. Suriajaya, *A singular series average and the zeros of the Riemann zeta-function*, `https://arxiv.org/abs/2007.16099`. A final seat requires the corresponding bibliography entry or an existing equivalent kernel citation.

---

<a name="kernel-L3023"></a>

### II.23.6 L/D signature measurement protocol

<!-- id: PROTO-II.23.6-LD-SIGNATURE | register: empirical | status: empirical | provenance: original | depends: II.23.1 -->
**Protocol II.23.6 (L/D signature, v3.1.7, new, empirical).** For a signal $x$ traced through the FVLT instrument at shell $N$, define:

- **Arc length** $L(x)$ — total path length of the trajectory in the supercharacter / Ramanujan channel space (or its PCA / phase-space projection, viewer-mode dependent);
- **Diameter** $D(x)$ — maximum pairwise distance between trajectory points in the same projection;
- **L/D ratio** — the dimensionless quantity $L(x)/D(x)$ when $D(x)>0$; it is undefined for a constant projected trajectory ($D=0$). Sampling, projection and metric must be held fixed for comparison.

L/D measures path tortuosity relative to diameter in the declared projection. A high value can arise from winding or from repeated backtracking, so winding density requires a separate orientation or turn-count statistic.

**Empirical result (single $n=2$ measurement, May 19–20, 2026).** Two signals run through the Universal Analyzer at $v10$ at $N = 720$ with OHLCV encoding gave:

| Signal | Source | Arc length $L$ | Diameter $D$ | $L/D$ |
|---|---|---|---|---|
| HLA region | `chr6_hla_market.csv`, 500 rows | $8.38 \times 10^4$ | $2.45$ | $\approx 3.4 \times 10^4$ |
| PLTR | `pltr_us.csv`, 230 rows | $4.28 \times 10^4$ | $200.9$ | $\approx 213$ |

The L/D ratio separates by **two orders of magnitude** between the two signal classes. Both $\gamma \approx 0.04$ (similar low spine adherence); both $H_T \approx 0.63$ (similar trilattice entropy). The L/D ratio is the cleanest single-number separator visible across the present panels of measurement primitives.

**Inconsistency note (successor draft; HLA entropy row open).** Def II.23.1(ii) defines $H_T$ with $\log_2$, so in bits. At $N = 720$ the three channels have distinct Möbius values ($\mu(719) = -1$, $\mu(720) = 0$, $\mu(721) = \mu(7 \cdot 103) = +1$), so μ-class shares equal channel shares (Def II.23.1(v)). If the $81.4\%$ reported below for $c_{719}$ were the HLA signal's μ-class occupancy share, its $H_T$ would lie in $[0.693, 0.879]$ bits ($[0.480, 0.609]$ nats, endpoints rounded), and the reported $H_T \approx 0.63$ lies outside both ranges. The kernel records neither which statistic the $81.4\%$ is nor the analyzer's log base, so it cannot settle the conflict. Both numbers are preserved as recorded, as historical observations. They are excluded from validated quantitative conclusions until the original statistic is identified or a reproducible rerun is made; the HLA $H_T$ value and its lock share remain explicitly unresolved.

**Structural interpretation (single-instance, subject to validation conditions below, interpretive / open).**
- *Genomic-like* signal (HLA): narrow and long — extreme winding within a confined region. Locks to a μ-class wall (here $c_{719}$ at $81.4\%$), wanders densely within it.
- *Capital-like* signal (PLTR): wide and shorter — broad exploration with less winding within local channels. Escapes channel-locking, wanders sparsely across phase space.

**Validation conditions (required for promotion from empirical to structural).** The L/D signature is an empirical observation from a single $n=2$ measurement at fixed shell and viewer mode. Promotion requires:

1. **Lattice variation.** Replicate at additional shells, especially defended-channel $N$ values ($N = 30$ with HC $= 3.625$, $N = 42$ with HC $= 41/12$, primorial centers) and leaky-bracket $N$ values ($N = 38$ with HC $= 5/3$); verify the separation persists or sharpens at defended shells.
2. **Within-class replication.** Multiple genomic regions (not only HLA); multiple equity-like instruments (not only PLTR); multiple time windows for each.
3. **Encoding sensitivity.** OHLCV is one of several possible signal encodings; verify the L/D separation is encoding-robust or characterize its encoding dependence.
4. **Projection sensitivity.** The $L$ and $D$ values depend on the trajectory projection (PCA, phase-space, channel-magnitude). Verify the separation persists across the analyzer's standard projections or characterize its projection dependence.
5. **Null calibration.** Apply the protocol to shuffled / phase-randomized surrogates that preserve marginal statistics but destroy structure (cf. Rmk 8.20e.1, Part V / V.17). The L/D signature on surrogates supplies the noise floor against which the HLA-vs-PLTR separation must be measured.

Until these conditions are met, the L/D signature is reported as an **empirical observation with validation conditions stated in prose**, not as a kernel claim about life-vs-capital signal classes. The $n=2$ measurement is reportable; the structural reading is **interpretive / open** pending validation.

---

<a name="kernel-L3061"></a>

### II.23.7 Adaptive variance-driven operating shell

**Source:** Ratioque corporate integrity monitor v2.6 (Robin Miller, November 30, 2025); Axiom A2 "Weyl-Miller Gauge Potential" — formula preserved, framing recast via Rmk 7.1.
**v3.0 location:** Part II / II.23.7.
**Status:** empirical; interpretive structural reading stated.

<!-- id: RMK-II.23.7-ADAPTIVE-SHELL | register: remark | status: empirical | provenance: original | depends: 7.1, II.23.2, IV.1 -->
**Remark II.23.7 (Log-Compressed Adaptive Operating Shell, v3.1.10, new, empirical).** For Vernier-instrument deployments where the operating shell $n_3$ adapts to signal variance, the Ratioque v2.6 canonical schedule is:
$$
n_3(t) \;=\; N_{\mathrm{base}} \cdot \bigl(1 + G(t)\bigr), \qquad G(t) \;=\; \ln\bigl(1 + k \nu(t)\bigr),
$$
where $\nu(t)$ is the rolling sample variance of an instrument-declared signal channel over an instrument-declared window, $k > 0$ is the gauge-stiffness parameter, and $N_{\mathrm{base}}$ is the canonical instrument shell (typically $720$).

**Weyl-1918 gauge reading (Rmk 7.1).** $G(t)$ is the Weyl-1918 *scalar scale potential* (the log-scale coordinate; the associated *connection one-form* is $A = dG$; see Rmk 7.1) of the local scale factor $\lambda(t) = 1 + k\nu(t)$, with the breathing shell carried as
$$
n_3(t) \;=\; N_{\mathrm{base}} \cdot \bigl(1 + \log \lambda(t)\bigr).
$$
The "$1 +$" prefix on the scale factor is the *small-$G$ linearization* $1 + G \approx e^G$ of the Weyl exponential scale-change. The linearization is what the validity domain below bounds.

**Properties.**
- Anchored at zero variance: $G(0) = 0$, so $n_3(t) = N_{\mathrm{base}}$ whenever $\nu(t)=0$ (the shell returns to base at zero measured variance).
- Finite slope at zero: $dG/d\nu \big|_{\nu = 0} = k$, no zero-variance singularity (unlike $\sqrt{\nu}$ or $\log \nu$).
- Sub-linear growth: $G(\nu) \sim \ln(k\nu)$ as $\nu \to \infty$, so the uncapped operating shell still grows without bound, though only logarithmically.
- Compatibility with II.23.2: $n_3(t)$ positive real; the algebraic extension of II.23.2's proof (Rmk 7.1) applies, so the conjugate-pair identity $z_2 = \bar z_1$ at integer $s$ holds at every $t$.

**Validity domain (empirical).** Calibrated for $k \in [1.5, 3.0]$ on financial-signal data (rolling 14-day daily-return standard deviation as $\sqrt{\nu}$; $k = 2$ canonical for that calibration range). Deployed in the Ratioque v2.6 corporate integrity monitor and run on four datasets (SPY 2020 COVID, SPY 2025 correction, DJI 2025 healthy, PLTR 2025 hypergrowth) with state-distribution and asset-class classification consistent across regimes. The structural reading of those validations is *interpretive / open* — the empirical performance is documented, the structural mechanism that explains it is not yet derived.

**Sensitivity caveat and $G_{\max}$ cap.** Vernier sensitivity (II.23 framework) scales as $\delta(\mathrm{Shear}) \sim 2/n_3$, so a sufficiently large $n_3$ degrades the conjugate-pair signal. An instrument-tuning cap $G_{\max}$ (e.g., $G \leq 1$, giving $n_3 \leq 2 N_{\mathrm{base}}$) is recommended for deployments where Vernier sensitivity at high variance is load-bearing. The cap is also where the small-$G$ linearization $1 + G \approx e^G$ breaks down: at $G = 1$ the linearization has $\approx 26.4\%$ relative error versus the exponential ($1 + 1 = 2$ vs $e^1 \approx 2.718$). The cap is therefore the structural boundary of the linearization, not an arbitrary fudge.

**Why this functional form.** The choice $\lambda(t) = 1 + k\nu(t)$ is one Weyl-1918 modeling option; alternatives include $\lambda(t) = e^{k\nu(t)}$ (pure exponential, no linearization), $\lambda(t) = (1 + k\nu(t))^p$ (polynomial), or sigmoid forms. The $1 + k\nu$ choice was made empirically. No structural derivation from kernel content selects it uniquely.

**Provenance.** Ratioque v2.6 corporate integrity monitor (Robin Miller, November 30, 2025), developed through Robin + Gemini exploration of Weyl gauge theory (fall 2025). The empirical schedule survives v2.6 → v3.1.x sharpening; the original v2.6 framing (outer-automorphism-space, Monster representation activation) is *superseded* by v3.1.9 Out($S_6$) closure (Rmk 8.20h.5) and held to bibliography OP5 (Langlands speculation) territory.

---


<a name="kernel-L3097"></a>

### II.23.8 Period-q phase coherence and phase-break localization

<!-- id: RMK-II.23.8-PHASE-COHERENCE-LOCALIZATION | register: remark | status: interpretive | provenance: original | depends: II.23.1, 5.3, DEF-9.7o-WINDING-ONLY-REVERSAL, II.6, ALG-1, ALG-2, ALG-3, 9.7a, 9.3a.1, 9.7h -->
**Remark II.23.8 (Period-q Phase Coherence and Phase-Break Localization, v3.1.19, corrected scope, interpretive/open).** A real Ramanujan sum $c_q$ paired with a real signal has a real scalar coefficient $\langle x,c_q\rangle_w$; it cannot by itself retain an arbitrary $q$-th-root phase. A phase-retaining version requires a declared complex character mode, for example $C_{q,a}(x;w)=\sum_{s\in w}x(s)\exp(-2\pi ias/q)$ with fixed nonzero $a\pmod q$, a specified window, normalization and phase origin. Its argument is defined only when $C_{q,a}\ne0$. The following phase reading is conditional on that declared complex-mode operator; no phase claim is inferred from the real supercharacter scalar.

- **Presence (magnitude).** $|C_{q,a}(x;w)|$ records the chosen complex mode's magnitude on the declared window; comparison across windows requires the same mode and normalization.
- **Phase coherence and break (argument; conditional).** When both chosen coefficients are nonzero and use the same character, phase origin, window and normalization, compare their unit phases $C_{q,a}(x;w)/|C_{q,a}(x;w)|$. Under an exact one-sample cyclic translation in a compatible $q$-periodic window, the coefficient changes by $\zeta_q^{-a}$ (or its inverse under the opposite shift convention); more general adjacent-window changes need not be roots of unity. A localized phase break is an empirical inference that requires a stated shift and noise model.

**Register (v3.1.18).** Roots of unity describe exact phase factors for specified character shifts. A displayed degree change is a display annotation. Absolute phase requires a reference; a relative coefficient phase is meaningful only for nonzero coefficients under the same declared operator. Arbitrary local phase changes remain complex angles and are not asserted to be $\zeta_q^k$.

**Relation to the phasor-side algorithmic core.** This primitive is the measurement-side complement of the single-phasor generative pass. ALG-1 / ALG-2 / ALG-3 read the Fourier phasor with no ingested signal: ALG-1 takes contact / zero events as the constructive Hasse-vertex readout, ALG-2 retains the fuller $\gcd(s,N)$ cyclotomic stratification carried by off-contact samples, and ALG-3 reads continuous winding between divisor nodes as lattice ratios. II.23.8 reads an ingested signal through the resulting channel coordinate system: Def II.23.1 gives the phase-blind real / magnitude-side measurement, while II.23.8 proposes a phase readout through a separately defined complex character coefficient; an exact relative $\zeta_q^k$ occurs only under its compatible shift hypothesis. In this sense
$$
\text{II.23.8} : \text{Def II.23.1} \;::\; \text{ALG-2} : \text{ALG-1},
$$
not as an identity of quantities, but as the same narrow-readout / fuller-winding-readout relation on opposite arrows: construction of the coordinate system versus measurement through it.

**Four readouts of one cyclotomic winding.** The framework therefore distinguishes four compatible readouts of the same cyclotomic winding architecture: (i) **generative** — ALG-1/2/3 construct vertices, strata, and ratios from the phasor-side instrument; (ii) **geometric** — the §9.7 helix / embedding freezes that winding as lattice coordinates (each per-prime spatial fiber is a rotated and translated lifted chord chain of $\Gamma_{n_i}$; its planar projection is a regular polygon, and the labeled atom is the Minkowski sum of these finite fibers, Rmk 9.7h); (iii) **harmonic, phase-blind** — the orbit-summed real supercharacter $c_q$ and the magnitude / energy primitives discard phase; and (iv) **harmonic, phase-retaining** — a declared individual complex character coefficient such as $C_{q,a}$ can retain argument when nonzero; the real Ramanujan-sum scalar cannot. These are register-separated readouts of one cyclotomic architecture, not four unrelated mechanisms.

**Distinction from Cl(s) (Part II / II.6).** The clinamen $\mathrm{Cl}(s)$ is the per-step phase deviation of the FVLT phasor curve itself (the instrument's own geometry). This primitive is the windowed period-$q$ phase of an *ingested signal's* channel coefficient. The two are cyclotomically cognate — they live against the same phasor-side / roots-of-unity scaffolding — but they are not the same number. Constructor phase and measurement phase must not be conflated.

**Status.** This is a proposed measurement primitive, not a theorem. The exact complex-mode shift law above is conditional on the defined operator and compatible windows. The previously reported period-3 GAPDH coding/intron values $R=0.91$ and $0.13$ and one-base deletion localization remain historical empirical reports pending a source-pinned operator, data, normalization and independent rerun; they do not verify a $\zeta_3$ step in the real Ramanujan scalar.


<a name="kernel-L3120"></a>

### II.23.9 — Gearbox–winding identity and the Vernier Lissajous lift

**Source:** 2026-07-23 session. Robin — architect / lock authority. Sol (ChatGPT) —
Prop/Cor proposition + cold pass. Fable (Claude) — verification + assembly.
**Status:** additive; modifies no existing theorem statement.
**Companion verifiers:** `verify_gearbox_winding.py`, `verify_reciprocal_foliation.py`
(both deterministic, ALL PASS, witnesses pinned).

**Overview.** Def II.23.9 fixes the per-branch Clifford lift and its Hopf quotient. The
subsection reads that one lift two ways: a **fiber/orbit** law (Lemma II.23.9a — the gearbox
integer is the Hopf-quotient base winding; Rmk II.23.9b — the Vernier Lissajous *is* that
quotient image) and a **base/shell** law (Prop II.23.9c — the shells $T_\rho$ and their
stereographic exteriorization; Cor II.23.9d — Full-stack samples them at $\rho_N=1/N$). The
two halves are married by the **ρ-independence of the winding law**: at fixed gearbox data
the unreduced quotient winding does not depend on the shell amplitude. The reduced geometric
representative drawn by the viewer has the corresponding one-traversal winding after dividing
by the orbit's covering multiplicity. This is the coherence glue turning a stack of shells
into one arithmetic foliation.

---

<a name="kernel-L3141"></a>

#### Def II.23.9 — Per-branch Clifford lift and Hopf quotient

**Status: definitional.** Integrality conditions for the degree, closure and gcd-reduction statements of II.23.9 are recorded in the Part VII / VII.2a parameter note (II.23.9).

For the centered m-comb instrument (ALG-5) at parameters $(N, t_1, t_2, \alpha, n_6)$ and
branch $c \in \mathrm{comb}(m)$, the **branch lift** is the $S^3$ curve
$$z_1(s) = a\,e^{\,i\,t_1 s\pi},\qquad z_2(s) = b\,e^{-\,i\,c\,t_2 s\pi/N},$$
with amplitudes $a = \rho/\sqrt{1+\rho^2}$, $b = 1/\sqrt{1+\rho^2}$, shell radius
$\rho = |n_6|\,N^{\alpha}$ (so $|z_1|^2+|z_2|^2=1$, a point of $S^3$). Under the
winding-preserving reparametrization $\tau = s\pi/N$, the branch lift is the **arithmetic
torus flow** $(p,q)_c = (N t_1,\,-c\,t_2)$ on the Clifford-family shell of radius $\rho$.
For the nondegenerate shell and winding statements below assume $n_6\ne0$, hence $\rho>0$.
Then the affine Hopf quotient $z_1/z_2$ lies in $\mathbb C^\times$, and its normalized
circle map is
$$u_c(\tau)=\frac{z_1(\tau)/z_2(\tau)}{|z_1(\tau)/z_2(\tau)|}\in S^1.$$
The **Plane view** uses the affine Hopf quotient, which suppresses the common Hopf-fiber
phase and retains the relative phase; the **Clifford lift** restores a representative
carrying that suppressed phase. At $n_6=0$ the formula gives the zero fiber $z_1=0$;
that degenerate case is excluded from the $\mathbb C^\times$ winding/degree domain.

> Each branch is its own torus flow; the teeth $c=-1$ and $c=+1$ are two lifted orbits, not
> two coordinates of one orbit.

---

<a name="kernel-L3166"></a>

#### Lemma II.23.9a — Gearbox–winding identity

**Status: unconditional.  Provenance: adapted.**

For every branch $c$ on a nondegenerate shell $\rho>0$, the normalized quotient circle map
$u_c:S^1\to S^1$ of the **unreduced arithmetic traversal** has degree (equivalently, the
affine quotient has winding about zero)
$$w_c = p - q = N t_1 + c t_2 = k_c,$$
the gearbox integer of II.23.2. Thus **$k_c$ is the degree of the explicitly normalized
quotient circle map, counted with parametrization multiplicity.** No circle degree is being
assigned to an arbitrary loop into $\mathbb{CP}^1\simeq S^2$. The identity is independent
of the shell $\rho\in(0,\infty)$ — it holds on the zero-side ($\rho<1$), the balanced
Clifford boundary ($\rho=1$), and the infinity-side ($\rho>1$) alike.

**Proof.** For $\rho>0$, $u_c(\tau)=e^{\,i(p-q)\tau}=e^{\,ik_c\tau}$. Over one unreduced
period $\tau\in[0,2\pi)$ its phase advances by $2\pi k_c$, so the circle-map degree and
affine winding are $k_c$. The amplitudes $a,b>0$ do not enter the normalized quotient,
giving the ρ-independence. $\square$

**Worked instance ($N=2,\ t_1=t_2=1,\ m=2$):** $c=-1:(p,q)=(2,1),\ k_c=1,$ winding $=1$;
$c=+1:(p,q)=(2,-1),\ k_c=3,$ winding $=3$.

**Guards.**
- **G1 (Hopf-fiber degeneration).** At $k_c=0$ with $p=q\ne0$, the $S^3$ orbit is a Hopf
  great circle traversed $|p|$ times (unreduced arc length
  $2\pi\sqrt{a^2p^2+b^2q^2}>0$); only its quotient image degenerates, to a single base point
  (winding 0). If $p=q=0$, the orbit is static and the positive-arc claim does not apply.
- **G2 (enantiomorph pair).** $c\mapsto -c$ sends $q\mapsto -q$ with $p$ fixed; branches $c$
  and $-c$ are mirror torus flows (winding reversal of the second torus coordinate only), with
  gearbox numbers the reflected pair $N t_1 \pm c t_2$. This branch change is not the sign of $n_6$
  and not chirality $\chi$. The lift uses $\rho=|n_6|N^{\alpha}$ and does not apply the sign of $n_6$;
  that sign is the $y$-axis reflection $z\mapsto-\bar z$ of Rmk II.5a, which, applied to both lift
  coordinates, would reverse both windings, $(p,q)\mapsto(-p,-q)$, up to constant phases. Chirality
  $\chi$ (§4.4: the direction of phasor advance) is not defined on this lift; extended
  coordinatewise to it, $\chi$ would likewise reverse both. Either agrees
  with $c\mapsto -c$ only when $p=Nt_1=0$.
- **G3 (fixed-branch knot type).** For a nonstatic branch let
  $d=\gcd(|p|,|q|)$ and $(p',q')=(p/d,q/d)$. The fixed-phase orbit image has the reduced
  torus-curve type $(p',q')$, while the unreduced parametrization covers that image $d$
  times. It is an unknot when a reduced coordinate has magnitude at most $1$, and a
  nontrivial torus knot when $\min(|p'|,|q'|)\ge2$. A $d$-component torus link requires the
  union of the corresponding phase-offset components; one branch alone is not that union.
  "No Hopf resonance" denotes $p'\ne q'$, not knottedness.
- **G4 (rendered traversal).** The v0.6 actual-orbit guide draws the reduced pair
  $(p',q')$ once. Its signed quotient winding is
  $p'-q'=(p-q)/d=k_c/d$ (the UI exposes the absolute wrap count). Therefore $k_c$ is the
  unreduced arithmetic winding counted with multiplicity; it equals the rendered
  one-traversal winding exactly when $d=1$.

---

<a name="kernel-L3217"></a>

#### Rmk II.23.9b — Vernier Lissajous as the Hopf-quotient image

**Status: interpretive.**

The instrument's Plane figure is not an orthographic shadow of the lift but its **Hopf
quotient**; the Clifford lift restores a phase-carrying representative. Hence *Vernier
Lissajous* names exactly the family of Hopf-quotient images of the mirrored arithmetic flows
$(N t_1,\,-c t_2)$. The integer $k_c$ counts the normalized quotient winding of the
unreduced arithmetic traversal; the viewer's reduced geometric traversal counts $k_c/d$.
This promotes the lift from a display-register guide to a **formula-carrying geometric
realization** whose quotient-winding law is tied to an existing kernel quantity (the
gearbox/contact number $k_c$), and whose reciprocal shell-swap
($\rho\mapsto1/\rho$ as an independent reciprocal radius map; if $\rho=|n_6|N^\alpha$, implementing this by parameters sends $(\alpha,|n_6|)\mapsto(-\alpha,1/|n_6|)$; fixed-amplitude $\alpha\mapsto-\alpha$ gives $\rho(\alpha)\rho(-\alpha)=|n_6|^2$)
is the geometric face of the locked reciprocal involution $=$ exponent negation
(Rmk II.5c, ℚ⁺ balanced throat).

> *Vernier Lissajous is the Hopf-quotient image of mirrored arithmetic torus flows; the Plane
> view suppresses their common fiber phase, the Clifford lift restores it, and $k_c$ is the
> unreduced normalized-quotient winding counted with traversal multiplicity.*

**Register scope (guard, H4).** This remark seats the analytic quotient-phase and
normalized-circle-map statement about the explicitly defined lifted curve. It does **not**
claim that the separate Lean topological-degree bridge has compiled, and it does **not**
seat $S^3$ as a theorem-bearing Hilbert register — rank, covers, and involution must be
re-earned per the substrate-extraction discipline (Note 9.7n). Those are separate rulings;
the broader Hopf/$S^3$ reading otherwise remains H4-unseated pending them.

---

<a name="kernel-L3246"></a>

#### Prop II.23.9c — Stereographic exteriorization of the zero-side foliation

**Status: unconditional.  Provenance: adapted (classical stereographic geometry).**

Let the product tori of $S^3$ be $T_\rho = \{(z_1,z_2)\in S^3 : |z_1|/|z_2|=\rho\}$,
$\rho>0$, so $|z_1|=\rho/\sqrt{1+\rho^2}$, $|z_2|=1/\sqrt{1+\rho^2}$ (the Def II.23.9 shell
amplitudes). Under the single-chart stereographic projection from the pole $(0,0,0,1)$ on the
zero fiber $\{z_1=0\}$, the image of $T_\rho$ is the ring torus of revolution
$$\Big(\sqrt{X^2+Y^2}-R_\rho\Big)^2 + Z^2 = r_\rho^2,\qquad
R_\rho=\frac{\sqrt{1+\rho^2}}{\rho},\quad r_\rho=\frac{1}{\rho}.$$

**(i)** The solid torus $\{|z_1|/|z_2|<\rho\}$ contains the zero fiber and the projection
pole, hence maps to the **unbounded exterior**; the complementary solid torus maps to the
bounded interior. *(exteriorization)*

**(ii)** As $\rho\to0^+$: $R_\rho-r_\rho=\frac{\sqrt{1+\rho^2}-1}{\rho}=\frac{\rho}{2}-\frac{\rho^3}{8}+\cdots\to0$
(axial pinch) and $R_\rho+r_\rho=\frac{2}{\rho}+(R_\rho-r_\rho)\to\infty$ (radial escape). So
convergence of $T_\rho$ to the compact zero fiber in $S^3$ appears after projection as
simultaneous axial pinching and radial escape to infinity.

**Proof.** $|z_1|=\rho|z_2|$ with $|z_1|^2+|z_2|^2=1$ fixes the amplitudes; the stereographic
image of a fixed-modulus product torus is a torus of revolution, and projecting from the
$\{z_1=0\}$-pole yields $R_\rho,r_\rho$ (numerically confirmed to $\le10^{-13}$ across a
shell sweep). Item (i) is the standard pole-in-component fact; (ii) is the displayed
expansion. $\square$

**Guards.**
- **G1 (single-chart identity).** The ring-torus equation is the image under the single
  stereographic chart with denominator $1-x_4$. The instrument labels two denominator
  evaluations, `DIRECT | UNIT_S3_COMPLEMENT`, by $\mathrm{sign}x_4$; but on $S^3$
  $$\frac{x_1^2+x_2^2+x_3^2}{1+x_4}=\frac{1-x_4^2}{1+x_4}=1-x_4.$$
  Thus `UNIT_S3_COMPLEMENT` is **not a second chart**: it is an algebraically identical,
  numerically stable evaluation of the same denominator. The Proposition and the rendered
  surface use the **same** stereographic map, pointwise in exact arithmetic (implementations
  differ only by roundoff). Verifier check P0.
- **G2 (register scope, H4).** Seats a surface-geometry statement about the explicit
  $T_\rho$; does not seat $S^3$ as a theorem-bearing register (Note 9.7n; deferred).
- **G3 (reciprocal-involution placement).** $\rho\mapsto1/\rho$ swaps the two solid tori —
  the **base-side** reciprocal $=$ exponent-negation involution (Rmk II.5c), **distinct**
  from the fiber-side winding-reversal $c\mapsto-c$ of Lemma II.23.9a G2. Two orthogonal
  involutions; do not conflate.

---

<a name="kernel-L3290"></a>

#### Cor II.23.9d — Full-stack reciprocal leaf sampling

**Status: unconditional (given Def II.23.9 + Prop II.23.9c).  Provenance: project-original
FVLT identification (local construction provenance; not a literature-priority claim).**

In the reciprocal register $(\alpha=-1,\ n_6=+1)$ the Def II.23.9 shell radius is
$$\rho_N = |n_6|\,N^{\alpha} = \frac{1}{N},\qquad N = n_1!+1-\phi_3 = n_3.$$
Full-stack renders the discrete leaf family $\{T_{\rho_N}\}$ of the zero-side foliation over
the factorial stack; each leaf carries the centered-comb branch orbits $(p,q)_c=(N t_1,-c t_2)$,
$c\in\mathrm{comb}(m)$, whose unreduced normalized-quotient winding is
$k_c=N t_1+c t_2$ (Lemma II.23.9a). The viewer's one-traversal geometric representative
uses the reduced pair and therefore has signed quotient winding $k_c/d_c$, where
$d_c=\gcd(|N t_1|,|c t_2|)$ for a nonstatic branch.

For fixed $(N,c,t_1,t_2)$ the quotient winding is ρ-independent (Lemma II.23.9a): changing
the shell amplitude alone changes neither $k_c$ nor the reduced one-traversal value $k_c/d_c$.
In the reciprocal stack $\rho_N=1/N$, however, $N$ varies and therefore the numerical values
$k_c=N t_1+c t_2$ and, potentially, $d_c$ vary with the leaf. Every sampled leaf carries the
**same centered-comb and reduction laws**, not the same winding integer. Hence the displayed
figure is a **discrete orbital sampling of the (unbounded) stereographic image of the
zero-side foliation**, not a single leaf.

> *Amplitude-independence is the coherence glue: the shell changes the geometry while the
> centered-comb winding law remains the same.*

**Guards.**
- **Leaf count.** Canonical instance $N=721,718,\ldots,1$ ($\equiv1\bmod3$, 241 leaves); a
  current non-leaf $N$ (e.g. 467, 468) adds one, giving the **242** displayed ρ-levels
  (cross-ref the N=467/468 aliasing note).
- **Alias fence (H2).** Connecting chords on undersampled (`capped`) paths are display-alias,
  not leaf geometry; the Corollary describes the leaves and their orbits, not the aliased sails.

---

<a name="kernel-L3324"></a>

#### Status / Dependencies / Distinction (subsection)

**Status.** Def II.23.9 — definitional. Lemma II.23.9a — unconditional, `adapted`. Rmk
II.23.9b — interpretive. Prop II.23.9c — unconditional, `adapted`. Cor II.23.9d —
unconditional (given the definitions), `project-original`.

**Dependencies.** II.23.2 (Vernier conjugate-pair lemma; gearbox $k_j$); Cor II.23.2.2
(paired alignment locus); ALG-5 (centered m-comb); Def 9.7 (product-torus / Clifford-family
shells); Rmk II.5c (ρ↦1/ρ reciprocal $=$ exponent negation). Cor II.23.9d additionally
depends on **Lemma II.23.9a** (ρ-independent winding — the coherence glue). Instrument:
`liftToS3` (single stereographic map, two algebraically equivalent denominator forms);
the actual-orbit guide's explicit gcd reduction; Full-stack; the capped-path aliasing note.
Non-normative context: the collapse-hierarchy reference $(p,q)$-knot framing (H1 auto-pole,
H2 seam discipline), display register.

**Distinction.** Distinct from the §9.1a spine/helix lift/collapse (spine projection, not the
Hopf quotient of the phasor pair) and from apex defect (Def 9.7b). The winding (9a) is
fiber-side; the foliation (9c/9d) is base-side. No factoring or quantum-advantage claim
(v3.2.0 contract; Rmk II.22a). $S^3$-register seating deferred (Note 9.7n).

**Companion evidence.**
- `verify_gearbox_winding.py` — two routes (integer arithmetic vs. numeric phase-unwrap);
  ALL PASS across $N\in\{2,3,4,6,8,12\}$, $t_1,t_2\in\{1,2,3\}$, combs $m\in\{2,3,6\}$, three
  ρ-shells (1782 unreduced windings); guards G1–G4; reduced-orbit classifier and
  $k_c/d$ viewer witnesses; worked instance reproduces the screenshot.
- `verify_reciprocal_foliation.py` — P0 single-chart denominator identity, P1 torus equation
  ($\le10^{-13}$; ρ=1 ⇒ R=√2,r=1), P2 pinch/escape limits, P3 exteriorization sign test, C1
  $\rho_N=1/N$ (matches displayed ρ: N=4→0.25, N=467→0.002141, N=558→0.001792), C2 leaf set
  (241→242), C3 per-leaf unreduced winding $=k_c$. ALL PASS.

**At lock:** add II.23.9 rows (Def/Lemma/Rmk/Prop/Cor) to the VII.2a fold concordance.

---

<a name="kernel-L3358"></a>

# Part III — Atlases and Structural Classes

Part III classifies the atoms of the substrate (Part I) into structural families without singling out any one atom. The classification has multiple axes — exponent-signature shape, prime support, polygon-order multiset, fiber compatibility — and the resulting families are the *atlases in the macro-section sense*: collections of atoms organized by topic. Part V then locates the $720$ factorial-shell / $1001$ complement instance inside this organization.

<a name="kernel-L3362"></a>

## III.1 Atom classification overview

**Source:** v3.0-alpha §D preamble (atlas-classification framing).  
**v3.0 location:** Part III / III.1.  
**Status:** structural.

The substrate $\mathcal{A}_{\mathbb{N}}$ admits classification along several independent axes:

- **Signature shape** (Part III / III.2–III.4): constant / strictly-decreasing / general-weakly-decreasing / non-monotone
- **Prime support** (Part III / III.5–III.9): squarefree / non-squarefree; basis-only / basis-plus-complement / mixed
- **Polygon-order multiset** (Part II / II.16, Part III / III.7): the multiset of fiber orders $\{a_i + 1\}$
- **Fiber compatibility** (Part III / III.10): local-crystallographic / globally compatible / quasicrystalline
- **Sampling regime** (Part III / III.13): primorial / non-primorial samplers
- **Shell extension** (Part III / III.12): canonical / sub-shell / multi-prime-shell

The signature-shape axis records a coarse taxonomy. For a specified invariant workload, the exponent multiplicity partition determines the within-atom permutation group and its orbit count (Part VI / VI.6 §10.8); coarse shape alone is not a runtime bound. Atoms with the same unordered exponent multiset form a *profile class* with isomorphic divisor lattices. Ordered prime-rank and prime-identity registers refine that information (Note C3e-II.1, Part II / II.18); §9.7 apex geometry uses the ordered register.

Each axis partitions $\mathcal{A}_{\mathbb{N}}$ differently; the worked atom $\mathrm{Div}(720)$ occupies a specific position in each under the local Part V criteria (Part V / V.2–V.3).

<a name="kernel-L3381"></a>

## III.2 Symmetric atoms

**Source:** v3.0-alpha §D Def D.1 (symmetric boundary); §D D.2.a; Rmk 9.7f general half.  
**v3.0 location:** Part III / III.2.  
**Status:** definitional / structural.

Atoms with constant exponent signature: $a_1 = a_2 = \cdots = a_m$. Axes are interchangeable; the automorphism group $S_m$ acts by prime-permutation.

**Squarefree sub-family.** A constant signature $(1,1,\ldots,1)$ gives a Boolean atom on its chosen prime support: a primorial *on that support*. The conventional initial-prime primorials $P_m=\prod_{i=1}^mp_i$ are a subfamily (Part III / III.5).

**Non-squarefree constant-signature atoms.** Examples: $\mathrm{Div}(4) = \mathrm{Div}(2^2)$, $\mathrm{Div}(36) = \mathrm{Div}(2^2 \cdot 3^2)$, $\mathrm{Div}(900) = \mathrm{Div}(2^2 \cdot 3^2 \cdot 5^2)$, $\mathrm{Div}(30030 \cdot 30030) = \mathrm{Div}(p_1^2 \cdots p_6^2)$. The listed constant profiles with $m\geq2$ have $\delta_{\mathrm{apex}}=0$ by the proper-period cancellation of Lemma 9.7c; the one-axis profile of $\mathrm{Div}(4)$ has $\delta_{\mathrm{apex}}=1/3$ and is excluded from that closure assertion.

$\mathrm{Div}(900)$ verified at $\delta_{\mathrm{apex}} = 0$ via helix-lattice viewer instrument (v2.7.13, preserved).

<a name="kernel-L3395"></a>

## III.3 Asymmetric primitive class

**Source:** v3.0-alpha §D Def D.1.  
**v3.0 location:** Part III / III.3.  
**Status:** definitional.

<!-- id: DEF-D.1-ASYMMETRIC-PRIMITIVE | register: definitional | status: definitional | provenance: original | depends: 9.7 -->
**Definition D.1 (Asymmetric Primitive, v3.0-alpha, preserved).** For $n \in \mathbb{N}_{>0}$ with prime factorization $n = \prod_{i=1}^{m} p_i^{a_i}$ under canonical prime ordering $p_1 < p_2 < \cdots < p_m$, the *exponent signature* of $n$ is $\sigma(n) := (a_1, a_2, \ldots, a_m)$.

For $n>1$, the atom $\mathrm{Div}(n)$ is an *asymmetric primitive* iff its nonempty canonical exponent word is weakly decreasing: $a_1\geq\cdots\geq a_m\geq1$. The unit atom $\mathrm{Div}(1)$ has empty signature and is treated separately; it is not assigned a strict/constant subclass by vacuity.

**Sub-classes by strictness:**
- **Constant signature** (symmetric boundary): $a_1 = a_2 = \cdots = a_m$.
- **Strictly decreasing signature** (strict interior): $a_1 > a_2 > \cdots > a_m$.

**Naming note.** The asymmetric primitive class is the monotone-ordered nonunit class; constant and strictly decreasing words are named boundary/interior examples, with other weakly decreasing words also present (for example $(3,2,2)$). The unit is outside this subclass convention.

<a name="kernel-L3412"></a>

## III.4 Mixed and non-monotone atoms

**Source:** v3.0-alpha §D Def D.1 closing paragraph.  
**v3.0 location:** Part III / III.4.  
**Status:** structural scope.

Atoms with non-monotone signature lie *outside* the asymmetric primitive class. Example: $\mathrm{Div}(75) = \mathrm{Div}(3 \cdot 5^2)$ has signature $(1, 2)$ under canonical prime ordering — non-monotone.

Classification of non-monotone atoms is deferred (open structural question). Some non-monotone atoms admit re-ordering of primes to monotone signature; the canonical-ordering convention prevents trivializing the question.

<a name="kernel-L3422"></a>

## III.5 Primorials (symmetric boundary)

**Source:** v3.0-alpha §D D.2.a (primorial family); Thm K.2 atom-local (v2.7.14).  
**v3.0 location:** Part III / III.5.  
**Status:** structural; unconditional fingerprints per family.

The $n$-th primorial is $P_n := \prod_{i=1}^{n} p_i$ with signature $(1, 1, \ldots, 1)$ on $n$ primes. The atom $\mathrm{Div}(P_n)$ is the Boolean cube $P_2^{\square n}$ (Thm K.2, atom-local, Part V / V.14). Invariants: $\tau(P_n) = 2^n$, $\Omega_{\max}(P_n) = n$, polygon multiset $\{2\}^n$.

First instances: $P_1 = 2$, $P_2 = 6$, $P_3 = 30$, $P_4 = 210$, $P_5 = 2310$, $P_6 = 30030$.

**Basis vs complement primorials.** The basis primorial $\mathrm{Div}(30)$ (on $\{2, 3, 5\}$) and the complement primorial $\mathrm{Div}(1001) = \mathrm{Div}(7 \cdot 11 \cdot 13)$ are the canonical Boolean cubes in FVLT's $720/1001$ architecture (Part V / V.4). The complement primorial is a primorial *on the complement primes*, not on the first three primes — the family is closed under prime-support choice.

$\mathrm{Div}(P_n)$ has the full automorphism group $S_n$ acting on primes — the symmetric boundary of the asymmetric primitive class. Part II / II.22.7 (§13.7) gives the Fock-space primorial classification.

<a name="kernel-L3436"></a>

## III.6 Factorials (Legendre signature)

**Source:** v3.0-alpha §D D.2.b (factorial family).  
**v3.0 location:** Part III / III.6.  
**Status:** structural; unconditional.

The factorial $k!$ has exponent signature determined by Legendre's formula: $a_p(k!) = \sum_{j \geq 1} \lfloor k/p^j \rfloor$. Weakly decreasing across primes by Legendre; often strictly decreasing, but repeated tail exponents occur when several large primes enter the support with exponent $1$:

- $3! = 6$, signature $(1, 1)$ — weakly but not strictly decreasing
- $5! = 120$, signature $(3, 1, 1)$
- $6! = 720$, signature $(4, 2, 1)$ — **strictly** decreasing on its support
- $7! = 5040$, signature $(4, 2, 1, 1)$ — strictness fails at tail

The prime support of $k!$ is exactly the primes $\leq k$. Strict decrease across the entire support is a special case; $4!=24$ has signature $(3,1)$ and is strictly decreasing, while $6!=720$ has the three-prime strictly decreasing signature $(4,2,1)$. The latter is a local Part V instance, with no firstness claim.

Among these small factorials, $2!,3!,4!,5!,6!,7!$ are highly composite only where the defining record condition is met; specifically $5!=120$, $6!=720$, and $7!=5040$ are HCN, as are $2!,3!,4!$. This is a bounded list, not a claim about all factorials.

<a name="kernel-L3453"></a>

## III.7 Superprimorials (staircase signature)

**Source:** Rmk 9.7l (v2.7.14); v3.0-alpha §D D.2.c.  
**v3.0 location:** Part III / III.7.  
**Status:** unconditional / structural.

The $n$-th superprimorial is $\mathrm{Sp}_n := \prod_{i=1}^{n} p_i^{n - i + 1}$, with signature $(n, n-1, \ldots, 2, 1)$ — the staircase. Strictly decreasing by construction.

<!-- id: RMK-9.7l-SUPERPRIMORIAL-SIGNATURE | register: remark | status: unconditional | provenance: original | depends: 9.7, 9.7h, 9.7j, 9.7k -->
**Remark 9.7l (Superprimorial Polygon Signature, v2.7.14, preserved, unconditional).** For $\mathrm{Sp}_n = \prod_{i=1}^{n} p_i^{n-i+1}$, the polygon-order multiset is the *consecutive run*
$$
\{a_i + 1\}_{i=1}^{n} \;=\; \{2, 3, \ldots, n+1\}.
$$
Every polygon order from digon to $(n+1)$-gon appears in the local comb at any divisor, each exactly once.

**Three equivalent readings:** polygon assembly (Part II / II.16), spin profile $(n/2, (n-1)/2, \ldots, 1/2)$, product crystal $V_{1/2} \otimes V_1 \otimes \cdots \otimes V_{n/2}$ (Part II / II.17).

**Lattice constants:** $\tau(\mathrm{Sp}_n) = (n+1)!$, $\Omega_{\max}(\mathrm{Sp}_n) = T_n = n(n+1)/2$, $|\mathrm{comb}(d)| = T_n + 1$. For $\mathrm{Sp}_6$: $\tau = 5040 = 7!$, $\Omega_{\max} = 21$, multiset $\{2, 3, 4, 5, 6, 7\}$.

**Scope of characterization (preserved).** The polygon-order multiset is invariant under permutation of which prime carries which exponent. The multiset is the *family classifier* (staircase profile on $n$ primes); identifying $\mathrm{Sp}_n$ specifically requires (i) prime support $= \{p_1, \ldots, p_n\}$, the $n$ smallest primes; and (ii) anti-correlation rule $a_{p_i}$ decreasing in $p_i$.

<a name="kernel-L3474"></a>

## III.8 Highly composite numbers (Ramanujan's class)

**Source:** v3.0-alpha §D D.2.d (HCN family).  
**v3.0 location:** Part III / III.8.  
**Status:** structural.

$n$ is *highly composite* (Ramanujan, 1915) iff $\tau(m)<\tau(n)$ for every positive $m<n$. The unit $n=1$ is included by the vacuous condition and has empty prime support. For $n>1$, the exponent signature is weakly decreasing along increasing prime support; the least exponent is $1$ except at $n=4$ and $n=36$, whose signatures are $(2)$ and $(2,2)$, respectively (Ramanujan, 1915).

HCN sequence: $1, 2, 4, 6, 12, 24, 36, 48, 60, 120, 180, 240, 360, 720, 840, 1260, 1680, 2520, 5040, \ldots$

Examples of overlaps within the displayed range: factorials $\{2,6,24,120,720,5040\}$; primorials $\{2,6\}$; superprimorials $\{2,12,360\}$. These finite lists do not assert exhaustive intersections; in particular $\mathrm{Sp}_4=75600$ is not HCN.

$720$ is the 14th HCN when $1$ is included (13th among HCN greater than $1$) — an atom-local fact used in Part V.

<a name="kernel-L3488"></a>

## III.9 Multi-prime shells

**Source:** v3.0-alpha §D framing of multi-prime atoms.  
**v3.0 location:** Part III / III.9.  
**Status:** structural.

Atoms with several primes activated form their own structural class: $720$ ($3$ primes), $720720$ ($6$ primes), $\mathrm{Sp}_n$ for $n \geq 3$, primorial $P_n$ for $n \geq 2$. Multi-prime shells admit basis/complement architecture (Part V / V.4) when the prime set splits naturally into named subsets.

<a name="kernel-L3496"></a>

## III.10 Fiber compatibility and non-crystallographic regimes

**Source:** Note 9.7i (v2.7.14); §9.5 (v2.7.14).  
**v3.0 location:** Part III / III.10.  
**Status:** interpretive / unconditional (per-block).

<!-- id: NOTE-9.7i-FIBER-COMPATIBILITY | register: note | status: interpretive | provenance: original | depends: 9.7, 9.7b, 9.7c, 9.7e, 9.7h -->
**Note 9.7i (Fiber-Level Non-Crystallographic Symmetry, v2.7.14, preserved).** Two distinct axes on local fiber orders $n_i = a_i + 1$:
- **Local crystallographic status:** $n_i \in \{1, 2, 3, 4, 6\}$ (classical orders allowed by the crystallographic restriction theorem in the plane).
- **Global compatibility:** $n_i \mid m$ (the local cyclic-group order embeds into the global $m$-fold phasing as a subgroup).

These conditions are distinct. For $m = 6$, global compatibility implies local crystallographic status (since $n_i \mid 6 \implies n_i \in \{1, 2, 3, 6\} \subset \{1, 2, 3, 4, 6\}$), but the converse fails: $n_i = 4$ is locally crystallographic yet globally incompatible at $m = 6$ ($4 \nmid 6$). A square fiber inside hexagonal global phasing differs structurally from a pentagon — the square shares 2-fold rotational symmetry with the hexagon, while the pentagon shares no non-trivial rotational symmetry.

**Independence witnesses at $m = 6$ (2×3 grid, preserved):**

|  | crystallographic + globally compatible | crystallographic, globally incompatible | non-crystallographic |
|---|:---:|:---:|:---:|
| **profile symmetric** | $\mathrm{Div}(30030)$, $a = (1^6)$, $\delta_{\mathrm{apex}} = 0$ | $a = (3^6)$, $n = (4^6)$, $\delta_{\mathrm{apex}} = 0$ | constant-quintic $a = (4^6)$, $n = (5^6)$, $\delta_{\mathrm{apex}} = 0$ |
| **profile asymmetric** | $a = (1^5, 5)$, $\delta_{\mathrm{apex}} = 31/36$ | $a = (3, 1^5)$, $\delta_{\mathrm{apex}} = 5/8$ | $\mathrm{Div}(720720)$, $a = (4, 2, 1^4)$, $\delta_{\mathrm{apex}} = 1.864204$ |

All six cells inhabited by explicit examples. The constant-quintic settles that fiber non-crystallographic symmetry does not imply $\delta_{\mathrm{apex}} > 0$ (every fiber is a pentagon at $m = 6$, yet $\delta_{\mathrm{apex}} = 0$ by Lem 9.7c). The constant-quartic $a = (3^6)$ settles that global incompatibility does not imply $\delta_{\mathrm{apex}} > 0$ either. *Profile asymmetry, fiber crystallographic status, and fiber global compatibility are three distinct diagnostics.*

> *The pentagon and the strain are different witnesses. The square and the strain are different witnesses. The strain itself is neither — it is the phase-weighted Fourier residual of the multiplicity profile, a separate diagnostic coexisting with both fiber-compatibility regimes.*

**§9.5 Prime-clean fibers (preserved).** A fiber is *prime-clean* iff its order is prime. Prime-clean fibers admit the simplest cyclic-character readout (Z/p Z); composite fibers admit subgroup structure that complicates the harmonic register. Prime-clean fiber definitions are referenced from Part II / II.16 (CRT fibered presentation).

<a name="kernel-L3522"></a>

## III.11 Goldbach resonance atlas

**Source:** §6.1, §6.2, §6.3, §6.4, Def 6.1, Thm 6.2, Thm 6.3 (v2.7.14).  
**v3.0 location:** Part III / III.11.  
**Status:** unconditional / conditional (per-block).

The Goldbach atlas is the regime of resonance arising from prime-pair structure under the Goldbach conjecture.

<!-- id: DEF-6.1-RESONANT-PAIRS | register: definitional | status: definitional | provenance: original | depends: none -->
**Definition 6.1 (Resonant Pairs, preserved).** For even $N \geq 4$, a *resonant pair* is an unordered pair $\{p, q\}$ of primes with $p + q = N$. The Goldbach conjecture asserts that every even $N \geq 4$ has at least one resonant pair.

<!-- id: THM-6.2-RESONANCE-PURITY | register: conditional | status: open | provenance: original | depends: 6.1 -->
**Historical Theorem 6.2 (Resonance Purity; open).** The proposed no-inter-pair-leakage assertion is a research question. A resonant prime pair $\{p,q\}$ with $p+q=N$ supplies arithmetic input data, but no cross-channel energy functional, pairing rule, or orthogonality proof is specified here. No unconditional purity or vanishing off-diagonal term is claimed.

<!-- id: THM-6.3-CONDITIONAL-COVERAGE | register: proved | status: conditional | provenance: original | depends: 6.1, Goldbach -->
**Theorem 6.3 (Conditional Coverage, preserved, conditional on Goldbach).** Under the Goldbach conjecture, every even $N \geq 4$ admits resonant-pair coverage in the harmonic register. *(Status preserved verbatim: conditional on Goldbach.)*

<!-- id: ALG-6.4-ALGORITHM | register: definitional | status: definitional | provenance: original | depends: 6.1 -->
**Algorithm 6.4 (model-scoped).** For even $N$, enumerate candidate primes $p\leq N/2$, test $N-p$ for primality, and output each pair. With a precomputed primality table through $N$, each lookup is $O(1)$ in a word-RAM model after sieve preprocessing; without such a table, total cost depends on the chosen primality test and bit model. The printed $O(\pi(N/2)\log N)$ bound is not asserted without those assumptions.

In the measurement-instrument reading, each resonant pair is modeled as seeding a phase-locked region at $p/N$ of approximate width $1/\sqrt{pq}$ (Part II / II.23.5, Rmk II.23.5); tongue occupancy gives an operational, interpretive classification of signal Goldbach-coherence.

<a name="kernel-L3544"></a>

## III.12 Generalized shell regimes

**Source:** §8.2 (v2.7.14); §8.3 Rmk 8.5c–e resolution/selection half.  
**v3.0 location:** Part III / III.12.  
**Status:** structural.

<!-- id: SEC-8.2-SUB-SHELL | register: definitional | status: definitional | provenance: original | depends: 8.1 -->
**§8.2 Sub-Shell Extension (v3.2.0 scoped).** In the worked factorial-shell instance, $N_0 = 720$. The framework extends to sub-shells (e.g., $\mathrm{Div}(N_t^* \mid N_0)$ under lens contraction, Part IV / IV.1) and to multi-prime extensions ($\mathrm{Div}(720720)$, $\mathrm{Div}(\mathrm{Sp}_n)$). Generalized shell regimes connect to asymmetric / primorial classes (Part III / III.3, III.5).

**§8.3 DFT resolution and shell-selection (Rmk 8.5c–e half, preserved).** The sliding $E_q$ scanner instrument (Part II / II.8) has resolution determined by the shell size and a selection rule for the operating $q$. The resolution constraint and shell-selection rule are atlas-level facts about the regime, not instrument-level mechanics.

<a name="kernel-L3555"></a>

## III.13 Primorial sampling classification

**Source:** §8.3 (v2.7.14).  
**v3.0 location:** Part III / III.13.  
**Status:** structural.

<!-- id: SEC-8.3-PRIMORIAL-SAMPLING | register: definitional | status: definitional | provenance: original | depends: 8.2 -->
**§8.3 Primorial sampling sets (definitional core; classification open).** For an operating shell $N$ and primorial sampler $M=\prod B$, set $\Sigma(M,N)=\mathrm{Div}(N)\cap\mathrm{Div}(M)=\mathrm{Div}(\gcd(M,N))$. This finite identity determines the sample count $|\Sigma|=\tau(\gcd(M,N))$. The labels full, partial, and minimal require declared thresholds or an explicit occupancy statistic; without them they do not form a proved exhaustive three-class theorem. No inverse coprime-sector occupancy classification is inferred from non-normative Thm 13.19.

<a name="kernel-L3564"></a>

## III.14 Farey / Mandelbrot / Julia cousin atlas

**Source:** §9.6 (v2.7.14).  
**v3.0 location:** Part III / III.14.  
**Status:** interpretive.

<!-- id: SEC-9.6-COUSIN-ATLAS | register: remark | status: interpretive | provenance: original | depends: 9.1a -->
**§9.6 Shared Rational Skeleton (preserved).** The Farey spine of FVLT, the Mandelbrot-set parameter space, the Julia-set dynamics, and (third cousin) the Rogers–Ramanujan $q$-series / modular-form world share a common rational skeleton — the exponential-rational substrate of §9.1a — but operate on it through divergent readout machinery. FVLT reads through $\mathrm{Div}(N)$, Hasse-diagram metric, gcd-orbits, and Ramanujan subspace energies $E_q$. Rogers–Ramanujan reads through $\Gamma$-equivariance on the upper half plane, level-5 cosets, and complex-multiplication evaluations. The cousinhood is at the spine; the divergence is at the readout. The substrate-level pentagonal source of $\varphi$ shared by both routes is located in Part II / II.13 Rmk 9.3c; the structural non-collapse of the two φ-arrivals is Part V / V.14 Rmk K.3d.

<a name="kernel-L3573"></a>

## III.15 CVA / Divisor-RoPE atlas

**Source:** Rmk B.5 (v3.0-alpha); CVA bridge content.  
**v3.0 location:** Part III / III.15.  
**Status:** interpretive / research-track.

Cyclotomic Vernier Attention (CVA) and Divisor-RoPE are positional-prior instruments derived from FVLT structure. Cyclotomic factorization (Part IV / IV.9) governs the prime supports of visited atoms; CVA installs this as an attention bias in transformer architectures. The technical AI-application body lives at Part VI / VI.3; the atlas-regime perspective (which classes of atoms / regimes CVA is appropriate for) lives here. *L1a–L2 tier structure preserved as research-track scope.*

<a name="kernel-L3581"></a>

## III.16 Ontology atlas

**Source:** Note 9.7n framing (v2.7.13/14); v3.0-alpha §1.3 ontology-atlas mention.  
**v3.0 location:** Part III / III.16.  
**Status:** structural / research-track.

The ontology atlas applies the closure-of-description substrate (Part II / II.19) to typed property graphs (e.g., Serena's tissue graph, Part VI / VI.12). It is a non-canonical extension of $\Lambda_{\mathrm{desc}}$ in the sense of Part I / I.10: $\Sigma$ is observation-derived (typed predicates over Serena's property graph schema), and the resulting $\Lambda_{\mathrm{desc}}$ may diverge from $\mathrm{Div}(N)$.

Falsifiable per Note 9.7n containment scope (Part VII / VII.4): if the four conditions for substrate extraction (FCA closure, declared $\Omega_{\mathrm{desc}}$, declared bank assignment, computed phase orthogonality) cannot be verified for a candidate ontology, the kernel-theorem inheritance fails and the ontology atlas is research-track at most.

---

<a name="kernel-L3593"></a>

# Part IV — Dynamics and Walk Grammar

The substrate (Part I) is static. Movement on and across the atlas — walks — is the subject of Part IV. The grammar separates four registers (atom-internal Hasse motion, atlas-level motion between atoms, successor / transversal motion, carrier events through $0$) that must not be conflated (Rule 8). Walks built from these registers compose into trajectories with structured atom-class visitation patterns.

<a name="kernel-L3597"></a>

## IV.1 Walk-relative lens

**Source:** §1.5 preamble (v2.7.14); Rmk 1.3c reference.  
**v3.0 location:** Part IV / IV.1.  
**Status:** definitional / structural.

The trainer has a fixed reference lens $N_{\mathrm{base}}$ (often $720$), a current ambient lens $N_t$, and an operative or breathing sublens $N_t^*\mid N_t$. For a contraction of the reference view, take $N_t=N_{\mathrm{base}}$ and $N_t^*\mid N_{\mathrm{base}}$ (for example $360\mid720$); for an expanded ambient one may have $N_{\mathrm{base}}\mid N_t$, with the operative sublens specified separately. The scope map below selects the measured subset. These cases are distinct and do not imply a fixed three-term divisibility chain.

**Breathing lens.** A trajectory's viewer-pulse $N_t^*$ may oscillate ("breathe") around the base lens as walks visit lower-$\Omega$ atoms in the trajectory.

**Scope function.** The scope function $\mathrm{scope}(N_t, N_t^*)$ selects the instrument's *operative subset* of $\mathrm{Div}(N_t)$ for the current step. The scope function is an instrument choice; theorems proved under one scope function do not automatically lift to others.

**Non-lift of base-lens-specific theorems (Rmk 1.3c, preserved).** A theorem proved for $N_{\mathrm{base}} = 720$ — for example, the Fiedler value $\lambda_1(G_{720}) = 1/\varphi^2$ (Part V / V.14 Thm K.3) — does not automatically lift to $N_t \neq N_{\mathrm{base}}$. Lift behavior is theorem-specific; some lift (Thm K.2 structural identification), others do not (specific spectral values).

<a name="kernel-L3611"></a>

## IV.2 Structural motion in the atlas

**Source:** v3.0-alpha §B Def B.1.1, Def B.1.2.  
**v3.0 location:** Part IV / IV.2.  
**Status:** definitional.

<!-- id: DEF-B.1.1-STRUCTURAL-UNIT-COVER | register: definitional | status: definitional | provenance: original | depends: A.4 -->
**Definition B.1.1 (Structural Unit Cover, v3.0-alpha, preserved).** For $x \in \mathbb{N}_{>0}$ and prime $p$, the *structural unit cover* is
$$
\mathrm{Div}(x) \to \mathrm{Div}(p x).
$$
This is an atlas-Hasse cover in $(\mathcal{A}_{\mathbb{N}}, \leq_{\mathcal{A}})$. Inverse defined when $p \mid x$.

<!-- id: DEF-B.1.2-STRUCTURAL-COMPOSITE | register: definitional | status: definitional | provenance: original | depends: B.1.1 -->
**Definition B.1.2 (Structural Composite Move, v3.0-alpha, preserved).** For $x, a \in \mathbb{N}_{>0}$ with $a = \prod_i p_i^{e_i}$, the *structural composite move* is
$$
\mathrm{Div}(x) \to \mathrm{Div}(ax)
$$
equal to the composition of $\sum_i e_i$ structural unit covers along the corresponding prime axes. Atlas-lattice displacement vector $\sigma(a)$. Inverse defined when $a \mid x$.

**Register discipline (Rule 8 reminder).** $\mathrm{Div}(x) \to \mathrm{Div}(px)$ is *atlas-level* motion (between atoms); $d \to dp$ inside fixed $\mathrm{Div}(N)$ is *atom-internal Hasse* motion. The two registers are distinct; the recursion hinge of Part I / I.5 makes their formal shape coincide but does not collapse them.

<a name="kernel-L3633"></a>

## IV.3 Successor and transversal motion

**Source:** v3.0-alpha §B Def B.1.3.  
**v3.0 location:** Part IV / IV.3.  
**Status:** definitional.

<!-- id: DEF-B.1.3-SUCCESSOR | register: definitional | status: definitional | provenance: original | depends: A.4 -->
**Definition B.1.3 (Successor / Predecessor, v3.0-alpha, preserved).** For $x \geq 1$ (predecessor requires $x \geq 2$), the *successor / predecessor* move is
$$
\mathrm{Div}(x) \to \mathrm{Div}(x \pm 1).
$$
This is transversal motion external to $\leq_{\mathcal{A}}$. Consecutive atoms have trivial atlas-meet: $\gcd(x, x \pm 1) = 1$.

The successor move is the simplest atlas walk by itself (the Peano successor sequence $1, 2, 3, 4, \ldots$ visiting every atom in order).

<a name="kernel-L3648"></a>

## IV.4 Atom / jump / zero transition typology

**Source:** Rmk 9.3e (v2.7.7); Rmk 9.3f (v2.7.8).  
**v3.0 location:** Part IV / IV.4.  
**Status:** definitional.

<!-- id: RMK-9.3f-TRANSITION-TYPOLOGY | register: remark | status: definitional | provenance: original | depends: A.4, 9.3, 9.3a -->
**Remark 9.3f (Atom / Jump / Zero Typology, v2.7.8, preserved).** Operationally distinct transitions in a walk:

- **Atom.** Sign-preserving Hasse cover; single prime factor difference between $n$ and $n'$. (Equivalently: structural unit cover, Def B.1.1.)
- **Jump.** Polynomial-expression-required transition between nonzero values, where no single prime factor change suffices.
- **Zero.** Carrier event with $n = 0$ or $n' = 0$; requires signed-completion handling (Part I / I.4 + §C routing note, Part IV / IV.12).

**Test order.** Zero first (check whether endpoints touch the carrier hub), atom second (check whether a single prime distinguishes them), jump residual (otherwise).

**Operational keystone (preserved).** The typology is implementation vocabulary for the trainer's transition layer, *not* a partition theorem about all maps on $\mathbb{Z}$. The trainer's atom / jump / zero classification names what each transition does mechanically; mathematical claims (such as energy decomposition) build on the typology as a measurement scaffold.

<!-- id: RMK-9.3e-ZERO-CLAUSE | register: remark | status: interpretive | provenance: original | depends: 9.3, 9.3f -->
**Remark 9.3e (Zero Clause, v2.7.7, preserved).** $0$ is excluded from the atlas (Part I / I.4) for the structural reason that $\mathrm{Div}_{\mathrm{literal}}(0)$ has infinitely many divisors. In carrier-event motion, $0$ functions as the additive hub — *singular relative to positive divisor-lattice measurement, not singular absolutely*. Identity symmetry: $1$ is the multiplicative root; $0$ is the additive root; two roots, two layers.

**Canonical routing as instrument policy.** The signed walk policy $\pm 1 \to 0 \to m'$ — sign change via passage through $0$ — is an *instrument choice*, not a forced consequence. Alternative policies (sign change via $\pm 1 \to \mp 1$ without $0$ passage) are admissible under different chirality conventions (Part I / I.3).

<a name="kernel-L3670"></a>

## IV.5 Unit floor and fraction boundary

**Source:** Rmk 9.3g (v2.7.9).  
**v3.0 location:** Part IV / IV.5.  
**Status:** interpretive.

<!-- id: RMK-9.3g-UNIT-FLOOR | register: remark | status: interpretive | provenance: original | depends: 9.3, 9.3f -->
**Remark 9.3g (Unit Floor and Fraction Boundary, v2.7.9, preserved).** $1$ is the floor of multiplicative descent in two senses simultaneously:

- *Multiplicative identity:* $\mathrm{Div}(1) = \{1\}$ is the trivial atom; $1$ is the multiplicative root of every $\mathrm{Div}(n)$.
- *Register boundary:* below $1$, division produces fractions, which exit $\mathrm{Div}(N)$ into the slope register (Part IV / IV.6).

Three-stage route example: $|n| \to \cdots \to 1 \to 0 \to m'$ exhibits all three operational regimes — atom regime (descent through $\mathrm{Div}(|n|)$), zero event (carrier passage at $|n| = 1$), jump launch (transition $1 \to 0 \to m'$).

<a name="kernel-L3684"></a>

## IV.6 Difference–slope duality in walks

**Source:** Rmk 2.2a.1 (v2.7.9).  
**v3.0 location:** Part IV / IV.6.  
**Status:** interpretive.

<!-- id: RMK-2.2a.1-DIFFERENCE-SLOPE-DUALITY | register: remark | status: interpretive | provenance: original | depends: 2.2a -->
**Remark 2.2a.1 (Difference–Slope Duality, v2.7.9, preserved).** Two registers describe the same descent-through-zero walk:

- **Difference register (Newton/forward).** Forward differences $\Delta f, \Delta^2 f, \ldots$ live without denominators. Polynomial signature in this register is a sequence of integer differences.
- **Slope register (Taylor/standard).** Standard polynomial coefficients pick up factorial denominators $1/k!$. Binomial basis $\binom{x}{k} = (x)_k / k!$ makes the toll explicit.

**Load-bearing sentence (preserved).** *The denominator is not missing from the lattice register; it has not yet been introduced.*

**Carrier-usage independence guardrail.** The factorial denominator is *basis-change cost*, NOT a register-crossing diagnostic. Two worked counterexamples preserved:
- $[12, 4, 2, 1]$ atomic walk has standard-form denominator $6$
- $[6, 12, 30, 60]$ has a jump, standard-form denominator $1$

The examples show that denominator and transition type are distinct diagnostics; they do not establish statistical or logical independence across every possible walk and signature degree.

**Companion diagnostic architecture.** Three independent diagnostic axes (preserved):

| Axis | What it measures | Independent of |
|---|---|---|
| History | atom / jump / zero ribbon of visited transitions | denominator, degree |
| Signature | Newton interpolant degree | denominator, history |
| Translation cost | standard-form denominator | history, degree |

<a name="kernel-L3712"></a>

## IV.7 Lattice metric and polynomial signature degree

**Source:** Note 2.2a.2 (v2.7.9).  
**v3.0 location:** Part IV / IV.7.  
**Status:** interpretive.

<!-- id: NOTE-2.2a.2-LATTICE-METRIC-DEGREE | register: note | status: interpretive | provenance: original | depends: 2.2a, 2.2a.1, 2.2b -->
**Note 2.2a.2 (Lattice Metric ↔ Polynomial Degree, v2.7.9, preserved).** For descent-through-zero walks $|n| \to \cdots \to 1 \to 0 \to m'$:

- Visit count $= \Omega(n) + 3$
- Newton interpolant degree $\leq \Omega(n) + 2$
- Standard-form denominator divides $(\Omega(n) + 2)!$

The lattice distance $d(n,1)=\Omega(n)$ counts saturated Hasse steps, while an interpolant on the resulting samples has degree at most the sample count minus one. Equality of polynomial degree with $\Omega(n)$ is not implied; cancellations or a different walk can lower degree. The visit-count formula above applies only to the stipulated saturated descent with one visit per cover followed by $1\to0\to m'$.

Each prime factor counted with multiplicity contributes one saturated descent step to the node budget $\Omega(n)$; it need not contribute one degree to the interpolating polynomial. When samples use consecutive integer visit indices $t=0,1,\ldots,T$ and integer values, Newton forward differences have integer coefficients in the binomial basis $\binom{t}{j}$; conversion to the monomial basis introduces denominators dividing $T!$. No such factorial-denominator bound is asserted for arbitrary integer abscissae.

**Two senses of shell distinguished:** lattice shell ($\mathrm{Div}(N_0)$ up to $\Omega$) vs polynomial shell ($N_k = k!$ for standardization) — independent (Part I / I.6).

<a name="kernel-L3731"></a>

## IV.8 Affine atlas walks

**Source:** v3.0-alpha §B Rmk B.3 (with B.3.a, B.3.b).  
**v3.0 location:** Part IV / IV.8.  
**Status:** structural; unconditional closed forms.

<!-- id: RMK-B.3-AFFINE-FAMILY | register: remark | status: structural | provenance: original | depends: A.4, B.1 -->
**Remark B.3 (Affine Family $f_a^b(x) = ax + b$, v3.0-alpha, preserved).** For $a \in \mathbb{N}_{>0}$ and $b \in \{-1, 0, +1\}$, the affine recursion decomposes as one structural composite move ($\times a$, atlas-Hasse displacement $\sigma(a)$) followed by zero, one positive, or one negative successor.

**B.3.a — Iterates from $x_0 = 1$ for $b = +1$, $a \geq 2$ (preserved).** $x_n = (a^{n+1} - 1)/(a - 1)$ (repunit base $a$). Worked instances:
- $a = 1$: $x_n = n + 1$. Pure Peano successor.
- $a = 2$: $x_n = 2^{n+1} - 1$. The Mersenne sequence $3, 7, 15, 31, 63, 127, 255, 511, 1023, 2047, \ldots$.
- $a = 3$: $x_n = (3^{n+1} - 1)/2$. The 3-adic-flavored sequence $4, 13, 40, 121, 364, 1093, \ldots$ — literally the upper branch of Collatz iterated.

**B.3.b — Iterates for $b=-1$, $a\geq2$ (corrected).** The fixed point $x^*=1/(a-1)$ is an integer at $a=2$ and is noninteger for integer $a>2$. On the positive-integer domain, an orbit with $x_0>x^*$ grows without bound; the fixed orbit stays fixed. An initial value below $x^*$ need not remain in the positive-integer domain. For $a=2$ from $x_0=2$, $x_n=2^n+1$ (Fermat-flavored; classical Fermat numbers occur at $n=2^k$).

<a name="kernel-L3747"></a>

## IV.9 Cyclotomic structure of visited atoms

**Source:** v3.0-alpha §B Rmk B.5 + B.3.c.  
**v3.0 location:** Part IV / IV.9.  
**Status:** structural; unconditional cyclotomic factorization (classical); interpretive CVA bridge.

<!-- id: RMK-B.5-CYCLOTOMIC-STRUCTURE | register: remark | status: interpretive | provenance: original | depends: B.3, classical-cyclotomic -->
**Remark B.5 (Cyclotomic Factorization of Visited Atoms, v3.0-alpha, preserved).** The atoms visited by $f_a^{+1}$ iteration from $x_0 = 1$ have prime supports governed by cyclotomic factorization:
$$
a^n - 1 \;=\; \prod_{d \mid n} \Phi_d(a),
$$
so for $x_n = (a^{n+1} - 1)/(a - 1) = \prod_{d \mid (n+1),\, d > 1} \Phi_d(a)$, the prime support of $\mathrm{Div}(x_n)$ is the union of prime supports of $\Phi_d(a)$ for $d \mid (n+1), d > 1$. Signature shape determined by multiplicities $v_p(\prod_d \Phi_d(a))$.

**Worked instances at $a = 2$ (preserved):**
- $x_3 = 15 = 3 \cdot 5$ — Boolean cube (Part III / III.5)
- $x_4=31$ — Mersenne prime; $\mathrm{Div}(31)=\{1,31\}$ is a two-element prime atom
- $x_5 = 63 = 3^2 \cdot 7$ — asymmetric, signature $(2, 1)$ on $(3, 7)$

**B.3.c — Trajectories cut across §D atom classes (preserved).** No §D (Part III) class preference. The trajectory respects neither symmetric nor asymmetric class boundaries; the atom-class of each visited atom is determined by the cyclotomic factorization of $a^{n+1} - 1$, which is *transversal* to §D's signature-shape axis.

**CVA-bridge cross-reference.** The cyclotomic factorization structure connects affine walks to Cyclotomic Vernier Attention (Part III / III.15 atlas-regime; Part VI / VI.3 technical application). Interpretive structural cross-reference; not a theorem.

<a name="kernel-L3769"></a>

## IV.10 Lattice-conditioned walks

**Source:** v3.0-alpha §B Rmk B.4.  
**v3.0 location:** Part IV / IV.10.  
**Status:** definitional.

<!-- id: RMK-B.4-LATTICE-CONDITIONED | register: remark | status: definitional | provenance: original | depends: B.1, 9.3f -->
**Remark B.4 (Lattice-Conditioned Walks, v3.0-alpha, preserved).** A *lattice-conditioned walk* is a walk whose next move depends on a property of the current atom readable from atom-local data — typically a prime-exponent coordinate $v_p(x)$.

**Components:** predicate over current atom (e.g., $v_2(x) \geq 1$), branch moves (one per predicate value), initialization parameters.

The conditional is **atom-local**: $v_p(x)$ readable in $O(1)$ from the exponent vector. The walk reads this single coordinate and selects one of two moves in the §B grammar.

**Generalizations.** Syracuse, $aT + b$ family, other generalized Collatz walks — all parameterized by the predicate and branch choices.

<a name="kernel-L3784"></a>

## IV.11 Collatz as paradigmatic atlas dynamics

**Source:** v3.0-alpha §B Rmk B.4 (Collatz instance).  
**v3.0 location:** Part IV / IV.11.  
**Status:** definitional / open.

The canonical lattice-conditioned walk is Collatz:
$$
\mathrm{Collatz}(x) \;=\; \begin{cases} x / 2 & \text{if } v_2(x) \geq 1 \\ 3x + 1 & \text{if } v_2(x) = 0 \end{cases}
$$

- $x / 2$ is a structural unit cover (downward along the 2-axis): $\mathrm{Div}(x) \to \mathrm{Div}(x/2)$ — **atlas-level**, not atom-internal.
- $3x + 1$ is a mixed affine move: $\mathrm{Div}(x) \to \mathrm{Div}(3x) \to \mathrm{Div}(3x + 1)$ — structural ×3 followed by successor.

**Collatz conjecture in atlas language (open).** Every positive starting integer is conjectured to *reach* $\mathrm{Div}(1)$ under the stated switch. If a terminating walk is desired, declare $1$ absorbing; the unmodified map continues $1\to4\to2\to1$.

The conjecture remains open. The atlas reformulation does not solve it; it relocates the problem inside the framework's vocabulary (Part I substrate, Part IV / IV.10 lattice-conditioned move grammar).

<a name="kernel-L3802"></a>

## IV.12 Signed walks, winding, and carrier events

**Source:** §C companion-spine (Phase 1.a complete); routing only.  
**v3.0 location:** Part IV / IV.12.  
**Status:** routed.

Signed atlas walks operate on $\mathcal{A}_{\mathbb{Z}}^{\times}$ (Part I / I.3). Walks crossing $x = 0$ require signed-completion handling (Rmk 9.3f zero clause, Part IV / IV.4). Winding number for atlas walks lives in the companion-spine §C body.

**§C companion-spine routing note (terse, per Robin's File 1 verdict 2).** §C body in companion-spine develops signed completion formally: Def C.1 (signed atom), Rmk C.2 (chirality convention, load-bearing definitional choice — negative atoms carry reversed helix orientation $\theta \mapsto -\theta$ relative to positive counterparts), C.3 (invariants under chirality), C.7 (grammar handoff to §E). Cross-section coherence with §G: three orthogonal $\mathbb{Z}/2$ involutions — chirality $\chi$ (realized by the same orientation reversal that Rmk C.2 uses for signed completion's negative sheet; a distinct involution), Weyl reflection $w$ (§G representation-readout level), signed completion (atlas-level Part I / I.3) — declared distinct in v3.0; coupling deferred. Phase 1.a green; four flags applied during audit. Full §C body remains routed; body-inclusion is post-v3.0.

<a name="kernel-L3812"></a>

## IV.13 Open trajectory questions

**Source:** §E companion-spine (Phase 1.a complete); routing only.  
**v3.0 location:** Part IV / IV.13.  
**Status:** routed / open.

Open trajectory questions are the subject of the companion-spine §E body.

**§E companion-spine routing note (terse, per Robin's File 1 verdict 2).** §E body in companion-spine develops signed atlas dynamics: Def E.1 (signed atlas walk), carrier-event taxonomy (subtypes of Rmk 9.3f zero events including sign-crossing through carrier hub), Def E.4 (phase transport — **definitionally open**: phase transport between distinct prime bases is not yet declared canonical), classification (bounded vs unbounded as discrete analog of Julia bounded/escape sets; parameter-space analogies; higher-degree polynomial walks; non-deterministic walks), winding-sensitive dynamics. **Foundational open question E.4 (preserved):** until phase transport between distinct prime bases is declared, inter-atom winding is operational rather than canonical. **§G.9 candidate resolution route (preserved):** $q$-deformation via $U_q(\mathfrak{sl}_2)$'s natural $R$-matrix at intermediate $q$ provides a candidate canonical structure. Terminology collision flagged: §E.2 "jump event" is the sign-crossing subtype of Rmk 9.3f "jump" (atom-jump-zero typology); the kernel-level term is broader. Phase 1.a green; seven flags applied during audit. Full §E body remains routed; body-inclusion is post-v3.0.

---

<a name="kernel-L3824"></a>

# Part V — The 720 Factorial-Shell and 1001 Complement Instance

Part V preserves the local $720$ factorial-shell and $1001$ complement construction. This is an *instrumentation choice* justified by named criteria (closure exhaustion, loop topology threshold, basis/complement architecture, and $S_6$ context in its own group register), not a substrate selection. Part V locates $\mathrm{Div}(720)$ inside the atlas (Part I), inside the atlas-classification (Part III), and inside the specific $720/1001$ bridge instance.

> *$\mathrm{Div}(720)$ is a locally selected factorial-shell instance. It is **not** the substrate. It is **not** "the atlas." It is one atom among $\mathcal{A}_{\mathbb{N}}$, distinguished only under the criteria named in this Part.*

<a name="kernel-L3830"></a>

## V.1 Why the 720 instance is local, not substrate

**Source:** v3.0-alpha §D.4.c framing; §8 preamble (v2.7.14); v3.0 atlas-first reframing.  
**v3.0 location:** Part V / V.1.  
**Status:** interpretive.

The v3.2.0 reframing principle: $\mathrm{Div}(720)$ is a worked factorial-shell / bridge instance. The substrate is the positive atlas $\mathcal{A}_{\mathbb{N}}$ (Part I / I.2); $\mathrm{Div}(720)$ is one atom in $\mathcal{A}_{\mathbb{N}}$.

**Why this matters.** In v2.7.14, theorems and definitions about $\mathrm{Div}(720)$ were framed as if $\mathrm{Div}(720)$ were the substrate. In v3.2.0, they are framed as *atom-local* facts about the 720 factorial-shell instrument choice. Theorem content is unchanged; the universe-of-discourse is reframed.

**Multiple local roles converge at $\mathrm{Div}(720)$ in the $k=6$ factorial-shell context:**

| Role | Source |
|---|---|
| Factorial $6!$ | Part III / III.6 |
| Highly composite (14th including $1$; 13th excluding $1$) | Part III / III.8 |
| Three-prime strictly decreasing factorial signature $(4,2,1)$ | Part III / III.6 |
| Asymmetric primitive with closure exhaustion + loop topology | Part V / V.10, V.15 |
| First substrate-level $\varphi$-realization via $P_5$ chain | Part V / V.14 Thm K.3 |
| Basis/complement architecture active | Part V / V.4 |
| $S_6$ group context; factorial-shell maximality open | Part V / V.16 |

The convergence of named criteria is what makes $\mathrm{Div}(720)$ the selected 720 factorial-shell instance — selected without becoming a global center.

<a name="kernel-L3854"></a>

## V.2 Selection of $N_0 = 720$

**Source:** Thm 8.20h.3 (v2.7.6); v3.0-alpha §D.4.a (motive reframed to canonical-instrument-atom selection).  
**v3.0 location:** Part V / V.2.  
**Status:** verified local facts; global selection/exhaustiveness open.

<!-- id: THM-8.20h.3-SELECTION-OF-N0 | register: conditional | status: open | provenance: original | depends: 8.14a, 8.20h.2 -->
**Historical Theorem 8.20h.3 (720 factorial-shell selection; global uniqueness withdrawn).** The earlier all-$k$ uniqueness assertion is not established. The following named tests describe the local $6!$ bridge instance and constitute a selection *criterion*, not a proved theorem selecting it uniquely among every factorial shell:

1. Closure exhaustion: $\varphi(\prod B')=k!$ for the specified complement construction (Thm 8.14a, Part V / V.15).
2. Complement closure index $r=3$ (Rmk 8.20h.2, Part V / V.10).
3. The fixed basis $B=\{2,3,5\}$ and complement $B'=\{7,11,13\}$ in the 720/1001 construction (Part V / V.4).
4. Strictly decreasing three-prime factorial signature $(4,2,1)$ on $B$.

At $k=6$, the displayed arithmetic and fixed-basis architecture verify these local properties. At $k=5$, an $r=3$ complement can meet criterion 2, while its totient is $720\neq120=5!$, so criterion 1 fails; the old claim that every $k<6$ fails criterion 2 was false. A bounded check at small $k$ does not establish the asserted failure for every $k>6$. The fixed basis $B$ confines the stated bridge construction; no conclusion about all alternative bases or all factorial shells follows without an exhaustion proof.

*Open status:* establish or refute all-$k$ uniqueness after defining the admissible basis/complement choices and proving the closure-exhaustion bound. $\mathrm{Div}(720)$ remains the $k=6$ output of the factorial-shell phasor scan (ALG-1), which is a local constructive fact.
<a name="kernel-L3871"></a>

## V.3 $\mathrm{Div}(720)$ as $5 \times 3 \times 2$ atom

**Source:** v3.0-alpha §D.4.a; Thm K.2 atom-local (v2.7.14).  
**v3.0 location:** Part V / V.3.  
**Status:** unconditional (atom-local).

$720 = 6! = 2^4 \cdot 3^2 \cdot 5$, signature $(4, 2, 1)$ on $(2, 3, 5)$. Atom invariants:

- $\tau(720) = 5 \cdot 3 \cdot 2 = 30$
- $\Omega_{\max}(720) = 4 + 2 + 1 = 7$
- Polygon multiset $\{5, 3, 2\}$ (pentagon, triangle, digon)
- Thm K.2 atom-local: $G_{720} \cong P_5 \square P_3 \square P_2$ (Part V / V.14)
- $59$ covering edges in $G_{720}$

<a name="kernel-L3885"></a>

## V.4 Basis–complement architecture

**Source:** §8.4 (v2.7.14); Rmk 9.7f 720/1001-instantiation half (v2.7.13).  
**v3.0 location:** Part V / V.4.  
**Status:** definitional / unconditional.

The basis primes are $B = \{2, 3, 5\}$, supporting $720 = 2^4 \cdot 3^2 \cdot 5$. The complement primes are $B' = \{7, 11, 13\}$, supporting $1001 = 7 \cdot 11 \cdot 13$. The product $720720 = 720 \cdot 1001 = 2^4 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13$ is the ambient lcm lattice for this $720/1001$ bridge instance.

**Rmk 9.7f (720/1001 instantiation half, preserved).** $\mathrm{Div}(30)$ and $\mathrm{Div}(1001)$ are congruent Boolean cubes (Part II / II.16): the basis cube over $\{2, 3, 5\}$ and the complement cube over $\{7, 11, 13\}$. Their geometric congruence follows from their shared squarefree three-prime multiplicity profile $(1, 1, 1)$.

This grounds the basis/complement bridge of the FVLT $720/1001$ lens architecture as a *congruence of crystals*, not merely a pairing of numbers.

**Strain non-additivity at $720720$ (preserved).** Apex defect does NOT split additively under poset join:
$$
\delta_{\mathrm{apex}}(720720) \;=\; 1.864204 \;\neq\; 0.892582 + 0 \;=\; \delta_{\mathrm{apex}}(720) + \delta_{\mathrm{apex}}(1001).
$$
At $m = 3$ in $\mathrm{Div}(1001)$ standalone, the three complement primes get all three cube roots of unity as phases, and profile $(1, 1, 1)$ cancels by character orthogonality. At $m = 6$ inside $\mathrm{Div}(720720)$, those same primes occupy positions $3, 4, 5$ with phases $(\pi, 4\pi/3, 5\pi/3)$ — three of the six sixth roots of unity but *not* a complete orthogonality basis; constant profile no longer cancels.

> *Constant-profile cancellation is $m$-relative. A crystal that closes alone may not close inside a join: the join absorbs its primes into a larger orthogonality system in which the cancellation must be recomputed.*

The basis–complement architecture's behavior under join — including the strain non-additivity above — is one of the structural facts that the Free Navigation Extension (ANL-2) makes systematically navigable. Under ANL-2's four-layer stack, the classical arithmetic backend supplies factorizations, the cached lattice assembly uses CRT component reuse plus global axis recomposition to construct $\mathrm{Div}(N)$ at any scale, and instruments subscribe to the resulting shared state. The C3 experiment (May 24, 2026; `c3_verdict.md`) empirically confirms that the phasor stack recovers the product structure $G_{720720} \cong G_{720} \square G_{1001}$ (Level 1 PASS, 240 vertices, 832 edges) but does *not* distinguish the specific $\mathrm{Br}_3^{\mathrm{pos}}$ bridge pairings (Level 2 PARTIAL); bridge architecture remains a separate-layer phenomenon, opening RES-3 / ALG-4 as the next research-track question.

**Layer separation (RES-2 closure, May 14, 2026).** The basis/complement architecture described in this section operates at the *divisor-lattice geometry* layer (Hasse covers, gcd-class congruence, Boolean-cube structure of $\mathrm{Div}(30)$ and $\mathrm{Div}(1001)$). The cyclotomic-order stratification of Algorithm Note ALG-2 operates at the *cyclotomic-spectrum* layer (gcd-indexed orders $m_0, m_{\mathrm{plot}}, m_1$ of integer-$N$ phasor values). Experiment D3 tested whether the small-$N$ cyclotomic spectrum at $s = 720$ shows complement-prime enrichment relative to the structural baseline $\#\{d \mid s : d \leq W/\ell, \, s/d \text{ even}\}$; observed counts matched baseline exactly at every tested prime coprime to $s$. The hypothesis (RES-2) was falsified, confirming that the two layers are not directly coupled at this level of observation. See `res_2_complement_prime_spectrum_draft.md` (closure) and `d3_verdict.md`.

**Basis primes as smallest atomic ratios (ALG-3 phasor-side reading).** At $s = N_0 = 720$, the continuous-$N$ phasor winding (Algorithm Note ALG-3) recovers the 240 comparable divisibility-pair ratios of $\mathrm{Div}(720)$; the combinatorial atomicity test on those ratios isolates exactly the 59 Hasse covers, whose ratios are drawn from $\{2, 3, 5\}$ — the basis primes. The basis-prime support of $720$ is therefore the phasor-side identification of the smallest non-trivial atomic ratios in the divisor lattice: basis primes are *characterized* as the atoms of $\mathrm{Div}(720)$ visible to ALG-3's recovery, not merely *postulated* as such. See Algorithm Note ALG-3.

<a name="kernel-L3911"></a>

## V.5 The 37-node basis/complement instrument

**Source:** §1.4 + §8.4a 37-node framing (v2.7.14); Rmk 1.2a (v2.7.14).  
**v3.0 location:** Part V / V.5.  
**Status:** structural.

The 37-node instrument $\mathrm{Div}(720) \cup \mathrm{Div}(1001)$ is a constrained sub-topology of $\mathrm{Div}(720720)$, joined at the unit $1$:
$$
G_{\mathrm{Exp}} \;=\; G_{720} \cup_{\{1\}} G_{1001}.
$$
$30 + 8 - 1 = 37$ nodes; $59 + 12 = 71$ Hasse covers; isometric subgraph of the full fused $G_{720720}$ (240 nodes, 832 covers); $203$ missing mixed-support nodes do not create shortcuts.

The 37-node topology is the local instrument *choice* within the larger ambient lcm lattice; under signals with structure at primes $p \geq 17$, the atlas extends to $\mathrm{Div}(\mathrm{lcm}(720720, n))$ (Part II / II.1 Rmk 1.2a, v3.2.0 scoped).

<a name="kernel-L3925"></a>

## V.6 $\mathrm{Div}(720720)$ as scaled exemplar

**Source:** v3.0-alpha §D.4.b.  
**v3.0 location:** Part V / V.6.  
**Status:** unconditional (atom-local) / structural.

$720720 = 720 \cdot 1001 = 2^4 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13$, signature $(4, 2, 1, 1, 1, 1)$.

Invariants: $\tau(720720) = 30 \cdot 8 = 240$, $\Omega_{\max}(720720) = 7 + 3 = 10$, polygon multiset $\{5, 3, 2, 2, 2, 2\}$.

Thm K.2 atom-local lift: $G_{720720} \cong P_5 \square P_3 \square P_2 \square P_2 \square P_2 \square P_2$.

Fibered structure: $\mathrm{Div}(720720) \cong \mathrm{Div}(720) \times \mathrm{Div}(1001)$ (Part I / I.8 Rmk 2.2e — substrate fact). Basis core $(4, 2, 1)$ identical to $\mathrm{Div}(720)$ — *extends, does not deform*.

<a name="kernel-L3939"></a>

## V.7 Bridge architecture

**Source:** §8.4a preamble (v2.7.14); v3.0-alpha §D.4.d Bridge bias and bridge posture.  
**v3.0 location:** Part V / V.7.  
**Status:** definitional / structural.

The bridge architecture is the load-bearing geometric content of $\mathrm{Div}(720720)$ at the instrument-atom level.

**Proper bridge divisor (preserved).** $d \in \mathrm{Div}(720720)$ is a *proper bridge divisor* iff its basis-decomposed contribution $B(d) \neq 0$, complement contribution $C(d) \neq 0$, and exterior contribution $E(d) = 0$. Proper bridges have nontrivial structure on both basis and complement sides without leakage to exterior primes.

**Bridge bias and posture (domain-corrected).** A proper bridge is still defined by nonzero three-dimensional $B(d)$ and $C(d)$ with $E(d)=0$. The horizontal posture tuple $\pi_{\mathrm{bridge}}(d)=(\beta_{\mathrm{bridge}},|B|,|C|,\arg B,\arg C,\Omega)$ is defined only when both horizontal projections $B_{\mathbb C}$ and $C_{\mathbb C}$ are nonzero; there $\beta_{\mathrm{bridge}}=|B|/(|B|+|C|)\in(0,1)$. At a zero horizontal projection, record the bridge support classification but mark its phase and this bias undefined unless a separate boundary convention is declared.

<!-- id: RMK-V.7a-BRIDGE-POSTURE-PARTIAL-SUMS | register: remark | status: definitional | provenance: original | depends: V.4, V.7, 9.7, 9.7a, 9.7f -->
**Remark V.7a (Prime-Contribution Decomposition for Bridge Posture, v3.1.14, confirmed C1-P v3.1.15, definitional).** In the bridge-posture notation above, the quantities $B(d)$, $C(d)$, and $E(d)$ are the basis, complement, and exterior partial sums of the §9.7 multi-prime embedding (Definition 9.7).

Let $N = \prod_{i=0}^{m-1} p_i^{a_i}$ under canonical prime ordering, and let $\mathbf{P}(d)$ be the Definition 9.7 embedding of $d \mid N$. Write the per-prime contribution as
$$
\mathbf{P}_i(d) \;=\; r_i \!\left( \cos\!\left(\tfrac{2\pi e_i}{n_i} + \varphi_i\right) - \cos\varphi_i,\; \sin\!\left(\tfrac{2\pi e_i}{n_i} + \varphi_i\right) - \sin\varphi_i,\; e_i \right),
$$
where $n_i = a_i + 1$, $r_i = 1/n_i$, $\varphi_i = 2\pi i/m$, and $e_i = e_i(d) = v_{p_i}(d)$.

For the canonical basis/complement split (Part V / V.4),
$$
\mathcal{B} = \{2, 3, 5\}, \qquad \mathcal{C} = \{7, 11, 13\},
$$
define
$$
B(d) = \sum_{p_i \in \mathcal{B}} \mathbf{P}_i(d), \qquad
C(d) = \sum_{p_i \in \mathcal{C}} \mathbf{P}_i(d), \qquad
E(d) = \sum_{p_i \notin \mathcal{B} \cup \mathcal{C}} \mathbf{P}_i(d).
$$
These are vectors in $\mathbb{R}^3$, and
$$
\mathbf{P}(d) = B(d) + C(d) + E(d).
$$

**Proper bridge support test (vector-level).** The V.7 definitions above — a divisor $d$ is a *proper bridge divisor* iff $B(d) \neq 0$, $C(d) \neq 0$, and $E(d) = 0$ — use vector nonzero in $\mathbb{R}^3$. Note that $B(d) = 0$ as a vector iff $d$ has no basis-prime support ($e_i = 0$ for all $p_i \in \mathcal{B}$), and likewise for $C(d)$.

**Bridge posture quantities (horizontal complex projection).** The bridge-posture phase and magnitude quantities $|B|$, $|C|$, $\arg B$, $\arg C$ in the posture tuple $\pi_{\mathrm{bridge}}(d) = (\beta_{\mathrm{bridge}}, |B|, |C|, \arg B, \arg C, \Omega)$ are computed from the horizontal $(x, y)$ projections of the partial sums, read as complex numbers:
$$
B_{\mathbb{C}}(d) = B_x(d) + i\, B_y(d), \qquad C_{\mathbb{C}}(d) = C_x(d) + i\, C_y(d).
$$
Then
$$
|B| = |B_{\mathbb{C}}(d)|, \qquad |C| = |C_{\mathbb{C}}(d)|,
$$
$$
\arg B = \arg B_{\mathbb{C}}(d), \qquad \arg C = \arg C_{\mathbb{C}}(d),
$$
and
$$
\beta_{\mathrm{bridge}}(d) = \frac{|B|}{|B| + |C|}.
$$
The vertical coordinate of the displayed contribution is $(\mathbf P_i(d))_z=r_i e_i=e_i/n_i$. Thus $z_B=\sum_{p_i\in\mathcal B}e_i/n_i$ and $z_C=\sum_{p_i\in\mathcal C}e_i/n_i$; these are weighted heights, distinct from the unweighted grade $\Omega(d)=\sum_i e_i$ retained separately in the posture tuple. The horizontal phase and magnitude definitions above are unchanged.

**Horizontal posture and full norm.** The posture's $\arg B$, $\arg C$, $|B|$, and $|C|$ use the horizontal complex projections. With the Definition 9.7 embedding, the separate full three-dimensional norm is $\|B(d)\|=\sqrt{|B|^2+z_B^2}$, where $z_B=\sum_{p_i\in\mathcal B}e_i/n_i$; it is not $\sqrt{|B|^2+\Omega_B^2}$. The grade $\Omega_B=\sum_{p_i\in\mathcal B}e_i$ remains a combinatorial statistic, not this vertical coordinate.

**720/1001 instance ($N = 720720 = 720 \cdot 1001$).** At this fused ambient, the exterior term is identically zero for every divisor ($E(d) = 0$ since all six primes of $720720$ are in $\mathcal{B} \cup \mathcal{C}$). Every divisor with nontrivial basis *and* complement prime support is a proper bridge divisor. For example:

| $d$ | Factorization | $|B|$ | $\arg B$ | $|C|$ | $\arg C$ | $\beta_{\mathrm{bridge}}$ |
|---:|---|---:|---:|---:|---:|---:|
| 14 | $2 \cdot 7$ | 0.235 | 126.0° | 1.000 | 0.0° | 0.190 |
| 35 | $5 \cdot 7$ | 1.000 | −60.0° | 1.000 | 0.0° | 0.500 |
| 42 | $2 \cdot 3 \cdot 7$ | 0.646 | −171.2° | 1.000 | 0.0° | 0.392 |
| 231 | $3 \cdot 7 \cdot 11$ | 0.577 | −150.0° | 1.732 | 30.0° | 0.250 |

Note: $d = 77 = 7 \cdot 11$ has $|B| = 0$; it is BRIDGE_EXTENSION / pure complement, not CROSS_PRODUCT, and therefore not a proper bridge divisor. The proper-bridge-divisor condition is geometric: basis and complement embedding contributions must both be nonzero.

**In larger ambients.** For $N$ containing primes outside $\mathcal{B} \cup \mathcal{C}$ (e.g., $N$ divisible by 17), $E(d) \neq 0$ records leakage outside the canonical bridge support. A divisor with $E(d) \neq 0$ is exterior-contaminated and does not satisfy the proper-bridge-divisor condition regardless of its $B(d)$ and $C(d)$ values.

**Load-bearing sentence (preserved).** *Bridge stops being a Boolean predicate and becomes a coordinate.*

<!-- id: PROP-8.20j-SIGMA-ANT-SYNTHEME | register: proved | status: unconditional | provenance: original | depends: 8.4, 8.20a, V.4 -->
**Proposition 8.20j (Antipodal Bridge Operator as Syntheme, v3.1.9, new, unconditional).** Under the canonical hexagonal arrangement of the six primes $\{2, 3, 5, 7, 11, 13\}$ at positions $\{0, 1, 2, 3, 4, 5\}$ in the §9.7 embedding of $\mathrm{Div}(30030)$, the basis/complement antipodal-swap operator — the involution exchanging each basis prime with the complement prime at the antipodal hexagonal phase — is the permutation
$$
\sigma_{\mathrm{ant}} \;=\; (2, 7)(3, 11)(5, 13) \;=\; (0, 3)(1, 4)(2, 5) \;\in\; S_6
$$
of cycle type $(2, 2, 2)$. In the classical terminology of $S_6$ combinatorics, $\sigma_{\mathrm{ant}}$ is a *syntheme*: a perfect matching of the 6 prime positions into 3 pairs.

The action on the basis cube $\mathrm{Div}(30)$ sends it bijectively to the complement cube $\mathrm{Div}(1001)$, realizing the §V.4 basis/complement congruence (Rmk 9.7f) as a group-element action.

<!-- id: RMK-8.20j.1-HEX-CLASSIFICATION | register: remark | status: unconditional | provenance: original | depends: 8.20j, II.14 -->
**Remark 8.20j.1 (Hex-Distance Classification of Synthemes and Transpositions, v3.1.9, new, unconditional).** Under the canonical hexagonal arrangement of the 6 primes (Part II / II.14, Part V / V.7), the size-15 conjugacy classes of $S_6$ partition by hex-geometric content as follows.

*Transpositions* (cycle type $(2, 1^4)$, 15 total) partition by hex-distance:
$$
\text{adjacent (distance 1): } 6 \qquad \text{short-diagonal (distance 2): } 6 \qquad \text{diametrical (distance 3): } 3
$$
No singleton hex class.

*Synthemes* (cycle type $(2^3)$, 15 total) partition by hex-distance multiset:
$$
(1,1,1): 2 \qquad (1,1,3): 3 \qquad (1,2,2): 6 \qquad (2,2,3): 3 \qquad (3,3,3): 1
$$
The unique fully-diametrical syntheme — multiset $(3, 3, 3)$, the singleton class — is $\sigma_{\mathrm{ant}}$ (Prop 8.20j).

*Two-way verification.* Constructive enumeration agrees with closed-form combinatorial counts; the distance-2 graph on the 6 primes is two disjoint 3-cycles, so a fully short-diagonal syntheme is combinatorially forbidden.

*Architectural reading.* Under the geometric symmetry $D_6$ of the §9.7 figure, synthemes have a hex-singleton orbit ($\sigma_{\mathrm{ant}}$) but transpositions do not. This is the structural reason hex symmetry narrows the OP18 candidate set from 15 transpositions to the 3-element diameter class but cannot pin a singleton without additional content (Part VII / VII.7).

<a name="kernel-L4039"></a>

## V.8 Bridge depth and internal bridge filtration

**Source:** Thm 8.20a (v2.7.5); §8.4a body (v2.7.14).  
**v3.0 location:** Part V / V.8.  
**Status:** unconditional.

<!-- id: THM-8.20a-BR3-POS-CANONICAL | register: proved | status: unconditional | provenance: original | depends: 8.4a -->
**Theorem 8.20a ($\mathrm{Br}_3^{\mathrm{pos}}$ Canonical Bridge Family, v2.7.5, preserved, unconditional).** The canonical bridge family $\mathrm{Br}_3^{\mathrm{pos}}$ consists of the three atomic Hasse covers $1 \to 7$, $1 \to 11$, $1 \to 13$ in $G_{1001}$, paired with subset-position information in $\mathrm{Div}(720)$. Properties:

(i) Each $\mathrm{Br}_3^{\mathrm{pos}}$ edge crosses from basis ($1 \in \mathrm{Div}(720)$) to complement ($\{7, 11, 13\} \in \mathrm{Div}(1001)$).
(ii) Bridge depth $\beta(x) \in \{0, 1, 2, 3\}$ counts the number of complement primes in $x$'s support — monotone under structural unit covers along $B'$.

**Diagnostic structure (defined where data suffice).** Fix a finite bridge index set $D$, nonnegative bridge masses $w_d$, and positive total $W=\sum_{d\in D}w_d$. Set $\rho_{\mathrm{bridge}}(d)=w_d/W$; if $W=0$, mass-normalized diagnostics are undefined. For a declared rank/depth map $\beta:D\to\{0,1,2,3\}$, let $\rho_k=\sum_{d:\beta(d)\leq k}\rho_{\mathrm{bridge}}(d)$, a monotone cumulative fraction, and $H_{\mathrm{bridge}}=\sum_d\rho_{\mathrm{bridge}}(d)^2$. For $R$ exchangeable valid null surrogates, define the upper-tail add-one rank $p_{\mathrm{null}}=(1+\#\{r:H_r\geq H_{\mathrm{obs}}\})/(R+1)$, with ties counted in the upper tail. The complement-energy score is $\mathrm{ce}_z=(E_{C,\mathrm{obs}}-\bar E_{C,\mathrm{null}})/s_{C,\mathrm{null}}$ only when $s_{C,\mathrm{null}}>0$; otherwise report it undefined. The surrogate generator and preserved marginals must be specified for an inferential use.

**The $p_{\mathrm{null}}$ bridge statistic is $H_{\mathrm{bridge}}$ (designation).** Given a specified valid surrogate ensemble and tie rule, rank the observed $H_{\mathrm{bridge}}$ against surrogate values to obtain $p_{\mathrm{null}}$. $E_C$ remains the complement-energy quantity used for the separately defined $z$-score when the null variance is positive. In the reported C3e-II witness class, an $E_C$ rank tended toward the floor under the chosen structure-destroying null, motivating the $H_{\mathrm{bridge}}$ choice. For a fixed nonempty $D$ and normalized nonnegative masses, $H_{\mathrm{bridge}}\in[1/|D|,1]$; this finite bound alone does not guarantee nondegenerate null ranks, non-saturation, or positive null variance. Those are ensemble- and data-dependent.

<a name="kernel-L4055"></a>

## V.9 Bridge correspondence layer

**Source:** Rmk 8.20g.2 (v2.7.3).  
**v3.0 location:** Part V / V.9.  
**Status:** unconditional.

<!-- id: RMK-8.20g.2-BRIDGE-CORRESPONDENCE | register: remark | status: unconditional | provenance: original | depends: 8.20a, 8.20g -->
**Remark 8.20g.2 (Bridge Correspondence Layer $\mathrm{Br}_3^\varphi$, v2.7.3, preserved, unconditional).** The totient-image correspondence is
$$
\mathrm{Br}_3^\varphi \;=\; \{(c, \varphi(c)) : c \in \mathrm{Div}(1001)\}.
$$
This realizes the closure identity $\varphi(1001) = 720$ levelwise: each $c \in \mathrm{Div}(1001)$ pairs with $\varphi(c) \in \mathrm{Div}(720)$.

**Metric-free pairing.** $\mathrm{Br}_3^\varphi$ is NOT Hasse edges; it is a totient-image correspondence on the level structure. Seven nontrivial pairs have kernel distances $3, 3, 4, 6, 7, 7, 10$ — not the unit distances of Hasse edges.

The seven nontrivial pairs cross the two declared divisor domains. Whether a bridge cost vanishes depends on the separate cost function and its proof; domain crossing alone does not imply zero cost, so no vanishing assertion is made here.

**$\mathrm{Br}_3^{\mathrm{pos}}$ vs $\mathrm{Br}_3^\varphi$ distinction preserved.** $\mathrm{Br}_3^{\mathrm{pos}}$ is the atomic-Hasse bridge family (V.8); $\mathrm{Br}_3^\varphi$ is the totient-correspondence bridge layer. v2.7.5 architectural cleanup made the distinction explicit.

<a name="kernel-L4074"></a>

## V.10 Complement topology and selection of $N$

**Source:** §8.4b, Rmk 8.20h.2 (v2.7.6); Rmk 9.3d 720-architectural-reading half.  
**v3.0 location:** Part V / V.10.  
**Status:** unconditional / interpretive (per-block).

<!-- id: RMK-8.20h.2-LOOP-TOPOLOGY | register: remark | status: unconditional | provenance: original | depends: 8.4b -->
**Remark 8.20h.2 (Loop Topology Threshold, v2.7.6, preserved, unconditional).** At complement closure index $r = 3$:
$$
\Delta(B_3^\circ) \;\simeq\; S^1.
$$
The hexagonal cycle: $\{7\} \to \{7, 11\} \to \{11\} \to \{11, 13\} \to \{13\} \to \{7, 13\} \to \{7\}$.

$\Delta(B_r^\circ) \simeq S^{r-2}$ classical for $r \geq 2$; $r = 3$ is the unique closure index at which a 1-cycle is the primary topological feature of complement closure.

**Rmk 9.3d (720 architectural-reading half, corrected).** The residue fan $y=Nx+b$ has a basis-versus-complement reading when $|B(N)|\geq2$ and $N+1$ is supported entirely on the specified complement prime set $B'(N)$. At $N=720$, the first condition holds, but the second fails: $721=7\cdot103$ and $103\notin B'=\{7,11,13\}$. The nonempty intersection of successor support with $B'$ is a weaker local observation and is not the stated supported-on criterion.

<a name="kernel-L4091"></a>

## V.11 Complement algebra and numerical semigroup $\langle B' \rangle$

**Source:** §8.5 (v2.7.14).  
**v3.0 location:** Part V / V.11.  
**Status:** per §8.5 block-level.

<!-- id: SEC-8.5-NUMERICAL-SEMIGROUP | register: definitional | status: definitional | provenance: original | depends: 8.4 -->
**§8.5 Complement semigroups (register split).** The additive numerical semigroup $\langle7,11,13\rangle_+$ consists of nonnegative integer combinations of $7,11,13$. Separately, the multiplicative monoid $\langle7,11,13\rangle_\times$ consists of their nonnegative integral products. The additive numerical semigroup is itself closed under multiplication (products are repeated sums), but is not multiplicatively generated by $7,11,13$: $18=7+11$ belongs to it and not to $\langle7,11,13\rangle_\times$. Neither construction by itself resolves the quarantined coprime sumset or quotient-algebra questions.

**Sumset-obstruction context.** The numerical semigroup is referenced from Part II / II.21 (coprime Virasoro research/history) and Part VII / VII.6 (anti-autonomy framing): the arithmetic sumset obstruction $(U + U) \cap U = \emptyset$ is retained, while the old quotient-abelian conclusion is no longer active without a defined quotient/ideal.

<a name="kernel-L4102"></a>

## V.12 Möbius–Betti bridge

**Source:** §8.6 (v2.7.14).  
**v3.0 location:** Part V / V.12.  
**Status:** per §8.6 block-level.

<!-- id: SEC-8.6-MOBIUS-BETTI-BRIDGE | register: remark | status: interpretive | provenance: original | depends: 8.4, 8.4a -->
**§8.6 Möbius–Betti comparison (interpretive).** On a divisor interval $[x,y]$, the poset Möbius value is tied to the reduced Euler characteristic of that interval's open order complex under the standard incidence-algebra theorem. The first Betti number of the whole Hasse graph $G_{720720}$ is a different invariant (its cycle rank). No canonical map equating these quantities is supplied here; the proposed bridge is a research interpretation, not a proved numerical identity.

<a name="kernel-L4111"></a>

## V.13 Spinor–tensor bridge structure

**Source:** §8.7 (v2.7.14) — 720-specific bridge-use half of SPLIT; Prop 8.36, 8.37, 8.38, 8.39.  
**v3.0 location:** Part V / V.13.  
**Status:** per §8.7 block-level / unconditional (per-block).

**§8.7 720-specific bridge use (preserved).** The general representation content of spinor–tensor decomposition (Defs 8.35–8.37, Props 8.36–8.37) lives at Part II / II.13. The 720-specific instantiation:

**Proposition 8.38 (Bridge as Spinor Isomorphism, preserved, unconditional).** The squarefree bridge $\mathcal{P}(B) \cong \mathcal{P}(B')$ (§8.4) is an isomorphism of spinor sectors:
$$
\mathcal{S}(720) \;\cong\; \mathrm{Div}(1001) \;=\; \mathcal{S}(1001).
$$
The dual lattice is the spinor content of the local $720/1001$ bridge instance, externalized. The bridge correspondence respects both lattice structure (partial order) and chirality grading (Möbius sign).

**Proposition 8.39 (order-two analogy; physical identification open).** Let $\omega=e^{2\pi i/720}$. The arithmetic identity $\omega^{360}=-1$ and $\omega^{720}=1$ gives an order-two sign behavior. The cover edge $360\to720$ has multiplicative ratio $2$. These facts may motivate a spinor analogy, but no map $\mathrm{SU}(2)\to\mathrm{SO}(3)$ or intertwining representation is defined by the divisor edge; the physical double-cover identification is not claimed as a theorem:

(i) $\omega^{360}=-1$ after 360 unit exponent steps and $\omega^{720}=1$ after 720 such steps. Thus restoration takes one full 720-step cycle from the identity, or another 360 steps after the sign flip.

(ii) The integer ratio $720/360=2$ is an arithmetic doubling. No degree of a Lie-group covering map is assigned to this edge.

The squarefree/Möbius and nonsquarefree distinctions are arithmetic representation labels in this kernel. A physics identification requires an explicit representation and covering map and remains interpretive.

> The spinor/tensor decomposition admits a second geometric witness alongside the apex-defect scalar (Part II / II.15 Def 9.7b): winding-only reversal $W$ of the §9.7 embedding (Part II / II.14 Lem 9.7o) is the identity exactly on the spinor sector and non-identity exactly on the tensor sector. $W$-action is strictly finer than the closure scalar $\delta_{\mathrm{apex}}$, distinguishing tensor + closed atoms (e.g., $\mathrm{Div}(900)$) from spinor + closed atoms (e.g., $\mathrm{Div}(30)$) where $\delta_{\mathrm{apex}}$ agrees on both (Rmk 9.7p).

<a name="kernel-L4135"></a>

## V.14 Spectral facts: Fiedler value and $K(720)$

**Source:** Appendix K preamble + §K.1, Thm K.2, §K.3, Thm K.3, Rmk K.3a, Rmk K.3c, Rmk K.3d (v2.7.4), §K.4, Rmk K.4c, Rmk K.4d, §K.5 (v2.7.14).  
**v3.0 location:** Part V / V.14.  
**Status:** unconditional (theorems) / empirical-computational (K(720) value).

**Appendix K preamble (preserved, contextualized).** This appendix documents two graph-theoretic invariants of the local $720$ worked atom. The Fiedler value is **proved** (Thm K.3) via a structural identification (Thm K.2). The Kirchhoff number is computed; the absence of $2$ from its factorization receives a rigorous combinatorial interpretation via Eppstein's theorem (Rmk K.4d). Per Rmk 1.3c (Part IV / IV.1), both quantities are properties of the base lens $N_{\mathrm{base}} = 720$ and do not lift automatically to $N_t$, although Thm K.2 itself lifts naturally (§K.5).

<a name="kernel-L4143"></a>

### V.14.1 The underlying graph (§K.1)

$G_{720}$: $30$ vertices (divisors of $720$), $59$ covering edges (Hasse covers, $720 = 2^4 \cdot 3^2 \cdot 5$). Cycle rank $|E| - |V| + 1 = 30$.

<a name="kernel-L4147"></a>

### V.14.2 Structural identification (§K.2, Thm K.2)

<!-- id: THM-K.2-CARTESIAN-PRODUCT | register: proved | status: unconditional | provenance: original | depends: none -->
**Theorem K.2 (Cartesian Product Structure, preserved, unconditional).** Let $N = p_1^{a_1} p_2^{a_2} \cdots p_r^{a_r}$ with distinct primes $p_i$ and exponents $a_i \geq 1$. Then $G_N$, the underlying undirected covering graph of the Hasse diagram of $\mathrm{Div}(N)$, satisfies
$$
G_N \;\cong\; P_{a_1+1} \,\square\, P_{a_2+1} \,\square\, \cdots \,\square\, P_{a_r+1}.
$$

**Corollary K.2.1 (Application to $N_0 = 720$, preserved).** For $N_0 = 720 = 2^4 \cdot 3^2 \cdot 5^1$,
$$
G_{720} \;\cong\; P_5 \,\square\, P_3 \,\square\, P_2.
$$

**Algorithmic deducibility of the underlying graph (ALG-1 + ALG-3 + combinatorial closure).** The structural identification in Theorem K.2 is a property of the divisor-lattice graph $G_{720}$. The graph itself is reconstructible from the phasor stack: Algorithm Note ALG-1 (Single-Phasor Divisor Gate) supplies the 30 vertices via the $\Im(z_1) = 0$ predicate; Algorithm Note ALG-3 (Continuous-Phasor Winding Recovery) supplies the 240 comparable divisibility-pair ratios via the closed-form winding $\Delta\theta = \pi\ell(r-1)$; the combinatorial atomicity test on the recovered ratios identifies the 59 Hasse cover edges. From the algorithmically recovered Hasse graph, Theorem K.2's Cartesian-product factorization is *deducible*. The spectral invariants below — Theorem K.3 Fiedler value $\lambda_1 = 1/\varphi^2$, the Kirchhoff number $K(720)$, the cycle rank — are properties of the recovered graph; whether they are reachable *directly* from the phasor stack (without passing through the explicit graph reconstruction) is the open RES-1 C3 question. See Algorithm Note ALG-3.

**RES-1 C3 resolved (May 24, 2026).** The C3 experiment (`c3_verdict.md`) confirms three-tier recovery: combinatorial-geometric invariants (K2 PASS: $G_{720} \cong P_5 \square P_3 \square P_2$, 30 vertices, 59 edges; K2.5 PASS: 500/500 Ramanujan multiplicativity checks) are recovered DIRECTLY by the phasor stack; spectral invariants (K3: $\lambda_1 = 1/\varphi^2$ matched to $10^{-15}$) are DOWNSTREAM-DERIVABLE from the recovered graph via Laplacian eigendecomposition; bridge architecture invariants ($\mathrm{Br}_3^{\mathrm{pos}}$ pairings) live at a SEPARATE LAYER not accessible to the current stack. This three-tier separation is the structural content of Architecture Note ANL-2 (Free Navigation Extension); see `anl_2_public_entry.md`.

<a name="kernel-L4164"></a>

### V.14.3 Fiedler value (§K.3, Thm K.3 + remarks)

<!-- id: THM-K.3-FIEDLER-VALUE | register: proved | status: unconditional | provenance: original | depends: K.2 -->
**Theorem K.3 (Fiedler Value of $G_{720}$, preserved, unconditional).** The algebraic connectivity of $G_{720}$ is
$$
\lambda_1(G_{720}) \;=\; 2 - 2\cos(\pi/5) \;=\; \frac{1}{\varphi^2}.
$$
*Proof (preserved).* By Thm K.2, $G_{720} \cong P_5 \square P_3 \square P_2$. The Laplacian spectrum of a Cartesian product is the (Minkowski-) sum of the factor spectra; the smallest nonzero eigenvalue is achieved at the longest factor — here $P_5$. The Fiedler value of $P_5$ is $2 - 2\cos(\pi/5) = 1/\varphi^2$. $\square$

<!-- id: RMK-K.3a-SPECTRAL-BOTTLENECK | register: remark | status: unconditional | provenance: original | depends: K.3 -->
**Remark K.3a (Spectral Bottleneck, corrected).** The smallest nonzero Laplacian eigenvalue comes from the $P_5$ factor associated with the exponent of prime $2$. Its eigenvectors vary along that coordinate and extend across all parallel $P_3\square P_2$ fibers; they are not concentrated on the single displayed chain $1\to2\to4\to8\to16$. The $P_5$ factor controls algebraic connectivity of the product graph.

<!-- id: RMK-K.3c-PENTAGONAL-RECONSTRUCTION | register: remark | status: unconditional | provenance: original | depends: K.3 -->
**Remark K.3c (Pentagonal Reconstruction; Not Derivation, preserved).** From Thm K.3, $\pi$ can be reconstructed as $\pi = 5 \arccos(1 - \varphi^{-2}/2)$. This is *reconstruction* of $\pi$ from the local $720$ atom's spectral data, not a derivation of $\pi$ in independent terms.

<!-- id: RMK-K.3d-NON-COLLAPSE-PHI | register: remark | status: unconditional | provenance: original | depends: K.2, K.3, 9.3c -->
**Remark K.3d (Non-Collapse of $\varphi$ Mechanisms, v2.7.4, preserved, unconditional).** The identity $\lambda_1(G_{720}) = 1/\varphi^2$ in Thm K.3 is a *path-spectrum phenomenon*. From $720 = 2^4 \cdot 3^2 \cdot 5$ and Thm K.2, $P_5$ arises from the multiplicity $a_1 = 4$ of prime $2$, not from prime $5$ (which contributes only $P_2$).

Other fivefold $\varphi$-arrivals — Rogers–Ramanujan continued-fraction evaluations at complex-multiplication points, icosahedral level-5 modular phenomena, Klein's icosahedral resolvent — may land in the same quadratic order $\mathbb{Z}[\varphi]$, but they do so through *different orbit machines*: $\Gamma$-equivariance on the upper half plane, Galois action on level-5 modular curves, $A_5 \cong \mathrm{PSL}(2, \mathbb{F}_5)$ representation theory. Theorem K.3 is the divisor-lattice spectral route; it is neither a modular nor an icosahedral nor a CM route. *Numerical coincidence in $\mathbb{Z}[\varphi]$ should not be read as structural identity.*

<a name="kernel-L4184"></a>

### V.14.4 Kirchhoff number (§K.4 + remarks)

The Kirchhoff number $K(720)$ of $G_{720}$ (its number of spanning trees; in Part V / V.14, $K(\cdot)$ denotes this count, not the unit set $K(n)$ of Part VII / VII.8) is computable via Thm K.2 and the Cartesian product Laplacian spectrum, evaluated via the Matrix-Tree theorem:
$$
K(720) \;=\; 118{,}045{,}647{,}468{,}375 \;=\; 3 \cdot 5^3 \cdot 11^3 \cdot 19^3 \cdot 29^2 \cdot 41.
$$
*Status: empirical/computational.*

<!-- id: RMK-K.4c-CYCLE-RANK | register: remark | status: unconditional | provenance: original | depends: K.1 -->
**Remark K.4c (Cycle Rank; interpretation scoped).** The first Betti number of $G_{720}$ is $|E|-|V|+1=59-30+1=30$, equal to its vertex count. Reading this numerical equality as a rate-1 self-checking code or as the topological substrate of the basis/complement bridge requires a specified code and comparison map and remains interpretive.

<!-- id: RMK-K.4d-EULERIAN-EDGE-CUT | register: remark | status: unconditional | provenance: original | depends: K.4, classical-Eppstein -->
**Remark K.4d (Eulerian Edge Cut Interpretation, preserved, unconditional).** "$2$ absent from $K(720)$" is equivalent to "$G_{720}$ has no Eulerian edge cut" via Eppstein's theorem. The absence of prime $2$ from the Kirchhoff factorization, despite $2 \in B$ being the highest-multiplicity prime, reflects a deep combinatorial property of $G_{720}$'s edge structure.

<a name="kernel-L4198"></a>

### V.14.5 Routing and lift behavior (§K.5, preserved)

What lifts naturally: Thm K.2 — the Cartesian product identification lifts to any $N_t \neq N_{\mathrm{base}}$ with the corresponding prime-power exponents.

What does not lift automatically: numerical readouts ($\lambda_1$ value, $K(N)$ value, specific spectral data). These are properties of the base lens; theorem-specific lift conditions must be verified.

<a name="kernel-L4204"></a>

## V.15 Closure exhaustion and loop topology

**Source:** Thm 8.14a (v2.7.14); Rmk 8.20h.2 cross-reference.  
**v3.0 location:** Part V / V.15.  
**Status:** verified bounded observations; all-$k$ exhaustion open.

<!-- id: THM-8.14a-CLOSURE-EXHAUSTION | register: conditional | status: open | provenance: original | depends: 8.14 -->
**Historical Theorem 8.14a (Closure Exhaustion; all-$k$ claim withdrawn).** For the natural complement examples recorded in the bibliography, the checked equalities are $\varphi(3)=2=2!$ at $k=2$, $\varphi(5\cdot7)=24=4!$ at $k=4$, and $\varphi(7\cdot11\cdot13)=720=6!$ at $k=6$. The earlier displayed witnesses $B'_2=\{2\}$ and $B'_4=\{3,5\}$ do not satisfy the equalities and are superseded. A finite scan through $2\leq k\leq30$ reported only $k=2,4,6$ under its specified natural rule; this finite observation is not an all-$k$ theorem.

At $k=6$, the equality and the complement topology $r=3$ are checked local facts for the fixed $720/1001$ instance. The claim that no other factorial shell can satisfy both conditions remains open until the admissible complement rule and an all-$k$ proof are supplied. Part V / V.2 uses these as local selection criteria, not global uniqueness premises.
<a name="kernel-L4214"></a>

## V.16 $S_6$ maximality and automorphism context

**Source:** Rmk 8.20h.4 (v2.7.6); Open Problem 18 reference.  
**v3.0 location:** Part V / V.16.  
**Status:** local group facts unconditional; factorial-shell maximality open.

<!-- id: RMK-8.20h.4-S6-MAXIMALITY | register: remark | status: open | provenance: original | depends: 8.14a, 8.20h.2, 8.20h.3 -->
**Remark 8.20h.4 ($S_6$ factorial-shell context, corrected).** The $k=6$ factorial shell has the checked $720/1001$ complement equality and a nontrivial complement-topology witness. The assertion that it is the first or largest shell with these properties is open; no maximality conclusion follows from the bounded calculations in V.15. The classical $S_6$ outer-automorphism statement below belongs to its group register and is unaffected.

**$S_6$ outer automorphism context (Open Problem 18, Part VII / VII.7).** $S_6$ is the unique symmetric group with an outer automorphism. The relation between this outer automorphism and the basis/complement bridge architecture admits partial closure at the class level and structural-arithmetic level (Rmk 8.20h.5, Prop 8.20h.6 below). The full marking-scoped narrowing — including the scoped-canonical transposition pin — is the OP18 bibliography entry (Part VII / VII.7).

<!-- id: RMK-8.20h.5-OUTER-AUTO-CLASS | register: remark | status: unconditional | provenance: original | depends: 8.20h.4, 8.20j -->
**Remark 8.20h.5 (Outer-Automorphism Class Correspondence, v3.1.9, new, unconditional).** $S_6$ is the unique symmetric group with a nontrivial outer automorphism (Hölder 1895): $|\mathrm{Out}(S_6)| = 2$. The equal-size conjugacy-class coincidences in $S_6$ occur at sizes $15, 40, 90, 120$. Under an outer automorphism:

- the size-15 pair is swapped — transpositions $(2, 1^4)$ with synthemes $(2^3)$;
- the size-40 pair is swapped — 3-cycles $(3, 1^3)$ with double-3-cycles $(3^2)$;
- the size-120 pair is swapped — 6-cycles $(6)$ with $(3, 2, 1)$.

The two size-90 classes $(4, 1^2)$ and $(4, 2)$ are fixed as classes.

The bridge operator $\sigma_{\mathrm{ant}}$ (Prop 8.20j, Part V / V.7) lies in the syntheme class. Under any outer automorphism of $S_6$, its image lies in the transposition class. This is the class-level structural content of the OP18 connection: *the bridge operator's syntheme/transposition duality is supplied by the outer automorphism, not an arithmetic coincidence.*

*Verification:* `/mnt/user-data/outputs/outer_aut_bridge.py` confirms the four size-coincidence pairs and the three-swap structure via enumeration of all 720 elements of $S_6$.

<!-- id: PROP-8.20h.6-TOTIENT-BRIDGE-STAB | register: proved | status: unconditional | provenance: original | depends: 8.20g.2, V.9, V.16 -->
**Proposition 8.20h.6 (Totient Bridge Matrix Stabilizer, v3.1.9, new, unconditional).** The totient bridge matrix $M$ encoding the basis-prime factorization of complement-prime totients is
$$
M \;=\; \begin{pmatrix} 1 & 1 & 0 \\ 1 & 0 & 1 \\ 2 & 1 & 0 \end{pmatrix}
\qquad \text{rows} = (7, 11, 13), \quad \text{columns} = (2, 3, 5),
$$
where $M_{ij}$ is the exponent of basis prime $j$ in $\varphi(\text{complement prime } i)$:
$$
\varphi(7) = 6 = 2 \cdot 3, \quad \varphi(11) = 10 = 2 \cdot 5, \quad \varphi(13) = 12 = 2^2 \cdot 3, \quad \prod_i \varphi(c_i) = 720.
$$

$M$ has pairwise-distinct rows and pairwise-distinct columns. The stabilizer of $M$ under the action of $S_3$ permuting the three antipodal pairs (each permutation acting simultaneously on rows and columns) is trivial.

*Equivalently:* the three antipodal basis/complement pairs $\{(2, 7), (3, 11), (5, 13)\}$ are pairwise distinguishable by totient bridge content. The $S_3$ symmetry permuting these pairs — preserved by hexagonal symmetry (Part V / V.7), per-prime chirality, and per-prime Galois content at any modulus — is broken by the totient bridge.

*Verification and direct argument:* Under the simultaneous $S_3$ row/column permutation, the column-sum vector of $M$ is $(4,2,1)$. Its three entries are distinct, so any stabilizing permutation must fix each column and hence every pair index; only the identity remains. The cited finite enumeration checks all six cases independently. Pairwise-distinct rows/columns alone would not be a valid general sufficient condition.

<a name="kernel-L4255"></a>

## V.17 Null-model discipline

**Source:** Rmk 8.20e.1 (v2.7.3).  
**v3.0 location:** Part V / V.17.  
**Status:** unconditional.

<!-- id: RMK-8.20e.1-NULL-MODEL-VALIDITY | register: remark | status: unconditional | provenance: original | depends: 8.20a, 8.20e -->
**Remark 8.20e.1 (Null-Model Validity, v2.7.3, preserved, unconditional).** A null-model surrogate $x_{\mathrm{null}}$ for the canonical bridge family $\mathrm{Br}_3^{\mathrm{pos}}$ must satisfy two conditions:

- **(N1)** Bridge restriction of the actual FVLT forward transform output applied to null-hypothesis input.
- **(N2)** $x_{\mathrm{null}}$ destroys structure under test while preserving marginal statistics.

**Structural diagnostic for the null.** A reported monotone-filtration violation on independent channel draws shows that those draws do not realize the stipulated cumulative nonnegative-mass filtration. It does not by itself identify whether the failure is the forward-transform restriction (N1), the marginal-preservation/structure-destruction condition (N2), or an implementation mismatch. Audit those conditions separately before using $p_{\mathrm{null}}$ inferentially.

**Why $\beta$ alone is not diagnostic (preserved).** $\beta$ (bridge depth) alone does not establish a complement-side claim; it requires the $(\beta, p_{\mathrm{null}})$ pair, and $p_{\mathrm{null}}$ requires a valid surrogate. The null-model discipline is the integrity contract for complement-side claims.

---

<a name="kernel-L4273"></a>

# Part VI — Applications, Tooling, and AI

Applications are downstream of Parts I–V. The discipline of Part VI is that no application expands the kernel theory: each application uses Parts I–V's content under Parts I–V's status partition. Speculative material remains marked. *Per Robin's File 3 constraint 7: applications are not expanded into new claims.*

<a name="kernel-L4277"></a>

## VI.1 Substrate-agnostic signal instrumentation

**Source:** §0.5 (v2.7.14).  
**v3.0 location:** Part VI / VI.1.  
**Status:** interpretive.

<!-- id: SEC-0.5-SUBSTRATE-AGNOSTIC-SIGNAL | register: remark | status: interpretive | provenance: original | depends: 5, 8 -->
**§0.5 Substrate-Agnostic Signal Claim (preserved).** The FVLT is a *calibrated signal instrument*, not a universal decoder. It produces structured diagnostic-priority readouts ($E_q$, $\mathrm{ce}_z$, $\beta$, $p_{\mathrm{null}}$, $H_{\mathrm{bridge}}$; Part V / V.8) under null-model discipline (Part V / V.17). It does *not* claim that every signal admits a decomposition into Ramanujan channels with structural meaning; it claims that *when* the channel decomposition reveals organized structure under null-model validation, the structure is honestly diagnostic rather than artifactual.

**Calibrated-instrument claim, not theorem-level.** No theorem asserts "every signal decomposes nontrivially into $\mathrm{Div}(720)$ channels." The framework supplies an instrument for measurement; the instrument's findings are diagnostic outputs, validated against the kernel discipline of Parts I–V.

<a name="kernel-L4288"></a>

## VI.2 AI legibility

**Source:** Architecture Note ANL-1 (v2.7.3, bibliography Architecture Notes).  
**v3.0 location:** Part VI / VI.2.  
**Status:** interpretive / methodological.

**Architecture Note ANL-1 (Lattice-Legibility and Model-Auditable Mathematics, v2.7.3, preserved).** FVLT is unusually legible to LLMs at the surface (kernel notation conventions, status partition, frozen vocabulary, ID-tagged claims) and unusually auditable below it (theorem statements have explicit dependencies, status labels are operational, null-model discipline supplies falsifiability conditions).

*"FVLT did not become model-legible by being simplified. It became model-legible by making its structure inspectable."*

Cross-reference to VI.13 (position-awareness as anti-hallucination application).

<a name="kernel-L4300"></a>

## VI.3 CVA / Divisor-RoPE

**Source:** Research-track scope content; L1a–L2 tier; cross-reference Part III / III.15, Part IV / IV.9.  
**v3.0 location:** Part VI / VI.3.  
**Status:** research-track / proposed.

Cyclotomic Vernier Attention (CVA) and Divisor-RoPE apply FVLT's positional-prior structure to transformer attention mechanisms. The cyclotomic factorization of visited atoms (Part IV / IV.9 Rmk B.5) supplies the prime-support structure that CVA installs as an attention bias. *L1a–L2 tier structure preserved as research-track scope.* No new claims beyond what Parts I–V supply; CVA is an application of the existing framework.

Packaged as `divisor-rope-cva-v2.tar.gz` (companion artifact). Connection through Part III / III.15 atlas-regime perspective.

<!-- id: RMK-VI.3a-GOLDBACH-PAIRS-AS-TUPLE-SEEDS | register: remark | status: unconditional (complement geometry) + measurement-tier (survival prediction) + application-tier (tuple seeds) + not-claimed (coverage) | provenance: original | depends: II.23.5a, II.23.5b, VI.3, II.23.5, III.11 -->
**Remark VI.3a (Goldbach pairs as tuple seeds, not theorem targets; research-track / measurement-tier, new).**

The Goldbach layer is not used here to prove Goldbach. For each even $N$ the additive-complement involution $p \mapsto N - p$ seats candidate pairs as $\sigma_{-1}$-orbits in the cyclotomic phase register (II.23.5a); the geometry is unconditional and prime-blind (II.23.5b). The algorithmic task is not to establish that every even $N$ contains a prime-surviving orbit, but to **score, rank, or predict** which conjugate orbits survive the external prime filter $p \in \mathbb{P},\; N - p \in \mathbb{P}$. The instrument is a measurement-tier classifier over $\sigma_{-1}$-orbits of $\mu_N$, with Goldbach pairs used as tuple seeds rather than as a theorem endpoint.

**Centered-tuple coordinate.** A Goldbach pair is a centered prime 2-tuple about $N/2$:
$$
p = N/2 - a, \qquad q = N/2 + a.
$$
The offset $a$ is the tuple coordinate; the $\sigma_{-1}$-orbit supplies the symmetry; prime survival supplies the measured selection. Higher tuple work is then coupled offsets $(N/2 - a_i,\; N/2 + a_i)$ or one-sided combs $N/2 + a_1, \ldots, N/2 + a_k$ — calibrated multi-prime seeds built on the two-body symmetry.

**Audit protocol (pre-registration of the empirical gate).**
1. *Ranking* — for each $N$, do true pairs appear near the top of the predicted orbit list?
2. *Calibration* — when the classifier assigns score $s$, does survival frequency match $s$?
3. *Tuple lift* — do high-scoring offsets $a$ also improve discovery of larger prime-tuple patterns?
4. *Ablation (granularity-split)* — remove geometric feature families and measure degradation, **separating two granularities**:
   - *gcd-signature-coarse* features (bare gcd-signature $\gcd(p,N)$ of the offset). **Predicted null.** Every coprime candidate offset shares gcd-signature $\{1\}$ — verified constant across $N = 720,\, 30030,\, 720720$ — so the gcd-signature carries zero ranking power over offsets. (The conductor of a unit exponent is full $N$, not $1$; it too is constant across coprime offsets and carries no ranking power.) Ablating it degrades nothing; that is coarseness, not the geometry failing.
   - *Residue-fine* features ($p \bmod$ the small primes; the covering-system / singular-series admissibility that II.23.5's $1/\sqrt{pq}$ model already gestures at). **The actual test.** This is where survival signal lives — the survivor distribution is visibly non-uniform across residues (e.g. mod $7$, survivors do not spread evenly). If ablating the residue-fine family degrades prediction, that feature family is load-bearing inside the orbit-organized search space; if not, the current classifier has not shown contribution beyond generic residue/primality heuristics.

The granularity-split is the load-bearing part of the protocol: without it, question 4 returns a foregone null and would falsely convict the geometry of doing no work, when the real fault would be feeding the classifier the wrong-granularity features.

**Status.** Complement geometry: **unconditional** (II.23.5a/b). Prime-surviving orbit prediction: **measurement-tier** (empirical/computational, gated by the protocol above). Goldbach pairs as centered tuple seeds: **application-tier**. Proof of Goldbach coverage: **not claimed**.

**Firewall (standing).** The residue-fine features are, classically, the singular-series admissibility data. The content of this remark is the *organization* of the conjugate-orbit search space by the phase register, not a number-theoretic advance in prime-counting; no primality, factoring, or coverage claim is made. A classifier that passes the four-question protocol would seat later as an ALG note with its own verifier (parallel to ALG-5 / VII.2); this remark pre-registers the gate, it does not claim a passing instrument.

> *The instrument organizes the conjugate-orbit search space and identifies prime-surviving fibers; it does not prove they are always there.*

<a name="kernel-L4337"></a>

## VI.4 Signal analysis

**Source:** §0.5 + general signal-analysis framing.  
**v3.0 location:** Part VI / VI.4.  
**Status:** interpretive / application.

General signal-analysis application of the FVLT transform (Part II / II.7) to time-series and structured-data signals: divisor-indexed channel-energy readouts, diagnostic priority structure (Part II / II.9), null-model validation. Distinct from the pipeline-specific application of Part VI / VI.5.

<a name="kernel-L4345"></a>

## VI.5 Signal processing pipeline

**Source:** §15 (v2.7.14); cross-reference Part II / II.22.5.  
**v3.0 location:** Part VI / VI.5.  
**Status:** per §15 block-level.

<!-- id: SEC-15-PIPELINE | register: definitional | status: definitional | provenance: original | depends: 5, DEF-ENERGY-FULL, H_harm(N) -->
**§15 Signal Processing Pipeline (v3.2.0 scoped).** The active baseline pipeline is: signal $x[t]$ → declared harmonic coefficients / conductor projectors in $H_{\mathrm{harm}}(N)$ → full conductor energies $E_q^{\mathrm{full}}(x)$ and, where explicitly requested, scalar line statistics $E_q^{\mathrm{line}}(x)$ → diagnostic-priority readouts. The old coherent-state/Fock/number-operator route is preserved only as historical research matter in Part II / II.22 and the bibliography.

The legacy pipeline-as-Fock-space operation list (pinch projection, unitarity lifting, monoidal compositional cleanliness) is not active theorem authority in v3.2.0.

<a name="kernel-L4356"></a>

## VI.6 Algorithmic speedups

**Source:** §10.1–§10.7 (v2.7.14).  
**v3.0 location:** Part VI / VI.6.  
**Status:** per §10 block-level.

**§10.1 Reflection Symmetry (preserved).** $c_q(s) = c_q(q - s)$ — exploit for halved channel computation.

**§10.2 Direct Neighbor Computation (preserved).** Hasse-cover neighbors computable in $O(m)$ from prime-exponent vector — no full traversal needed.

**§10.3 Stern–Brocot Navigation (model-scoped).** A stored path or compressed interval description may support logarithmic navigation for specified rational-neighbor queries. The input representation, denominator bound, preprocessing, and output size must be stated before an $O(\log n)$ query bound is used; this paragraph supplies no general bound for arbitrary Farey-neighbor enumeration.

**§10.4 Tree Pruning for Targeted Analysis (preserved).** Branch-and-bound pruning of Stern–Brocot subtrees when channel-energy thresholds are known.

**§10.5 Combined scans (open complexity).** Reflection, direct-neighbor generation, and targeted pruning may reduce particular workloads, but no end-to-end $O(\tau(N)\log\Omega_{\max})$ theorem follows without a common input model, preprocessing accounting, and output specification. The total cost of a full $E_q$ scan remains algorithm-dependent.

**§10.6 Torus-walk representation (scoped).** For a product of prime-power strands of sizes $r_i=a_i+1$, the full product has $\prod_i r_i=\tau(N)$ states. A fibered representation can avoid materializing that product for a specified separable query, but enumerating every state still costs at least $\Omega(\tau(N))$ output operations.

**§10.7 CRT factorization (scoped).** For coprime $A,B$, $c_{AB}(s)=c_A(s)c_B(s)$ permits one fused value after evaluating the two factors. Precomputing the 30 basis and 8 complement values for a separable table can cost $O(30+8)$ factor evaluations, while materializing all $30\cdot8=240$ fused products costs $\Omega(240)$ output operations. The claimed additive cost applies only to the factor table, not the full fused output.

**§10.8 Atlas-Level Symmetry Speedup: Profile-Class Transport (v3.1.5, new).** Speedups §10.1–§10.7 are *atom-internal*: each reduces the cost of a computation on a single atom $\mathrm{Div}(N)$. Their two-stage structure — product-structure collapse (§10.6, §10.7; Thm K.2) followed by permutation-symmetry collapse (§7 gauge group; §5.1a orbit coarsening) — is the atom-internal picture. §10.8 carries that picture to atlas scale through the recursion hinge of Part I / I.8: the atlas is itself a divisibility-ordered lattice, and coprime atoms compose as a direct product (Rmk 2.2e).

**(a) Symmetry cost depends on the actual orbit action.** *[conditional workload statement]* For the fixed exponent word $a=(a_1,\ldots,a_m)$, the lattice automorphism group permutes only equal-length prime-power chains: $G_a=\prod_v S_{m_v}$, where $m_v=|\{i:a_i=v\}|$. On divisor exponent vectors $e$ with $0\leq e_i\leq a_i$, an invariant scalar workload can use one representative per $G_a$-orbit; the orbit representatives are multisets of $m_v$ values from $0,\ldots,v$ for each $v$, giving $\prod_v\binom{m_v+v}{v}$ orbits. The full vector count is $\tau(N)=\prod_v(v+1)^{m_v}$. A saving follows only when the requested statistic is invariant and its per-orbit aggregation is cheaper than full evaluation. Monotonicity labels (constant, decreasing, nonmonotone) alone do not determine the cost; the exponent multiplicity partition and workload do.

**(b) Profile-class transport.** *[unconditional lattice core; geometry excluded]* Define the *profile class* by the unordered exponent multiset $\{a_i\}$. Two atoms in one class have isomorphic divisor lattices, the same Cartesian-product path factors, divisor count, rank polynomial, and automorphism-group type $\prod_vS_{m_v}$. These are invariants of the unordered profile. The §9.7 apex defect and closed/strained status also use the ordered exponent word in fixed canonical prime-rank seats; they do not follow from lattice isomorphism or the unordered profile. The ambient conductor expression $L=\mathrm{lcm}(m,n_0,\ldots,n_{m-1})$ is profile invariant as an upper field bound, even though the actual apex value need not be. The example $\mathrm{Div}(30)\cong\mathrm{Div}(1001)$ illustrates the lattice claim.

Consequently a quantity defined solely from the unordered profile can be transported after it has been proved invariant under the chosen lattice isomorphism. This avoids recomputing that invariant's mathematical value for other atoms in the class; evaluating a named-prime or ordered-geometry quantity still needs its own data, and even reporting many outputs has an output-size cost. For nonempty profiles, infinitely many choices of prime support realize the same lattice class.

This is an equivalence relation across the atlas: $\mathrm{Div}(M)\sim\mathrm{Div}(N)$ when their exponent multisets coincide, including the empty multiset of the unit atom $\mathrm{Div}(1)$ as a singleton class. The within-atom automorphism group $\prod_vS_{m_v}$ is a separate action on equal-length chains. Transport across equivalent atoms applies only to quantities proved invariant under the chosen lattice isomorphism; it is not an additional group action without a specified domain and maps.

**(c) Transport boundary.** The unordered profile guarantees transport only for quantities proved invariant under prime relabeling. Finer prime-rank, prime-identity, basis/complement, bridge, and harmonic/channel quantities require separate checks; some may coincide in special cases, but no universal transport theorem follows. In particular $\mathrm{Div}(2^4\cdot3^2\cdot5)$ and $\mathrm{Div}(3^4\cdot2^2\cdot5)$ share the multiset $(4,2,1)$ while assigning exponents to different prime ranks. They share lattice invariants, but the §9.7 ordered apex defect and closure are not on the unconditional profile-invariant list. $\mathrm{Div}(30)$ and $\mathrm{Div}(1001)$ have distinct prime supports $\{2,3,5\}$ and $\{7,11,13\}$, so their named Ramanujan channels do not transfer merely from $B_3$ lattice isomorphism.

**Instrument consequence (workload scoped).** $\mathrm{Div}(720720)\cong\mathrm{Div}(720)\times\mathrm{Div}(1001)$ as a divisor lattice. On the basis word $(4,2,1)$ the equal-exponent permutation group is trivial; on the complement word $(1,1,1)$ it is $S_3$. Thus, for a separable statistic invariant under the respective chain-permutation actions, an orbit-representative reduction can occur on the complement factor and none follows from this action on the basis factor. This statement does not by itself give a fused numerical speedup or transport bridge posture and harmonic readouts.

**Scaling — superprimorial size witness.** *[exact identities; runtime interpretation conditional]* Along $\mathrm{Sp}_n$ the prime count is $m=n$, the node count is $\tau(\mathrm{Sp}_n)=(n+1)!$, and the sum of strand orders is quadratic. This exact product-versus-sum comparison can inform a separable algorithm, but it is not by itself a running-time theorem for a full lattice readout. The strand-order sum is
$$
\sum_{i}(a_i + 1) \;=\; \Omega_{\max}(\mathrm{Sp}_n) + m \;=\; T_n + n \;=\; \frac{n(n+3)}{2} \;=\; \frac{(n+1)(n+2)}{2} - 1,
$$
against the flat node count $\tau(\mathrm{Sp}_n) = (n+1)!$. The product-vs-sum ratio is therefore
$$
\frac{\tau(\mathrm{Sp}_n)}{\sum_i (a_i+1)} \;=\; \frac{(n+1)!}{n(n+3)/2},
$$
The ratio grows without bound as an exact comparison of the factorial node count with the quadratic strand-order sum: approximately $6.72\times10^4$ at $\mathrm{Sp}_9$, $6.14\times10^5$ at $\mathrm{Sp}_{10}$, and $6.92\times10^7$ at $\mathrm{Sp}_{12}$. It measures structural sizes, not a measured or proved algorithmic speedup. Calling this family extremal for a workload requires a specified competing family and cost objective; no such extremality theorem is asserted. The strand-order sum equals $|\mathrm{comb}(d)|+(m-1)$ at the top node $d=N$.

*Companion verification.* The companion script `superprimorial_scale.py` checks the four closed forms ($\tau = (n+1)!$, $m = n$, $\Sigma = (n+1)(n+2)/2 - 1$, ratio $= \tau/\Sigma$) two ways — by direct sympy divisor enumeration and by closed form, with agreement required. Constructive enumeration runs to $n = 7$ ($\mathrm{Sp}_7$, 40,320 nodes; all checks PASS); $n = 8$–$12$ are closed-form, sound because $\tau(\mathrm{Sp}_n) = (n+1)!$ is unconditional (Rmk 9.7l). The run reproduces the cited ratios exactly: 67,200 ($\mathrm{Sp}_9$), 614,105 ($\mathrm{Sp}_{10}$), 69,189,120 ($\mathrm{Sp}_{12}$). The large superprimorials are not enumerated and need not be — the closed forms are proven identities, not empirical estimates.

*Rendering consequence (tooling — companion-documentation scope).* At superprimorial scale, any practical full-scene readout must exploit the structural decomposition; flat one-primitive-per-node rendering is a tooling anti-pattern, not the kernel-faithful route. The structural means are already kernel objects — the viewer's $\Omega$-cross-section and fibered-mode readouts are the Rmk 9.7d three structural readouts. Hardware-specific rendering and heavy-compute strategy (instanced rendering, mode-wise operator contraction, CPU-vs-GPU placement) belong to the Serena / viewer companion documentation and to VI.7, not to the kernel, per the project documentation policy. This is an implementation constraint, not a kernel claim: whether a given readout "runs" depends on viewer mode, hardware, memory budget, and which operation is attempted.

> *The profile multiset fixes lattice invariants and an automorphism-group type. Any computational saving requires a specified invariant workload; ordered apex geometry and named prime channels require their own data.*

*Concrete instances.* Profile class $(1,1,1)$ includes $\mathrm{Div}(30)$, $\mathrm{Div}(1001)$, and $\mathrm{Div}(2\cdot3\cdot7)$: each has lattice $B_3$ and automorphism group $S_3$. Their §9.7 closure may be checked under the canonical ordering and is not inferred here from the unordered profile. Profile class $(4,2,1)$ includes $\mathrm{Div}(720)$, $\mathrm{Div}(2^4\cdot3^2\cdot7)$, and $\mathrm{Div}(3^4\cdot2^2\cdot5)$: each has trivial equal-exponent chain permutation group, while their ordered embeddings require separate evaluation.

<a name="kernel-L4408"></a>

## VI.7 Mathematical visualization

**Source:** Companion-artifact summaries (tooling).  
**v3.0 location:** Part VI / VI.7.  
**Status:** tooling.

The viewer / trainer ecosystem comprises companion artifacts that render Parts I–V structures interactively: Universal Lattice Trainer (VI.8), Newton Signature panel (VI.9), Helix and Garcia viewers (VI.10), Collatz-on-lattice tooling (VI.11), Lattice Path Racer (VI.14). These are companion artifacts, not kernel theorems; cross-references support the kernel content rather than extending it.

The FVLT Fourier viewer (`fvlt_fourier__14_.html`) displays ALG-1's single-phasor divisor contact at the reference gearbox $t_1=t_2=1$ within the six-parameter family $(k,\psi_3,s,\alpha,t_1,t_2)$. At fixed positive integer spin $s$, sweeping the factorial-window denominator $n_3=k!+1-\psi_3$ yields contact exactly at those available $n_3$ dividing $s$; the contact set is $\mathrm{Div}(s)$ intersected with the window. In particular, at $s=k!$ the sweep recovers $\mathrm{Div}(k!)$. The single slice $\psi_3=1$ tests only $n_3=k!$; it does not construct the whole lattice by itself. This is the ALG-1 arithmetic contact identity, while implementation availability is a separate tooling claim.

The cyclotomic-order panel (Panel B) of the FVLT Fourier viewer implements Algorithm Note ALG-2: at fixed $s$, plotting $m(N, s)$ vs $N$ resolves the gcd stratification as a set of linear diagonal branches indexed by $\mathrm{Div}(s)$. The viewer supports a $m_0$ / $m_{\mathrm{plot}}$ / $m_1$ display toggle to distinguish the three field-theoretic invariants; see `fvlt_fourier_viewer_patch_plan_alg2.md` for implementation details.

Continuous-$N$ winding between integer divisor nodes — the geometric content of Algorithm Note ALG-3 — is computable in the viewer by integrating the angular rate $s\pi/N^2$ between integer endpoints. Visualization options include unwrapped-angle trace, winding-number annotation between adjacent divisor pairs, and atomic-ratio highlighting (where the recovered $r$ is a prime factor of $s$).

The architectural pattern under which these viewers operate — classical arithmetic backend supplying factorizations, cached lattice assembly via CRT component reuse, instruments as subscribers to a shared compute state, ALG-3 as continuous transition readout layer — is specified in Architecture Note ANL-2 (Free Navigation Extension); see `anl_2_public_entry.md`. Per ANL-2's category boundary, the viewers and the framework as a whole do not autonomously factor integers; the classical backend supplies the facts, the lattice layer makes those facts navigable, the instruments supply the readout.

<a name="kernel-L4424"></a>

## VI.8 Universal Lattice Trainer

**Source:** Universal Lattice Trainer v2.13 (companion artifact, Robin + Claude, May 2026).  
**v3.0 location:** Part VI / VI.8.  
**Status:** tooling.

Universal Lattice Trainer (v2.13, Robin + Claude, May 2026): $\mathrm{Div}(N)$ input with $\Omega$-stratified rendering; fibered mode for $\mathrm{Div}(720720)$ realizing Rmk 2.2e (Part I / I.8) geometrically; cube-outline toggle for basis/complement architecture (Part V / V.4); walker schema v0.2 (Chris-locked). Preset overlays include factorial shells, primorials, superprimorials, Boolean cubes, $\mathrm{Div}(900)$ for $\delta_{\mathrm{apex}}$-vanishing verification.

The 3D Universal Lattice Trainer v0.1.3 extends to three dimensions, rendering the Definition 9.7 embedding (Part II / II.14) directly. WebGPU / Three.js rendering of the multi-prime polygonal embedding.

<a name="kernel-L4434"></a>

## VI.9 Newton Signature panel

**Source:** Newton Signature panel (companion to UL Trainer v2.13).  
**v3.0 location:** Part VI / VI.9.  
**Status:** tooling.

Newton Signature panel (companion to Universal Lattice Trainer v2.13). Measurement-only readout of polynomial signature for descent-through-zero walks (Part IV / IV.7 Note 2.2a.2). Reports: Newton interpolant degree, standard-form denominator, atom/jump/zero ribbon. Status: measurement instrument, not theorem-generating.

<a name="kernel-L4442"></a>

## VI.10 Helix and Garcia viewers

**Source:** helix_lattice.html + Garcia mode supercharacter viewer (companion artifacts, April 2026).  
**v3.0 location:** Part VI / VI.10.  
**Status:** tooling.

`helix_lattice.html` overview: Helix and Lattice modes; apex defect $\delta_{\mathrm{apex}}$ readout (Part II / II.15); presets including $\mathrm{Div}(900)$, $\mathrm{Div}(720720)$. Renders the multi-prime polygonal embedding (Definition 9.7) and the Hasse–helix correspondence (Lemma 9.7a).

**Exponent register as strand geometry (v3.1.1 tooling note).** The helix viewer renders the exponent register as strand geometry: a prime-direction strand has order $n_i = a_i + 1$, radius $1/n_i$, angular step $2\pi/n_i$, and $a_i$ cover-edges; the prime label itself enters only through phase/color. The exponent register and the prime register (cited in the source as Rmk 9.7g, which has no item in this kernel) are thus rendered as two orthogonal visual channels — geometry and phase. Consequently the local comb (the $m$ strands through any selected divisor, each a complete prime-$i$ fiber) is a visual readout of the exponent profile $(a_1, \ldots, a_m)$: counting cover-edges per strand recovers the profile. This is the viewer-side geometric analogue of the divisor-index $\to$ exponent-profile $\to$ path-product-spectrum route established in the C3d verdict (`c3d_verdict.md`). Tooling-level observation, code-verified against `helixBead` / `divisorPosition`; no theorem content affected.

**Garcia mode supercharacter viewer (April 2026).** CRT component decomposition panel, subgroup catalog, image energy distribution panel. Key finding (preserved): composite Garcia images need not inherit visible geometry from matching components — global form arises from CRT interaction. Garcia mode is an *orthogonal structural probe of FVLT shell moduli*. Basis shell ($720$) is subgroup-sparse ($\lambda = 12$); complement shell ($1001$, $\lambda = 60$) is Kloosterman-rich. The two $\lambda$ values agree with the Carmichael function $\lambda(N)$, the exponent of $(\mathbb{Z}/N\mathbb{Z})^\times$: $\lambda(720)=12$, $\lambda(1001)=60$; the viewer's statistic is not otherwise defined here, and this $\lambda$ is not the Fiedler value $\lambda_1$. Garcia mode operates on the algebraic side of Rmk 9.7h's CRT fibered presentation (Part II / II.16); no Garcia-specific kernel theorems assumed.

<a name="kernel-L4454"></a>

## VI.11 Collatz-on-lattice tooling

**Source:** CollatzLattice.html (companion artifact, April 2026).  
**v3.0 location:** Part VI / VI.11.  
**Status:** tooling.

`CollatzLattice.html` overview: breathing-lens architecture, prime-exponent Map accumulation, basis/complement prime classification ($\{2, 3, 5\}$ and $\{7, 11, 13\}$), basis-native index. Four architectural passes (April 2026) removed silent assumptions; VLM-readability pass added for AI/vision model consumers. Session record: `collatz_session_2026-04-21.md`. Renders the lattice-conditioned walk (Part IV / IV.10) of Collatz dynamics (Part IV / IV.11) as a live atlas traversal.

<a name="kernel-L4462"></a>

## VI.12 Serena and sovereign-AI instrumentation

**Source:** Serena scope (research-track; March–April 2026 milestones).  
**v3.0 location:** Part VI / VI.12.  
**Status:** research-track / application.

The Serena sovereign-AI stack instruments Parts I–V at infrastructure scale. Three-lobe architecture (Nucleus / Membrane / Scout) separates reasoning, orchestration, and perception across distinct compute roles; specific hardware, model, database, and networking choices live in Serena's companion documentation rather than in the kernel.

Four-tier staged congruence ladder (cheap → screen → FVLT → full) implements Parts I–V's diagnostic-priority structure as an epistemic control plane. Permanent manual gate on interpretive writes. StepLog with metrics_computed.

Serena v3.1.1 (March 2026) achieves Phase 1 (congruence) + Phase 2 (stack doc) + orchestrator rewrite. Genesis layer (April 2026): orbit decomposition of $(\mathbb{Z}/N\mathbb{Z})^\times$ derives Ramanujan sums as supercharacters — the substrate self-constructs (Part II / II.2 + II.8). Genesis pipeline (`genesis_pipeline.html`) implements Steps 0–5 of the FVLT pipeline (group → action → orbits → characters → supercharacter → profile).

<a name="kernel-L4474"></a>

## VI.13 Position-awareness as anti-hallucination discipline

**Source:** Note 9.7m application-half (v2.7.14).  
**v3.0 location:** Part VI / VI.13.  
**Status:** interpretive.

**Note 9.7m application half (preserved).** A computational or interpretive agent — including an LLM operating on FVLT-substrate data — situated at a divisor $d \in \mathrm{Div}(N)$ can verify its claimed position against the three locally-checkable invariants of Part II / II.18: cardinality $|\mathrm{comb}(d)| = 1 + \Omega_{\max}$, polygon-order multiset $\{a_i + 1\}_{i=1}^{m}$, strand-position vector $(e_i(d))_{i=1}^{m}$.

A claim of position at divisor $d$ that contradicts the local-comb cardinality has demonstrably misidentified its position. *"Hallucination is structurally constrained by inconsistency with locally-checkable invariants."*

**Refusal of overclaim (preserved).** Position-awareness does *not eliminate hallucination*; it is one anti-hallucination property among several. The structural availability of the local invariants supports proactive position-verification by AI agents operating on FVLT-substrate data. The invariants supply *what to check*; whether the agent checks them is a system-design question, not a kernel-theorem question.

**Superprimorial case (preserved).** For $\mathrm{Sp}_n$ (Part III / III.7 Rmk 9.7l), the polygon signature $\{2, 3, \ldots, n+1\}$ is a high-information fingerprint with no gaps — the framework's canonical instances for position-awareness audits. $\mathrm{Sp}_6$ in particular ($\tau = 5040$, $\Omega_{\max} = 21$, multiset $\{2, 3, 4, 5, 6, 7\}$) supplies a rich auditable structure.

<a name="kernel-L4488"></a>

## VI.14 Lattice racer and training tasks

**Source:** §F companion-spine (Phase 1.a complete); routing only.  
**v3.0 location:** Part VI / VI.14.  
**Status:** routed / definitional / applications.

Five task families for training AI agents on FVLT-substrate operation: navigation (find specified divisor under given constraints), reconstruction (rebuild lattice from partial information), bridge finding (identify proper bridges in $\mathrm{Div}(720720)$), position-awareness (verify claimed position against local invariants per VI.13), classification (place an atom in the Part III taxonomy).

Curriculum gradient: lattice fully drawn → progressively occluded → only $N$ given. Three implementation tiers: L1 perceptual fluency / L2 partial-occlusion reconstruction / L3a signed navigation winding-tolerant / L3b winding-sensitive (blocked by §E.4, Part IV / IV.13).

**§F companion-spine routing note (terse, per Robin's File 1 verdict 2).** §F companion-spine body carries the formal task specification: Def F.1 (lattice racer task) → inputs (lattice $N$, query type, occlusion level) → move budget (step / time bound) → scoring (correctness + efficiency) → curriculum (drawing reduction schedule) → three tiers (L1 / L2 / L3a / L3b). Status: definitional / applications; not theorem-bearing in v3.0. Phase 1.a green; five flags applied during audit. Full §F body remains routed; body-inclusion is post-v3.0.

---

<a name="kernel-L4502"></a>

# Part VII — Status, Scope, Open Problems, Notation, Bibliography

Part VII records item-level standing and the historical annotation conventions. The v2.2 vocabulary below is a provenance snapshot, while active metadata must be interpreted against the actual observed labels and each item's proof status; a label by itself never certifies the claim. Corrections in this successor take precedence over contradicted historical assertions.

<a name="kernel-L4506"></a>

## VII.1 Annotation and status vocabulary

**Source:** Front-matter vocabulary block (v2.2 frozen); §1.3 (v2.7.14); v2.7.x lived-practice qualifier ledger.  
**v3.0 location:** Part VII / VII.1.  
**Status:** definitional (governance).

The following v2.2 annotation vocabulary is retained as a historical convention, not a validated exhaustive current allowlist:

| Field | Values |
|---|---|
| `register` | proved \| definitional \| remark \| interpretive \| empirical \| conditional \| example |
| `status` | unconditional \| conditional \| empirical \| definitional \| interpretive \| open |
| `provenance` | original \| classical \| adapted |
| `depends` | comma-separated item numbers (e.g., 3.14, 4.9) \| none |
| `id format` | `PREFIX-NUM-SLUG` where `PREFIX ∈ {THM, DEF, COR, RMK, OBS, NOTE, EX}`, `SLUG ≤ 40 chars uppercase` |

**§1.3 Proof Status Convention (v2.7.14; Conditional row widened in the successor draft):**

| Status | Meaning |
|---|---|
| Unconditional | Proved from axioms; no unproven conjectures assumed |
| Conditional | Conditional on a named hypothesis, for example Goldbach's conjecture (verified for $n \leq 4 \times 10^{18}$); the item names the hypothesis it assumes |
| Empirical | Computationally verified; proof not yet established |

A `register: conditional` tag on an item whose status is `open`, as on Historical Thm 8.20h.3 and Historical Thm 8.14a, records a withdrawn claim pending proof (their headings state the withdrawal); it does not mean dependence on Goldbach or on another named hypothesis.

The candidate-derived observed-metadata allowlist is version `2026-10-25/candidate-45060fd1`, pinned to the SHA-256 in the atlas repair packet. It records exact literal values in that packet's `STATUS_VOCAB_CENSUS.json`: 21 distinct `register` strings, 37 distinct `status` strings, and 14 distinct `provenance` strings in single-line id comments of the pinned candidate. Composite strings are atomic observed values, not automatic proof categories. New metadata values require an explicit version bump and item-specific review; this census does not change any item's standing.

**Current-label rule (successor).** Preserve each item's literal register, status, and provenance string until an item-specific review changes its standing. The historical table above is not an active validator: current usage includes compound and later labels such as `structural`, `routed`, `application`, and `ATTESTED`, alongside the six historical cores. A machine allowlist must be versioned from an observed-token census, with aliases explicitly mapped; it must not silently upgrade a theorem, demote a proof, or rewrite metadata in bulk.

Compound statuses and qualifiers are retained literally as item-level evidence. Their mathematical standing is decided by the item's statement and proof record, not by automatic conversion to a historical core label.

<a name="kernel-L4538"></a>

## VII.2 Theorem / remark / note reference

**Source:** §16 Key Theorems Reference (v2.7.14).  
**v3.0 location:** Part VII / VII.2.  
**Status:** reference.

The §16 Key Theorems Reference (v2.7.14) is reorganized in v3.0 by the new architecture (Parts I–VII), not by v2.7.14 §-number. Theorem statements preserved verbatim with v3.0 destination annotations.

**Anchor map — key load-bearing theorems by v3.0 destination:**

| ID | v2.7.14 § | v3.0 destination | Status |
|---|---|---|---|
| Historical Thm 8.20h.3 (720 selection) | §8 | Part V / V.2 | global uniqueness withdrawn; verified local k=6 facts; exhaustion open |
| Thm K.2 (Cartesian Product Structure) | App. K | Part V / V.14 | unconditional |
| Thm K.3 (Fiedler Value $\lambda_1 = 1/\varphi^2$) | App. K | Part V / V.14 | unconditional |
| Historical Thm 8.14a (Closure Exhaustion) | §8.14 | Part V / V.15 | three checked local equalities; all-$k$ exhaustion open |
| Thm 8.20a ($\mathrm{Br}_3^{\mathrm{pos}}$ Canonical Bridge Family) | §8.4a | Part V / V.8 | unconditional |
| Lem 9.7a (Hasse–Helix Correspondence) | §9.7 | Part II / II.14 | unconditional |
| Lem 9.7c (Cancellation Law) | §9.7 | Part II / II.15 | unconditional |
| Rmk 9.7j (Crystal-Graph Identification) | §9.7 | Part II / II.17 | unconditional + interpretive |
| Rmk 9.7k (Local-Comb Cardinality Invariant) | §9.7 | Part II / II.18 | unconditional |
| Rmk 9.7l (Superprimorial Polygon Signature) | §9.7 | Part III / III.7 | unconditional |
| Lem 9.7q (Cyclotomic Field-of-Definition Bound) | §9.7 | Part II / II.15 | unconditional |
| Rmk 9.7r (Casus-Irreducibilis Threshold at $\mathrm{Sp}_6$) | §9.7 | Part II / II.15 | interpretive |
| Legacy Thm 11.3 (Strict Monoidal Functor) | §11 | Part II / II.20 | research-scoped / not active without hypotheses |
| Ambient charge-one Virasoro action | December Lean extension | [Part II / II.21](#ambient-polynomial-virasoro-action) | proved on rational polynomial states |
| Legacy §12 Virasoro branch | §12 | Part II / II.21 | non-normative research/history; not active theorem authority |
| Fock conductor readout and dual CRT | December Lean extension | [Part II / II.22](#fock-states-and-conductor-measurement) | proved with the stated degree, shell, and coprimality hypotheses |
| Legacy §13 Fock branch | §13 | Part II / II.22 | non-normative research/history; Stone–von Neumann, CCR, and number-operator claims not active |
| Legacy Thm 14.2 (Witt Recovery in prime limit) | §14.1 | Part VII / VII.5 | open dependency / not active |
| Rmk 14.4c (Parity Lock Arithmetic Fact) | §14 | Part VII / VII.6 | active arithmetic fact |
| Note 14.5 (P-adic Completion of the Atlas) | §14 | Part VII / VII.6 | mixed: exact finite core / interpretive completions / quarantined consequences |
| Cor 14.5a (Divisor Lattice as Unit-Orbit Quotient) | §14 | Part VII / VII.6 | exact finite theorem (i)–(v), verified; register mechanism grounded |

Cross-referenced by ID throughout Parts I–VI.

**ALG-1 — Single-Phasor Divisor Gate for Hasse Atom Construction**

**Statement:** At integer spin $s \in \mathbb{N}_{>0}$ and integer operating shell $N \geq 1$, the single-phasor imaginary part vanishes if and only if $N$ divides $s$:
$$\Im(z_1(N, s)) = 0 \iff N \mid s.$$

**Status:** Cleared (V1/V2 PASS recorded May 13, 2026; consolidated in `phasor_stack_final_audit_ingestion_packet.md` May 23, 2026).

**Dependencies:** Euler Bridge decomposition (`fvlt_fourier_instrument_spec_v0.md` §5); reference $t_2=1$ six-parameter family specialization (`fvlt_fourier_instrument_spec_v0.md` §1, §4).

**Distinction:** The Q-residual $\Im(z_1 + z_2)$ is a structural symmetry of the antipodal gearbox at integer spin (Lemma II.23.2) and vanishes for all integer $s$ when $t_1 \in \mathbb{Z}$; it is **not** the divisor detector. The single-phasor imaginary part is.

**Cross-reference:** ALG-1's divisor gate is the divisor-contact register of Rmk II.23.2c; it is disjoint in mechanism from Q-residual collapse (Cor II.23.2.1). In the nondegenerate scope of Cor II.23.2.2, the Q-residual zeros are the conjugate-pair locus $t_1 s \in \mathbb{Z}$ (the exact conjugacy locus, Cor II.23.2.2(ii)) together with the $\cos$ branch $\cos(t_2 s\pi/n_3) = 0$ (Cor II.23.2.2(iv)–(v)).

**ALG-2 — Cyclotomic Stratification of the Single-Phasor Curve at Integer Spin**

**Statement:** At integer spin $s$ and positive integer $N$, the normalized plotted single phasor $z_1/N^\alpha$ is a root of unity of order $m_{\mathrm{plot}}$. The Euler-residual and contact-normalized orders $m_0$ and $m_1$ refer to their separately defined normalizations; they are not all orders of that same plotted complex number. Put $d=\gcd(s,N)$, $p=s/d$, $q=N/d$:
$$m_0(N, s) = \frac{2q}{\gcd(p, 2q)}, \quad m_{\mathrm{plot}}(N, s) = \frac{2N}{\gcd((N-1)s, 2N)}, \quad m_1(N, s) = q.$$
For positive integer spin $s$ and positive integer $N$, the map $N\mapsto(d,p,q)$ with $d=\gcd(s,N)$ stratifies positive $N$ by divisors $d\mid s$; each stratum has $\varphi(s/d)$ members in $\{1,\ldots,s\}$ and $k\varphi(s/d)$ in $\{1,\ldots,ks\}$ for positive integer $k$. Zero and negative spin require separate conventions and are excluded from these count formulas.

**Status:** Cleared (V1/V2 PASS recorded May 23, 2026 via `phasor_stack_final_audit_ingestion_packet.md` after $k \cdot \varphi(s/d)$ stratum-size correction).

**Dependencies:** Euler Bridge decomposition (`fvlt_fourier_instrument_spec_v0.md` §5); ALG-1 (contact stratum recovery as $m_1 = 1$ case).

**Distinction:** $m_0$, $m_{\mathrm{plot}}$, $m_1$ are three distinct field-theoretic invariants with documented interconversions and parity relationships. Plots that collapse divisors to "$m = 1$" use the contact-normalized convention ($m_1$) and must label as such. $m_0 = m_{\mathrm{plot}}$ at even $s$; may differ by parity factor at odd $s$.

**ALG-3 — Continuous-Phasor Winding Recovery of Divisor Lattice Ratios**

**Statement:** For positive integer spin $s$, the canonical phasor angle $\theta(N) = (N-1)s\pi/N = s\pi - s\pi/N$ extends continuously in $N \in \mathbb{R}_{>0}$ as the **unwrapped** angle (not the principal-branch argument). For divisibility chain $N_1 \mid N_2$ with both inside $\mathrm{Div}(s)$, the angular winding is
$$\Delta\theta(N_1, N_2; s) = \int_{N_1}^{N_2} \frac{s\pi}{N^2}\, dN = s\pi\left(\frac{1}{N_1} - \frac{1}{N_2}\right) = \pi \ell (r - 1),$$
with $r = N_2/N_1$, $\ell = s/N_2$. The ratio $r$ is recoverable as $r = (\Delta\theta/\pi)/\ell + 1$.

**Status:** Cleared (V1/V2 PASS recorded May 23, 2026 via `phasor_stack_final_audit_ingestion_packet.md`).

**Dependencies:** Unwrapped-angle convention (instrument spec §13); ALG-1 (divisor vertex identification as endpoint anchoring).

**Distinction:** ALG-3 recovers divisor-lattice **ratios** via continuous winding (geometric content). Hasse adjacency in $\mathrm{Div}(s)$ requires the additional **combinatorial atomicity test** that $r$ is prime — equivalent to $r$ being atomic in $\mathrm{Div}(s)$. Geometry recovers ratios; lattice combinatorics decides which ratios are atomic.

**ALG-5 — Paired-Residual Branch Classifier and Dyadic Valuation Ladder**

**Statement:** Work in the nondegenerate paired Vernier gearbox of Cor II.23.2.2: $z_1=r\,e^{i(n_3t_1-t_2)s\pi/n_3}$, $z_2=r\,e^{i(n_3t_1+t_2)s\pi/n_3}$, with $n_3\in\mathbb Z_{>0}$ for the (S3) valuation claim, real $r\ne0$, and real $t_2\ne0$. The (S1)–(S2) phase and continuous-spacing formulas also make sense for real $n_3>0$; only (S3) asserts $v_2(n_3)$. Put $A=t_1s\pi$ and $B=t_2s\pi/n_3$. Three readout steps:

*(S1) Branch classifier.* Every Q-zero ($\mathrm{Im}(z_1+z_2)=0$) carries at least one of two labels, and the label set is exhaustive by Cor II.23.2.2(iv):
$$\textsf{ALIGN}: t_1 s \in \mathbb{Z} \quad (e^{2iA}=1,\ \text{conjugacy}), \qquad \textsf{SPREAD}: \tfrac{t_2 s}{n_3} \in \mathbb{Z}+\tfrac12 \quad (e^{2iB}=-1,\ \text{cancellation without pairing}),$$
with $\textsf{ABSORBED}$ = both. No Q-zero is unlabeled; no non-zero point is labeled. This is Rmk II.23.2c's guard — *off-lattice Q-zeros must not be read as conjugate-pair witnesses* — made executable as a decision procedure over the continuous Q-residual sweep.

*(S2) Spacing readout.* The $\textsf{SPREAD}$ zeros are $s_k=n_3(2k+1)/(2t_2)$ for $k\in\mathbb Z$. The oriented increment $s_{k+1}-s_k=n_3/t_2$ can be negative; adjacent points in increasing $s$ order have positive spacing $n_3/|t_2|$. At known nonzero $t_2$, that spacing recovers positive $n_3$ in a continuous-$s$ sweep. This is a residual-curve readout, not an arithmetic extension of the divisor atlas.

*(S3) Dyadic valuation ladder.* At $t_1 = 1$, step the spread gear through $t_2 = 2^j$, $j = 0, 1, 2, \ldots$ Absorption of the $\textsf{SPREAD}$ family into the alignment lattice is **all-or-nothing at each rung**: the point $s = n_3(2k+1)/2^{j+1}$ is an integer iff $j+1 \leq v_2(n_3)$, and since $v_2(n_3(2k+1)) = v_2(n_3)$ for every $k$ (odd cofactor), the condition is $k$-independent. Therefore
$$v_2(n_3) \;=\; \min\{\, j \geq 0 : \textsf{SPREAD} \text{ zeros are off-lattice at } t_2 = 2^j \,\}.$$
The paired residual reads the 2-adic valuation of $n_3$ — one exponent coordinate of the divisor-lattice profile, one factor of the Cartesian decomposition (Thm K.2) — from the cancellation spectrum, with no division performed. Cor II.23.2.2(vi) (parity absorption) is the $j = 0$ rung.

**Scope:** The pair's spread branch is $\zeta_2$ on the doubled spread phase (Cor II.23.2.2(iv)); the two-tooth gearbox is intrinsically a **dyadic instrument**. There is no odd-prime analogue within the resident pair. The integer divisor scan (Rmk II.5a, ALG-1) never meets the $\textsf{SPREAD}$ progression; ALG-5 operates on the continuous residual readout.

**Status:** Cleared (Opus cold audit PASS 2026-07-04; companion `verify_alg5.py` ALL PASS, byte-reproduced at seed 30030 with 27,872 detected Q-zeros). Unconditional-tier claims (S1)–(S3), each an elementary consequence of Cor II.23.2.2 plus the $k$-independence identity $v_2(n_3(2k+1)) = v_2(n_3)$. Verification record: S1 over 40,000 randomized samples (27,872 detected Q-zeros, unlabeled 0, false labels 0); S2 over 2,000 samples (spacing exact, zeros genuine); S3 exhaustive over the full $n_1 = 6$ shell $n_3 \in 1..721$ at $j \in 0..11$ (all-or-nothing at every rung; ladder $= v_2(n_3)$ everywhere) plus 200 random $n_3 \leq 10^9$. Bibliography-tier readout instrument (Algorithm Note) parallel to ALG-1/2/3; the II.23.2.2 prerequisite is satisfied as of the v3.2.3 commit.

**Dependencies:** II.23.2.2 (all three steps); II.23.2, II.23.2.1 through it. Cross-references: II.23.2c (S1 is its guard made executable); II.5a, ALG-1 (scan-register disjointness); K.2 (exponent coordinate read by S3); II.23.8 (measurement-side mirror).

**Distinction:** ALG-1 reads set membership (single-phasor divisor gate); ALG-2 reads gcd strata; ALG-3 reads lattice ratios via continuous winding. ALG-5 is the **first pair-side readout**: it reads from $\mathrm{Im}(z_1+z_2)$, not from a single phasor or a winding, and it returns a **$p$-adic exponent coordinate** ($p = 2$) rather than a set, a stratum, or a ratio. Mirror relation: II.23.8 localizes $\zeta_q^k$ coherence breaks on the measurement side; ALG-5 classifies $\zeta_2$ cancellations on the generative/phasor side. Firewalls (standing): $v_2$ is classically trivial — the content is that the exponent coordinate is **native to the phasor register**, not that it is newly computable; no factoring advantage claimed; no quantum advantage claimed (Remark II.22a register discipline). **Reserved-designation separation:** ALG-5 is distinct from the reserved ALG-4 / RES-3 question — ALG-4 names the open bridge-architecture readout problem (recovering $\mathrm{Br}_3^{\mathrm{pos}}$ pairings from the phasor stack); ALG-5 reads $p$-adic exponent coordinates and makes no bridge claim. The two are different questions on different structures; neither subsumes the other.

**Extension boundary (centered comb companion).** ALG-5 retains the paired readout and domain stated above. On their common declared domain, its pair is the $m = 2$ specialization, with $N = n_3$, of the companion `fourier_handoff_clifford/fvlt_centered_comb_lemma.md`; this identification does not extend the companion beyond its stated integer parameter restrictions. The 2026-08-05 lock seats that note at the instrument/bibliography tier, outside the kernel. The $m \ge 3$ extension remains EXT at its own gate. The II.23.9 label "ALG-5 (centered m-comb)" refers to that companion family and does not extend the pair-only (S1)–(S3) or the dyadic scope here. No general-comb definition, result, new algorithm designation, factoring advantage or quantum advantage is asserted by this pointer.

**ANL-2 (Free Navigation Extension, v3.1.13).** The FVLT phasor stack (ALG-1, ALG-2, ALG-3) composes with a classical arithmetic backend and a shared compute layer to form a distributed coordinate-readout architecture in four layers: classical arithmetic backend → cached lattice assembly (CRT component reuse + global axis recomposition, derivable from Thm K.2) → shared compute layer (subscriber pattern) → ALG-3 continuous transition readout. Category boundary: classical algorithms supply the facts; the lattice makes them navigable; instruments supply the readout. FVLT does not autonomously factor integers. Empirically grounded by the C3 experiment (May 24, 2026; `c3_verdict.md`): combinatorial-geometric invariants DIRECT, spectral invariants DOWNSTREAM-DERIVABLE, bridge architecture SEPARATE LAYER. See `anl_2_public_entry.md` for the architecture note.

<a name="kernel-L4637"></a>

## VII.2a Fold concordance — v2.7.x label → v3.0 Part address

**Source:** v3.0 fold-map (front-matter v3.0 changelog comment, prose); per-subsection `**Source:**` headers across Parts I–VII (structured inverse).  
**v3.0 location:** Part VII / VII.2a.  
**Status:** reference (navigation aid; no theorem content).

The dual-reference convention (How to read this document) gives every subsection a backward-pointing `**Source:**` header — its v2.7.14 / v3.0-alpha origin. This table is the structured *forward* inverse: it resolves any v2.7.x §-label (or appendix / companion-spine label) to the v3.0 Part address(es) where its content now lives. It promotes the prose fold-map of the front-matter v3.0 changelog comment into a citable, addressable form. **SPLIT** marks a v2.7.x label whose content was deliberately divided across more than one v3.0 address (per Fold Map Rules 9–11 and the substrate/instrument/atlas/canonical separations); the addresses are co-equal, not primary-plus-secondary. The §9.7 cluster — the largest dissolved v2.7.x section — carries its own item-level detail table below the macro-section table.

<a name="kernel-L4645"></a>

### Macro-section concordance

| v2.7.x label | v3.0 address(es) | note |
|---|---|---|
| §0.5 substrate-agnostic instrumentation | VI.1, VI.4 | |
| §1.1 foundational principle | VII.3 (clauses also I.3, I.4, I.10) | |
| §1.2 scope and limitations | VII.3 | |
| §1.3 annotation / status vocabulary | VII.1 | |
| §1.4 Hasse readout | II.1 (37-node framing V.5; Rmk 1.2 / 1.2a) | |
| Rmk 1.5b coordinate vs closure substrate | I.10 (coordinate-half) + II.19 (closure-half) | SPLIT |
| Rmk 1.5c same divisor, two readouts | II.3 | |
| Rmk 1.6a factorization regimes | I.9 | SPLIT (substrate-construction half) |
| Rmk 1.6b three observation contexts | II.19 (predecessor anchor II.23) | |
| §2 preamble — factorization / divisor atoms | I.1 | |
| §2.1, §2.3 factorial grading / shells; Def 2.2d | I.6 | |
| §2.2, Cor 2.2b.1 lattice metric | I.7 | SPLIT (substrate-geometry half) |
| Prop 2.2b.2 atlas-as-lattice | I.5 | |
| Rmk 2.2a.1 difference–slope duality | IV.6 | |
| Note 2.2a.2 metric ↔ polynomial degree / two senses of shell | I.6 (two-senses) + IV.7 | SPLIT |
| Rmk 2.2e coprime products / fibered decomposition | I.8 | |
| §3 preamble, §3.4, §3.5 trilattice / Möbius | II.4 | |
| §3.6, §3.7, §3.8 Vernier interference | II.5 | |
| §4 preamble, §4.1, §4.2, §4.3 | II.5 | |
| §4.4, §4.5, §4.6, §4.7a phasor collapse / clinamen / unitarity | II.6 | |
| §5 preamble, §5.1, Def 5.1 FVLT transform | II.7 | |
| §5.2, §5.5 body weighted Ramanujan / supercharacters | II.8 | |
| §5.3, §5.4 decomposition / reconstruction / diagnostic priority | II.9 | |
| §5.5 preamble, Rmk 5.7a coprime-indicator decomposition | II.2 | |
| Def 5.1a persistent lattice energy state | II.10 | |
| §5.6 variational completion | II.11 | |
| §6.1–§6.4 Goldbach resonance | III.11 | |
| §7 gauge structure | II.12 | |
| §8 preamble — canonical instrument motive | V.1 | |
| §8.2 generalized shell regimes | III.12 | |
| §8.3 primorial sampling / scanner | III.12, III.13 + II.8 (scanner-mechanics half) | SPLIT |
| §8.4 basis–complement architecture | V.4 | |
| §8.4a bridge architecture / depth / correspondence | V.7, V.8, V.9 | |
| §8.4b complement topology / selection of $N$ | V.10 | |
| §8.5 complement algebra, numerical semigroup $\langle B' \rangle$ | V.11 | |
| §8.6 Möbius–Betti bridge | V.12 | |
| §8.7 spinor–tensor bridge | V.13 (720-specific) + II.13 (general-representation half) | SPLIT |
| Thm 8.14a closure exhaustion / loop topology | V.15 | |
| Appendix K graph invariants of $\mathrm{Div}(720)$ | V.14 (atom-local Thm K.2 also III.5, V.3) | |
| §9 helix-readout core (preamble, §9.1, §9.1a, §9.2, §9.3 preamble, Rmk 9.3b, Rmk 9.3c, §9.3a, Note 9.3a.1) | II.13 | |
| Rmk 9.3d residue-fan architectural content | II.1 (Hasse half) + V.10 (720-reading half) | SPLIT |
| Rmk 9.3e zero as carrier event | I.4 + IV.4 | SPLIT |
| Rmk 9.3f atom / jump / zero typology | I.4 + IV.4 | SPLIT |
| Rmk 9.3g unit floor and fraction boundary | IV.5 | |
| §9.4 classical objects (SL(2,ℤ), Ford, Stern–Brocot, isometry types) | II.4 + II.5 + II.13 + VII.7 (OP 25) | SPLIT |
| Rmk 9.4a, Note 9.4b walk-regime taxonomy | II.10 | |
| §9.5 fiber regimes | III.10 | |
| §9.6 Farey / Mandelbrot / Rogers–Ramanujan cousin atlas | III.14 | |
| **§9.7 cluster (multi-prime embedding and its readouts)** | **see §9.7 detail table below** | SPLIT (dissolved) |
| Cor II.23.2.2 | Part II / II.23.2 | v3.2.3 additive |
| Rmk II.23.2c | Part II / II.23.2 | v3.2.3 additive |
| §10.1–§10.8 algorithmic speedups | VI.6 | |
| §11 monoidal functor structure | II.20 | |
| §12 coprime Virasoro algebra | II.21 | |
| §13.1–§13.8 Fock-space representation | II.22 | |
| §14.1, §14.2, §14.2a, §14.3 limit structures | VII.5 | |
| §14.2b, §14.2c, §14.2d structural recognition / autonomy | VII.6 | |
| §15 signal processing pipeline | VI.5 | |
| §16 Key Theorems Reference | VII.2 | |
| §16.1 open problems | VII.7 | |
| §Notation | VII.8 | |
| §References | VII.9 | |
| companion-spine §C signed completion / winding | I.3 + IV.12 | routed (body not folded) |
| companion-spine §E open trajectory questions | IV.13 | routed (body not folded) |
| companion-spine §F lattice racer / training tasks | VI.14 | routed (body not folded) |
| companion-spine §G representation-readout | core content II.17, II.22, V.13; body routed | routed (body not folded) |

<a name="kernel-L4716"></a>

### Post-v3.2.5 working-fold concordance (v3.2.6)

| Item | Kernel home | Status |
|---|---|---|
| Def II.23.9 | Part II / II.23, after II.23.8 | locked by Robin 2026-07-23; folded verbatim from the locked entry |
| Lemma II.23.9a | Part II / II.23, after Def II.23.9 | locked by Robin 2026-07-23; folded verbatim from the locked entry; guard G2 since changed by declared edit G2-N6-CHI-PARENTHETICAL (see the VII.2a II.23.9 note) |
| Rmk II.23.9b | Part II / II.23, after Lemma II.23.9a | locked by Robin 2026-07-23; folded verbatim from the locked entry |
| Prop II.23.9c | Part II / II.23, after Rmk II.23.9b | locked by Robin 2026-07-23; folded verbatim from the locked entry |
| Cor II.23.9d | Part II / II.23, after Prop II.23.9c | locked by Robin 2026-07-23; folded verbatim from the locked entry |
| Lemma II.5g (Phase Reduction for Profile Modes) | Part II / II.5, after Rmk II.5f | independently cold-passed; numbered; item-locked by Robin 2026-10-12 |
| Definition II.5h (Phase-Mode Farey Contact Graph) | Part II / II.5, after Lemma II.5g | independently cold-passed; numbered; item-locked by Robin 2026-10-12 |
| Lemma II.5i (Exact Denominator-Partner Criterion) | Part II / II.5, after Def II.5h | independently cold-passed; numbered; item-locked by Robin 2026-10-12 |
| Corollary II.5i.1 (Contact Is Cross-Denominator) | Part II / II.5, after Lemma II.5i | independently cold-passed; numbered; item-locked by Robin 2026-10-12 |
| Corollary II.5j (Farey Isolation Criterion) | Part II / II.5, after Cor II.5i.1 | independently cold-passed; numbered; item-locked by Robin 2026-10-12 |
| Corollary II.5j.1 (Endpoint Form and Complement Symmetry) | Part II / II.5, after Cor II.5j | independently cold-passed; numbered; item-locked by Robin 2026-10-12 |
| Proposition II.5k (Contact Count Does Not Determine Connectivity) | Part II / II.5, after the worked fixture | independently cold-passed; numbered; item-locked by Robin 2026-10-12 |
| Corollary II.23.5c | Part II / II.23.5, after Rmk II.23.5b | ATTESTED; machine PASS; item-locked by Robin 2026-10-12; attestation seated: false |
| Definition–Proposition II.23.5d | Part II / II.23.5, after Cor II.23.5c | ATTESTED; machine PASS; item-locked by Robin 2026-10-12; attestation seated: false |
| Definition II.23.5e | Part II / II.23.5, after Def–Prop II.23.5d | ATTESTED; machine PASS; [GS20] present in the working bibliography (`kernel/next/bibliography.md`); item-locked by Robin 2026-10-12; attestation seated: false |

<a name="kernel-L4736"></a>

### Post-v3.3.1 item additions (v3.4.0)

Native items added by a successor plan under the item-addition policy adopted by saphir 2026-11-03 (`docs/governance/KERNEL_ITEM_ADDITIONS_v0_2.md`, rule 8). An added item has no v2.7.x label. Its item-index row is a new file in its successor folder; `kernel/next/ITEMS.json`, the locked v3.2.7 stage record, is not edited.

| Item | Kernel home | Status |
|---|---|---|
| Remark 9.7j.1 (Symmetric Chain Decomposition by the Diagonal Tensor Rule) | Part II / II.17, after Rmk 9.7j | new in v3.4.0; declared native item addition RMK-9.7j.1-SYMMETRIC-CHAIN-DECOMPOSITION; unconditional (classical, cited) + interpretive (address), as in its tag; not item-locked; item-index row and Lean link (finite instances and general rank lemmas only) in `kernel/post-v3.3.1/ITEMS_ADDED.json` |

<a name="kernel-L4744"></a>

### §9.7 cluster detail (subsumed landing table)

The §9.7 multi-prime embedding was a single v2.7.x mega-section; the v3.0 fold dissolved it into instrument subsections II.13–II.19, with the atlas-family and scope members placed in their natural atlas / canonical / status homes. This table is the item-level resolution.

| §9.7 item | register / status | v3.0 address(es) |
|---|---|---|
| Def 9.7 multi-prime divisor-lattice embedding | definitional | II.14 |
| Lemma 9.7a Hasse–helix correspondence | unconditional | II.14 |
| Def 9.7b apex defect | definitional | II.15 |
| Lemma 9.7c cancellation law | unconditional | II.15 |
| Rmk 9.7d compressed-shadow framing | interpretive | II.15 |
| Rmk 9.7e arithmetic-crystal vocabulary | interpretive | II.14 |
| Rmk 9.7f basis/complement congruence + joined objects | interpretive / unconditional | II.16 (general congruence) + III.2 (symmetric-atom half) + V.4 (720/1001 instantiation) |
| Rmk 9.7h CRT fibered presentation | interpretive | II.16 |
| Note 9.7i fiber compatibility / non-crystallographic regimes | interpretive / unconditional | III.10 |
| Rmk 9.7j crystal-graph identification of $\mathrm{Div}(N)$ | unconditional / interpretive | II.17 |
| Rmk 9.7k local-comb cardinality invariant | unconditional | II.18 |
| Rmk 9.7l superprimorial polygon signature | unconditional | III.7 |
| Note 9.7m position-awareness invariants | interpretive | II.18 (invariant-check half) + VI.13 (anti-hallucination application half) |
| Note 9.7n closure-lattice portability | structural scope | VII.4 + III.16 (ontology atlas) |
| Def 9.7o / Lemma 9.7o winding-only reversal | definitional / unconditional | II.14 |
| Rmk 9.7p apex-defect coarseness vs tensor-sector support | interpretive | II.15 |
| Lemma 9.7q cyclotomic field-of-definition bound | unconditional | II.15 |
| Remark 9.7r casus-irreducibilis threshold at $\mathrm{Sp}_6$ | interpretive (staircase-restricted) | II.15 |
| Rmk 9.7z chirality–winding coincidence under κ-palindromy | unconditional (κ-palindromic sufficiency; at-most-two states) + open (weighted-height point-multiset necessity) + interpretive (framing) | II.15 |

> *The concordance is the kernel's resident index. A skill or external reference resolving a v2.7.x label points here, rather than carrying its own enumeration of the fold.*

<a name="kernel-L4772"></a>

### Post-v3.2.6 errata notes (II.23.9; applied 2026-10-20)

Additive notes. In the locked v3.2.7 release these notes left the II.23.9 text byte-unchanged. In this successor draft the II.23.9 text differs from the locked v3.2.7 bytes only by three declared edits: REPAIR-HUNK-146 (the reciprocal shell-swap gloss in Rmk II.23.9b) and REPAIR14-C-02-POINTER (the pointer from Def II.23.9 to the parameter note below), listed in `kernel/successor/CORRECTIONS.json`, and G2-N6-CHI-PARENTHETICAL, listed in `kernel/post-v3.3.0/CORRECTIONS.json` (guard G2 of Lemma II.23.9a no longer calls the branch change $c\mapsto -c$ "the $n_6$ / χ winding-reversal"; saphir 2026-10-30). The locked v3.2.7 text and its lock records stand as history. Sources: `docs/errata/next/` R1 and R2b (adopted by Robin 2026-10-12) and G4 (finding by Codex; applied at saphir's instruction 2026-10-20).

**Reference note (II.23.9 dependency list).** In the II.23.9 dependency list, "Def 9.7 (product-torus / Clifford-family shells)" is best read as a context citation of the §9.7 embedding cluster, as the drafting packets indicate. Base Def 9.7 (Part II / II.14) is the multi-prime divisor-lattice embedding; it does not construct the $S^3$ product tori or Clifford-family shells glossed there. Those objects ($T_\rho$ and the shells of radius $\rho$) are defined in Def II.23.9 and Prop II.23.9c. No step of Def II.23.9–Cor II.23.9d uses a result of the §9.7 cluster, which enters only through the distinction from Def 9.7b and the scope deferral of Note 9.7n. This note changes no II.23.9 text; the declared successor edits to II.23.9 are those named at the head of these notes.

**Parameter note (II.23.9).** Keep the nondegeneracy conditions of Def II.23.9 ($n_6\ne0$, hence $\rho>0$, with amplitudes $a,b>0$). With $p=Nt_1$, $q=-ct_2$ and $k_c=p-q$: the normalized quotient circle map of Lemma II.23.9a has degree $k_c$ when $k_c\in\mathbb Z$; the unreduced $S^3$ lift closes over $\tau\in[0,2\pi)$ when $p,q\in\mathbb Z$; and the gcd reduction $d=\gcd(|p|,|q|)$ of G3–G4 and Cor II.23.9d uses $p,q\in\mathbb Z$ with $d>0$. These conditions import nothing from the centered-comb companion and leave the real-$t_2$ domains of II.23.2 and ALG-5 unchanged. For $c=\pm1$, $k_c$ is the II.23.2 gearbox index; for other $c\in\mathrm{comb}(m)$ it is the same expression.

**Winding note (Lemma II.23.9a G4).** For a nonstatic branch with $d=\gcd(|p|,|q|)>0$, the unreduced winding $k_c$ equals the rendered one-traversal winding $k_c/d$ exactly when $d=1$ or $k_c=0$. The case $k_c=0$ with $d>1$ (e.g. $p=q=2$) is the Hopf-fiber degeneration of G1, where both windings are $0$.

<a name="kernel-L4782"></a>

## VII.3 Scope discipline

**Source:** §1.1, §1.2, Rmk 1.1 (v2.7.14); Lucretian Ratioque-eight-principles framing (v2.7.x).  
**v3.0 location:** Part VII / VII.3.  
**Status:** governance / interpretive.

<a name="kernel-L4788"></a>

### §1.1 Historical Foundational Principle (v2.7.14 quotation; superseded in active scope)

**The structure is the algorithm.**

**FVLT is a resolution theory indexed by factorial depth.** The transform is the measurement apparatus. The framework is about what distinctions are available — what can be resolved — at a given structural depth. Results are terminal rather than asymptotic because the limits are architectural, not computational.

In the active atlas-general formulation, the substrate is $\mathcal A_{\mathbb N}$ and factorial shells $\mathrm{Div}(k!)$ are a named local tower of instruments. $S_k$ belongs to its explicitly defined group-action register; it does not restrict the integer domain of the atlas. Any saved computation requires a specified algorithm, input model, and proof, and no general elimination of GCD or resonance queries follows merely from the factorial geometry. The preceding factorial-only wording is historical provenance.

**Lucretian governing principle.** *Naturae species ratioque* — the look and logic of nature. The framework's methodology is descriptive, not prescriptive. It shows what IS and what MEANS; it does not prescribe what to do.

**Ratioque eight principles (carried throughout the framework):**

(1) Perception over prediction. (2) Description over prescription. (3) Questions over answers. (4) Transparency over authority. (5) Accessibility over sophistication. (6) Civic purpose over private advantage. (7) Memory over forgetting. (8) Humility over certainty — clinamen is the foundation.

The framework shows what IS and MEANS, not what to do. It can say "this harms X," not "therefore do Y." It generates inquiry, not conclusions. Summary first, complexity on demand.

<a name="kernel-L4804"></a>

### §1.2 Scope and Limitations (v2.7.14 text, edited)

To prevent misinterpretation:

| Claim to Avoid | Reality |
|---|---|
| "Proof of Goldbach" | Pair coverage remains conditional on Goldbach (Thm 6.3). The former purity assertion in Thm 6.2 is open pending a cross-channel definition and proof. |
| "$O(1)$ for everything" | $O(1)$ coprimality applies specifically to prime vs. factorial modulus with $k$ fixed. |
| "Competes with FFT" | FFT resolves individual additive characters; FVLT groups those modes by conductor (Rmk 1.1). The two can be complementary for an application; no blanket distinct-symmetry or computational advantage is asserted. |
| "Numerology" | Finite identities, measurement conventions, interpretations, and open research claims carry distinct standings; only item-specific proofs warrant theorem status. |

<!-- id: RMK-1.1-FFT-VS-FVLT | register: remark | status: unconditional | provenance: original | depends: none -->
**Remark 1.1 (FFT/FVLT comparison, scoped).** The ordinary finite Fourier transform resolves individual additive characters $e^{2\pi ikn/N}$. Exact-conductor subspaces group those Fourier modes by their order $q\mid N$; Ramanujan sums are canonical sums over the modes of a fixed conductor. FVLT's conductor-grouped measurements can be complementary to mode-level inspection for an application, but no blanket distinct-symmetry or computational advantage is asserted.

<a name="kernel-L4818"></a>

## VII.4 Closure-lattice portability

**Source:** Note 9.7n (v2.7.13/14).  
**v3.0 location:** Part VII / VII.4.  
**Status:** structural scope.

<!-- id: NOTE-9.7n-CLOSURE-LATTICE-PORTABILITY | register: note | status: structural | provenance: original | depends: RMK-1.5b-CLOSURE-SUBSTRATE, 9.7, 9.7b, 9.7c, 9.7f -->
**Note 9.7n (Closure-Lattice Portability is Conditional, v2.7.13, preserved verbatim).** The §9.7 architecture is specifically the *geometric realization of the arithmetic divisor lattice*. Its theorems — Hasse–helix correspondence (Lem 9.7a, Part II / II.14), cancellation law (Lem 9.7c, Part II / II.15), strain non-additivity under join (Rmk 9.7f, Part V / V.4) — are unconditional inside that arithmetic substrate but conditional outside it.

A closure-lattice abstraction — replacing $\mathrm{Div}(N)$ with a concept lattice $\Lambda_{\mathrm{desc}}(O, \Sigma, I)$ via Formal Concept Analysis (Galois closure between extents and intents, cf. Rmk 1.5b / Part II / II.19) — gives an architectural template, *not an automatic theorem schema*. Each component must be re-earned from the extracted substrate.

| Component | Arithmetic §9.7 | Closure-lattice abstraction |
|---|---|---|
| closure object | $\mathrm{Div}(N)$ | $\Lambda_{\mathrm{desc}}(O, \Sigma, I)$ via FCA Galois closure |
| rank | $\Omega(d) = \sum e_i$, canonical | must be declared (specificity depth, closure-size depth, etc.) |
| covers | multiply by one prime | one-step semantic refinement / closure cover |
| phase / bank assignment | canonical prime ordering, $\varphi_i = 2\pi i/m$ | declared semantic axes; orthogonality not free |
| cancellation law | unconditional (character orthogonality on $\mathbb{Z}/m$) | conditional on chosen phase/bank orthogonality |
| strain | unconditional once embedding is fixed | diagnostic, not theorem-level until tested |
| join | strain non-additivity proven (Rmk 9.7f) | architectural caution: ontology joins must recompute strain globally |

**Substrate extraction (four sequential conditions).** §9.7 transfers to an ontology lattice only after:

1. A typed property graph is closed into a concept lattice via FCA.
2. The lattice is ranked by an explicit $\Omega_{\mathrm{desc}}$.
3. Semantic axes are declared and assigned to banks.
4. Phase orthogonality is computed on the chosen bank assignment, or shown to fail.

Substrate extraction is upstream of every §9.7 mechanism; skipping it produces visualization without warrant.

**Join warning.** *Ontology joins must recompute strain globally.* Merged lattices may introduce phase-redistribution strain through shared axes — *person, date, approval, obligation, authority* — that no fragment exhibits alone. That strain is the semantic equivalent of the $720720$ phase-redistribution result.

**L1c containment.** L1c (banked attention over ontology lattices, parallel to L1a CVA over $\mathrm{Div}(720)$) is *active research track, not kernel theorem*. §9.7 / v2.7.13 holds arithmetic geometry locked; this note marks the scope boundary. Smallest real L1c test: FCA on Serena's property graph, helix-lattice viewer aimed at $\Lambda_{\mathrm{desc}}$. *Raw graph first, closure lattice second, geometry third.* Pass/fail criterion: if the crystal's closures and strains match editorial sense, L1c has a working substrate; if not, the failure localizes to substrate extraction. Falsifiable without putting kernel theorems at risk.

> *The multi-prime embedding provides an architectural template, not an automatic theorem schema: outside $\mathrm{Div}(N)$, closure, rank, phase, bank, and cancellation must be re-earned from the extracted substrate.*

<a name="kernel-L4854"></a>

## VII.5 Limit structures

**Source:** §14.1, §14.2, §14.2a, §14.3 (v2.7.14); Thm 14.2, Def 14.3, Thm 14.4, Rmks 14.4a, 14.4b.  
**v3.0 location:** Part VII / VII.5.  
**Status:** per §14 block-level.

<a name="kernel-L4860"></a>

### §14.1 The Prime Limit

For $n = p$ prime, let $U = K(p) = \{1, 2, \ldots, p - 1\}$, the unit set of $\mathbb{Z}/p$. The sumset $U + U$ covers all of $\mathbb{Z}/p$ for $p \geq 3$ (Cauchy–Davenport: $|U + U| \geq \min(p, 2p - 3) = p$); at $p = 2$, $U + U = \{0\}$.

<!-- id: THM-14.2-WITT-RECOVERY | register: research-proposal | status: open | provenance: original | depends: none -->
**Open Dependency 14.2 (Witt Recovery, not active).**
$$
\lim_{p \to \infty} \mathrm{witt}_p^{\mathrm{cop}} / I_p \;\cong\; \mathrm{witt}.
$$
This legacy recovery claim depends on quotient data not established in v3.2.0 and is not active theorem authority.

<a name="kernel-L4871"></a>

### §14.2 The Factorial Inverse Limit

<!-- id: DEF-14.3-PRO-HEISENBERG | register: proposed-construction | status: research-proposal | provenance: original | depends: 12.3, 12.4 -->
**Definition 14.3 (Pro-Heisenberg Algebra, proposed/historical).**
$$
\hat{\mathfrak{h}}_! \;=\; \varprojlim_m \left(\mathrm{witt}_{m!}^{\mathrm{cop}} / I_{m!}\right).
$$
This object depends on the quarantined quotient branch and is not active in v3.2.0.

<!-- id: THM-14.4-PROFINITE-INDEXING | register: group-fact | status: active-arithmetic-fact | provenance: adapted | depends: none -->
**Arithmetic/Group Fact 14.4 (Factorial-unit inverse limit, active).**
$$
\varprojlim_m (\mathbb{Z}/m!\mathbb{Z})^\times \;\cong\; \widehat{\mathbb{Z}}^\times.
$$
No Heisenberg, Fock, or quotient consequence is attached to this active fact.

<a name="kernel-L4887"></a>

### §14.2a Structural coherence of the inverse limit

The group-level inverse system of units inherits structural coherence from the factorial filtration: transition maps between unit groups are compatible, and the projective limit exists. The legacy algebraic inverse limit remains quarantined with Def 14.3.

<!-- id: RMK-14.4a-CARDINALITY | register: group-fact | status: active-arithmetic-fact | provenance: original | depends: 14.4 -->
**Remark 14.4a (Cardinality of the Unit Limit, active arithmetic/group fact).** Each finite group $(\mathbb{Z}/m!\mathbb{Z})^\times$ has $\varphi(m!)$ elements. The union of finite-stage labels is countable ($\aleph_0$). The inverse limit $\widehat{\mathbb{Z}}^\times$ has cardinality $2^{\aleph_0}$ (the continuum). No Fock-space or Heisenberg conclusion follows from this cardinality statement.

<!-- id: RMK-14.4b-INTERNAL-CH | register: remark | status: interpretive | provenance: original | depends: 14.4a -->
**Remark 14.4b (Internal Cardinality Observation, interpretive).** Within the factorial tower construction, the only cardinalities that appear are: finite, countable ($\aleph_0$), continuum ($2^{\aleph_0}$). No intermediate cardinality appears inside this declared construction. This does not constitute a proof of CH in full ZFC generality — proving CH would require showing no set of any kind has intermediate cardinality, which is independent of ZFC by Gödel/Cohen.

<a name="kernel-L4897"></a>

### §14.3 The Adelic Perspective

The profinite unit limit is $\widehat{\mathbb Z}^{\times}\cong\prod_p\mathbb Z_p^{\times}$, the full compact product of local unit groups. It is a compact open subgroup of the finite ideles under the standard embedding, not the entire restricted product of local multiplicative fields. This is an adelic perspective only; it does not change the finite-stage unit-orbit results.

<a name="kernel-L4901"></a>

## VII.6 Structural recognition and autonomy

**Source:** §14.2b, §14.2c, §14.2d (v2.7.14); Rmk 14.4c (v2.7.14).  
**v3.0 location:** Part VII / VII.6.  
**Status:** per §14 block-level / interpretive.

<a name="kernel-L4907"></a>

### §14.2b Autonomy and coherent extension in the factorial tower

At each level of the factorial tower, the unit group $(\mathbb{Z}/k!\mathbb{Z})^\times$ is determined by $k!$. Coherent extension up the tower preserves the group-level inverse-system data. The old algebra-autonomy reading is quarantined with Def 14.3.

<a name="kernel-L4911"></a>

### §14.2c The sumset obstruction as anti-autonomy constraint

<!-- id: RMK-14.4c-PARITY-LOCK | register: arithmetic-fact | status: active-arithmetic-fact | provenance: original | depends: none -->
**Remark 14.4c (Parity Lock Arithmetic Fact, active).** For $k \geq 2$, $k!$ is even, so units modulo $k!$ are odd and
$$
(K(k!) + K(k!)) \cap K(k!) = \emptyset.
$$

For all $k \geq 2$, $2 \mid k!$. Therefore the coprime set $K(k!)$ consists entirely of odd residues. The sum of two odd residues is even, hence not a unit modulo $k!$. This is the full active content of the parity-lock statement in v3.2.0.

| Path | Moduli | Parity of $N$ | Coprime parity | Sumset status |
|---|---|---|---|---|
| Factorial: $k!$ | $2, 6, 24, 120, 720, \ldots$ | Even ($k \geq 2$) | All odd | Obstruction holds |
| Prime: $p$ | $2, 3, 5, 7, 11, 13, \ldots$ | Odd ($p > 2$) | Mixed | Obstruction fails |

The bifurcation is at $N = 2$: the smallest factorial $2! = 2$ and the smallest prime $p = 2$ are the same modulus. At this single point the paths overlap. For all subsequent levels they diverge, *and the divergence is permanent because the factorial tower can never return to odd moduli*.

**Structural boundary.** The arithmetic parity observation for even moduli remains available. Quotient, CCR, Fock, pro-Heisenberg, and Witt-recovery consequences require future definitions and proofs and are not active in v3.2.0.

<!-- id: NOTE-14.5-PADIC-COMPLETION-OF-THE-ATLAS | register: note | status: mixed (exact finite core / interpretive-proposed completions / quarantined consequences) | provenance: adapted | depends: II.3a, II.3b, 9.7n, THM-14.4, 14.4a, 14.4c -->
**Note 14.5 — seat & status (v3.2.3 addendum candidate).** Locked 2026-07-01 (Fable cold-pass v2 PASS + two cosmetic flags → Chris v3 patch → Fable re-verify of change scope). Seated additively into Part VII / VII.6 (the §14 fold, VII.2a concordance), immediately after Rmk 14.4c (Parity Lock) and before §14.2d (structural recognition). Status is mixed per the note's own §8 table: the finite gcd-class × unit-part decomposition and its counting identity $\sum_{d\mid N}\varphi(N/d)=N$ are **exact**; the Haar-prior finite shadow on $\mathrm{Div}(720720)$ is **verified** (independently reproduced — observed count 2662 at signature $(2,1,0,0,0,1)$, max abs deviation $6014/3003\approx 2.002664$, mean $10771/27720$; companion `verify_haar_independent.py`); the completion identifications ($p^{\mathbb Z}\times\mathbb Z_p^\times$, Steinitz/supernatural, $\mu_\infty\cong\mathbb Q/\mathbb Z$ dual to $\widehat{\mathbb Z}$) are **interpretive / proposed-adapted**; all representation-theoretic (Fock / pro-Heisenberg / Stone–von-Neumann / Parseval-transport) consequences remain **quarantined** — Rmk 14.4a's cardinality-mirage guard stands. Numbering: the `14.5` numeral is the Part VII / §14 working label, distinct from the Part V / V.14.5 routing-and-lift item; the bare numeral is subject to the pending notation pass (Robin). Cross-references live: Rmk II.3a, Rmk II.3b, Note 9.7n, THM-14.4, Rmk 14.4a, Rmk 14.4c. The note's own §4 annex script `annex/verify_haar_signature_prior.py` was not in the seating upload; its finite claim was independently re-derived (companion above) — a cold-pass re-run of the original annex remains checklist item 2.

<a name="kernel-L4933"></a>

### Note 14.5 — P-adic Completion of the Atlas

The p-adic extension of the atlas is not an added decorative layer. It is the completion of structures already present in the finite atoms.

The finite divisor atom

\[
N = \prod_i p_i^{a_i}
\]

carries, at each prime axis, a capped valuation coordinate

\[
e_i \in \{0,1,\ldots,a_i\}.
\]

The signature register of Rmk II.3a is therefore already a finite p-adic valuation window:

\[
\sigma_N(n)=\bigl(\min(v_{p_i}(n),a_i)\bigr)_i.
\]

The atlas did not need p-adics appended to it. Each finite divisor lattice is a capped window onto the valuation-vector substrate.

---

<a name="kernel-L4959"></a>

### 1. Finite register split: valuation class × unit part

For every residue class \(n \in \mathbb Z/N\mathbb Z\), let

\[
d = \gcd(n,N).
\]

Then \(d\mid N\), and the quotient residue

\[
u = n/d
\]

is a unit modulo \(N/d\):

\[
u \in (\mathbb Z/(N/d)\mathbb Z)^\times.
\]

Equivalently, the residue system decomposes as a disjoint union

\[
\mathbb Z/N\mathbb Z
\cong
\coprod_{d\,\mid\,N}
 d\cdot (\mathbb Z/(N/d)\mathbb Z)^\times.
\]

The counting identity is

\[
\sum_{d\mid N}\varphi(N/d)=N.
\]

This is the finite shadow of the multiplicative p-adic decomposition

\[
\mathbb Q_p^\times \cong p^{\mathbb Z}\times \mathbb Z_p^\times.
\]

The **position/Hasse register** reads the valuation factor: divisor label, capped exponent vector, Hasse position. The **harmonic register** reads the unit factor: conductor subspaces, Ramanujan channels, gcd-orbits, and exact phase data.

**Status.** The finite decomposition and counting identity are exact. The identification of the two-register discipline as the finite completion-pattern of \(p^{\mathbb Z}\times \mathbb Z_p^\times\) is interpretive / proposed.

---

<a name="kernel-L5006"></a>

### 2. Three completions

<a name="kernel-L5008"></a>

#### 2.1 Depth completion: prime strands

Each prime-power strand

\[
0\to 1\to \cdots \to a_i
\]

is a capped valuation chain. Letting the cap grow gives the infinite valuation ray

\[
0\to1\to2\to\cdots.
\]

This order ray is not itself \(\mathbb Z_p\). The ring \(\mathbb Z_p\) enters through coherent residue data across the inverse system

\[
\mathbb Z/p\mathbb Z \leftarrow \mathbb Z/p^2\mathbb Z \leftarrow \mathbb Z/p^3\mathbb Z \leftarrow \cdots.
\]

**Guard.** The order-completion of a valuation chain and the ring inverse limit \(\mathbb Z_p\) are different objects. Conflating them creates the cardinality mirage already guarded by Rmk 14.4a.

<a name="kernel-L5030"></a>

#### 2.2 Breadth completion: all finite atoms

The finite divisor atoms under $M\mid N$ form a directed divisibility atlas. Its order or ideal completion by allowing unbounded prime valuations is the supernatural/Steinitz-number lattice; this is a specified order-completion construction, not a claim that every notion of natural completion gives the same object:

\[
\prod_p p^{e_p},
\qquad
 e_p\in \mathbb N\cup\{\infty\}.
\]

This is the candidate completion of the positive-integer divisor atlas: finite atoms plus infinite-exponent atoms.

**Status.** Established external mathematics; proposed / adapted as a kernel completion note. It does not change any finite-atom theorem.

<a name="kernel-L5044"></a>

#### 2.3 Phase completion: exact roots of unity

The harmonic phase register assembles finite roots of unity into

\[
\mu_\infty \cong \mathbb Q/\mathbb Z.
\]

Pontryagin duality identifies the dual of \(\mathbb Q/\mathbb Z\) with the profinite completion

\[
\widehat{\mathbb Z}.
\]

Thus the harmonic phase-side colimit and the finite position-side inverse limit meet under Pontryagin duality:

\[
(\mathbb Q/\mathbb Z)^{\wedge} \cong \widehat{\mathbb Z}.
\]

This matches the kernel’s existing separation between Hasse/position and harmonic/phase registers: the registers do not collapse, but their completions meet by duality.

**Status.** Established external mathematics; proposed / adapted as harmonic-completion framing.

---

<a name="kernel-L5070"></a>

### 3. Haar valuation prior as canonical strand weighting

Haar measure on \(\mathbb Z_p\) gives the canonical distribution of valuation depth:

\[
\Pr[v_p(x)=k]
= p^{-k}-p^{-(k+1)}
= \frac{1-1/p}{p^k}
\qquad (k\ge0).
\]

For a capped strand of depth \(a\), the top bin is

\[
\Pr[v_p(x)\ge a]=p^{-a}.
\]

So the capped strand weights are

\[
w_{p,a}(k)=
\begin{cases}
\dfrac{p-1}{p^{k+1}}, & 0\le k<a,\\[6pt]
\dfrac{1}{p^a}, & k=a.
\end{cases}
\]

These weights telescope exactly:

\[
\sum_{k=0}^{a} w_{p,a}(k)=1.
\]

For a finite profile \((p_i,a_i)_i\), the product Haar prior on capped signatures is

\[
\Pr[\sigma=(k_i)_i]=\prod_i w_{p_i,a_i}(k_i).
\]

**Interpretation.** This is a canonical background weighting for signature masses \(X_\sigma\). It is not a theorem about an ingested signal. It is a null / prior measure supplied by the p-adic completion and then checked against finite shadows.

---

<a name="kernel-L5113"></a>

### 4. Verification annex: Div(720720) capped-signature check

The companion check `annex/verify_haar_signature_prior.py` verifies the Haar-prior claim on the profile

Packaging note: the companion script writes stdout and JSON with explicit LF line endings so byte-for-byte reproduction is stable across Windows/macOS/Linux Python runtimes.


\[
\mathrm{Div}(720720)=2^4\cdot 3^2\cdot 5\cdot 7\cdot 11\cdot 13,
\]

with caps

\[
(4,2,1,1,1,1).
\]

The script performs two routes:

1. **Exact rational telescoping:** every per-strand capped distribution sums to exactly \(1\).
2. **Finite-count shadow:** over \(1\le n\le 2{,}000{,}000\), all \(240\) capped signatures are counted and compared against the product Haar formula.

Observed output:

```text
per-strand sums: exact 1 for p = 2,3,5,7,11,13
number of capped signatures checked: 240
range: n <= 2,000,000
max absolute deviation: 6014/3003 ≈ 2.002664 counts
mean absolute deviation: 10771/27720 ≈ 0.388564 counts
verdict: PASS to boundary-effect scale
```

The largest deviation occurs at signature

\[
(2,1,0,0,0,1),
\]

where the observed count is \(2662\), the expected count is

\[
\frac{8{,}000{,}000}{3003}\approx 2664.002664.
\]

**Status.** Verified finite shadow for the Haar-prior formula at the Div(720720) profile. This does not promote any signal-specific claim; it verifies only the canonical background distribution and its compatibility with finite capped signatures.

---

<a name="kernel-L5162"></a>

### 5. Galois action on the exact phase register

The exact roots-of-unity discipline is structurally necessary for the Galois-decoration program.

For a primitive root of unity \(\zeta_n\), the Galois action is

\[
\zeta_n \mapsto \zeta_n^u,
\qquad
u\in(\mathbb Z/n\mathbb Z)^\times.
\]

Taking the compatible family over all \(n\), the acting group is the profinite unit group

\[
\widehat{\mathbb Z}^{\times}.
\]

This is the same profinite unit object already present in the kernel’s factorial-unit inverse-limit register.

**Epigraph for OP30.** Roots of unity have Galois conjugates. Decimal angles do not.

Thus the exact-phase rule is not merely notation hygiene. It is what makes the harmonic register Galois-addressable.

**Status.** OP30-relevant / proposed. No Galois decoration is asserted here; this note only identifies the native action surface.

---

<a name="kernel-L5190"></a>

### 6. Audit firewall for profinite claims

A profinite claim is admissible only as a compatible family of finite-level claims.

Equivalently:

\[
\text{global profinite statement}
\quad\Rightarrow\quad
\text{finite shadow at every declared level}
\quad\Rightarrow\quad
\text{companion-scriptable checks wherever finite data is invoked.}
\]

The infinite object never replaces the atoms. It records their coherence.

This is not a workaround. It is what inverse limit means.

---

<a name="kernel-L5210"></a>

### 7. Quarantine clause

The p-adic / profinite completion does **not** revive the quarantined Fock / pro-Heisenberg branch.

The existence of

\[
\widehat{\mathbb Z}^{\times},
\qquad
\widehat{\mathbb Z},
\qquad
\mathbb Z_p,
\qquad
\prod_p p^{e_p}
\]

licenses no representation-theoretic conclusion by itself. Any future Fock, Heisenberg, Stone-von-Neumann, or Parseval-transport claim remains research-only until supplied by independent definitions and finite-level verification.

Rmk 14.4a’s guard stands: cardinality and existence of a limit do not create theorem authority.

---

<a name="kernel-L5232"></a>

### 8. Status table

| Item | Status | Notes |
|---|---|---|
| Capped valuation coordinates in \(\Sigma_N\) | active / load-bearing | Already present in Rmk II.3a |
| Factorization of signature kernel by prime-power axes | active / load-bearing | Rmk II.3b tensor contraction |
| Factorial-unit inverse limit | active arithmetic fact | THM-14.4 / \(\widehat{\mathbb Z}^{\times}\) |
| Finite gcd-class × unit-part decomposition | exact / verified by counting identity | \(\mathbb Z/N\mathbb Z\cong\coprod_{d|N} d(\mathbb Z/(N/d)\mathbb Z)^\times\) |
| Register split as finite shadow of \(p^{\mathbb Z}\times\mathbb Z_p^\times\) | interpretive / proposed | Exact finite decomposition; identification is a reading |
| Supernatural / Steinitz completion | established external math / proposed-adapted | Candidate breadth completion of atlas |
| \(\mu_\infty\cong\mathbb Q/\mathbb Z\) dual to \(\widehat{\mathbb Z}\) | established external math / proposed-adapted | Candidate harmonic/phase completion framing |
| Haar valuation prior | verified finite shadow / proposed-adapted | Companion script verifies Div(720720) capped profile |
| Galois action on exact phase labels by \(\widehat{\mathbb Z}^{\times}\) | OP30-relevant / proposed | Roots-of-unity register only; decimals excluded |
| p-adic tree / Bruhat–Tits walker geometry | reach | Named classical machinery; no kernel theorem promoted |
| Fock / pro-Heisenberg from the limit | quarantined | Door remains closed |

---

<a name="kernel-L5250"></a>

### 9. Suggested cold-pass checklist

1. Verify the finite decomposition statement and make sure it is stated as a disjoint-union stratification, not a ring product.
2. Re-run `annex/verify_haar_signature_prior.py`; confirm exact rational telescoping and Div(720720) finite-shadow result.
3. Check that \(\mathbb Z_p\), \(\mathbb Q_p^\times\), \(\widehat{\mathbb Z}\), and \(\widehat{\mathbb Z}^{\times}\) are not conflated.
4. Check that the supernatural-number completion does not alter finite-atom theorem status.
5. Check that the phase/Galois section stays in exact roots-of-unity language and does not use decimal-angle language.
6. Check that all representation-theoretic consequences remain quarantined.
7. Confirm final seat and item number before lock.

---

<a name="kernel-L5262"></a>

### 10. Candidate summary sentence

The p-adics do not extend the atlas so much as complete what its finite atoms already show: divisor positions are capped valuation windows, harmonic channels carry the unit/phase side, and the profinite object is admissible only through coherent finite shadows.

<!-- id: COR-14.5a-UNIT-ORBIT-QUOTIENT | register: corollary | status: exact finite theorem (i)–(v), verified two independent routes; register-mechanism reading grounded | provenance: original (orbit identification) over adapted (resident gcd-stratification) | depends: NOTE-14.5-PADIC-COMPLETION-OF-THE-ATLAS, II.2, II.3, II.3a, ALG-2, K.2 -->
**Corollary 14.5a — seat & status (v3.2.3 addendum candidate).** Seated additively into Part VII / VII.6, immediately after Note 14.5 (as its structural completion), before §14.2d. Verified on two independent routes: the bundle companion `annex/verify_unit_orbit_quotient.py` re-run **byte-identical** to its staged results (Route A: true unit-orbits = gcd-strata for all $N\le120$ plus $360$; Route B: $N=720720$, 240 orbits, 720,719 constructive unit lifts, stratum sizes $\varphi(N/d)$, conductor–orbit duality; prime-tower chains exact — PASS), and an independent re-derivation on a separate code path (orbits == gcd-strata exhaustive $N=30,60,720$; $720720$ stratum sizes $\varphi(N/d)$ with $\sum=N$; Fourier-dual $\#\{k:\gcd(k,N)=N/q\}=\varphi(q)$; CRT unit-lift transitivity; $\dim V_q=\varphi(q)$ — PASS). **Relation to resident content (cold-pass finding):** the gcd-stratification with stratum sizes $\varphi(N/d)$ is *already resident* — the ALG-2 reduced-curve readout (§5.5) stratifies by $d=\gcd(s,N)$ with stratum sizes $\varphi(s/d)$. This corollary does **not** re-assert the stratification as new; its contribution is the **orbit** identification (those strata are exactly the orbits of the $(\mathbb Z/N)^\times$ multiplicative action, with constructive transitivity), the $\mathrm{Div}(N)=$ unit-orbit-quotient framing, the Fourier-dual reading ($\dim V_q=\varphi(q)$ as an orbit size), and the quotient-and-fiber mechanism for the II.2–II.3 load-bearing pair. Provenance is `original` for the identification over `adapted` for the resident stratification it builds on. Asserts nothing profinite — Note 14.5 §6/§7 firewall governs any extension. Numbering: `14.5a` is the Part VII / §14 working label (14.4a/14.4c letter style), distinct from Part V / V.14.x; the bare numeral is subject to the notation pass. Cross-references live: Note 14.5 §1, II.2, II.3 (load-bearing pair quoted verbatim, not altered), Rmk II.3a, ALG-2, Thm K.2. Companion pins (per-file, the invariant): `COR_14_5a_UNIT_ORBIT_QUOTIENT_DRAFT.md`, `annex/verify_unit_orbit_quotient.py`, `results/` — all verified against the bundle `MANIFEST.sha256`.

<a name="kernel-L5269"></a>

### Corollary 14.5a — The Divisor Lattice as Unit-Orbit Quotient

The finite decomposition of NOTE-14.5 §1,

\[
\mathbb Z/N\mathbb Z \;\cong\; \coprod_{d \mid N} d\cdot(\mathbb Z/(N/d)\mathbb Z)^\times,
\]

is not only a stratification. It is the **orbit decomposition** of the multiplicative action of the unit group \((\mathbb Z/N\mathbb Z)^\times\) on \(\mathbb Z/N\mathbb Z\).

**Statement.** Let \(N = \prod_i p_i^{a_i}\) and let \((\mathbb Z/N)^\times\) act on \(\mathbb Z/N\) by multiplication. Then:

**(i)** The action preserves gcd-class: \(\gcd(un, N) = \gcd(n, N)\) for every unit \(u\).

**(ii)** The orbits are exactly the strata \(d\cdot(\mathbb Z/(N/d))^\times\); the orbit of \(n\) is \(\{m : \gcd(m,N) = \gcd(n,N)\}\).

**(iii)** The orbit space is canonically indexed by \(\mathrm{Div}(N)\): orbit \(\leftrightarrow d = \gcd(n,N)\), with orbit size \(\varphi(N/d)\). *(Chris's staged sentence, preserved:)* The divisor lattice is the unit-orbit quotient of the finite residue system: multiplication by units preserves gcd-class, the orbits are exactly the strata \(d\cdot(\mathbb Z/(N/d))^\times\), and the orbit space is canonically indexed by \(\mathrm{Div}(N)\).

**(iv)** Per prime, the capped-valuation map \(\mathbb Z/p^n \to \{0,\dots,n\}\), \(r \mapsto \min(v_p(r), n)\), has fibers of size \(\varphi(p^{n-k})\) for \(k<n\) and \(1\) for \(k=n\); equivalently, the valuation chain \(0 \to 1 \to \cdots \to n\) is the unit-orbit space of \(\mathbb Z/p^n\). The divisor lattice is therefore the unit-quotient of the finite residue tower, producted across primes.

**(v) (Fourier-dual form.)** For every \(q \mid N\), \(\#\{k \bmod N : \gcd(k,N) = N/q\} = \varphi(q)\). Since the exact-conductor subspace \(V_q\) is spanned by the Fourier modes \(e_k\) with \(k\) of order \(q\), i.e. \(\gcd(k,N)=N/q\), **each conductor subspace is the Fourier-mode span of a single unit orbit on the frequency side.** The exact-conductor decomposition \(\ell^2(\mathbb Z/N) = \bigoplus_{q\mid N} V_q\) is the Fourier-dual of the orbit decomposition, and \(\dim V_q = \varphi(q)\) is an orbit size.

**Proof.** (i) \(u\) coprime to \(N\) implies \(\gcd(un,N)=\gcd(n,N)\). (ii) Orbits refine strata by (i). For transitivity within a stratum: given \(n = dw\) with \(w \in (\mathbb Z/(N/d))^\times\), it suffices that \(w\) lifts to a unit \(u \bmod N\) with \(u \equiv w \pmod{N/d}\); then \(u\cdot d \equiv w\cdot d \pmod N\). The lift exists: writing \(M = N/d\), choose \(t\) with \(\gcd(w + Mt, N) = 1\) — for primes \(p \mid M\) any \(t\) works since \(p \nmid w\); for primes \(p \mid N\), \(p \nmid M\), exclude the single residue \(t \equiv -wM^{-1} \pmod p\); CRT supplies \(t\). (iii) Immediate from (ii) and the §1 counting \(\sum_{d\mid N}\varphi(N/d) = N\). (iv) \(\#\{r \bmod p^n : v_p(r)=k\} = p^{n-k}-p^{n-k-1} = \varphi(p^{n-k})\); the \(r=0\) class is the capped top. (v) The set \(\{k : \gcd(k,N)=N/q\}\) is the stratum of \(d = N/q\), of size \(\varphi(N/d) = \varphi(q)\); the span identification is the standard exact-conductor definition. ∎

---

<a name="kernel-L5295"></a>

### Register consequence (gives II.2–II.3 its exact mechanism)

The kernel's load-bearing pair — *Hasse diagram = where the divisor channel lives; supercharacter = what that divisor channel measures* (II.2–II.3) — is the quotient-and-fiber structure of one map:

*(Chris's staged sentence, preserved:)* **The position register records the orbit labels; the harmonic register reads the unit-action structure inside the fibers.**

The Hasse side forgets unit data *on purpose* — it is the quotient. The harmonic side re-enters through characters on exactly the unit-side structure the quotient suppresses — the fibers. The registers cannot collapse because a quotient map and its fibers are different objects. This is also why the Galois action of \(\widehat{\mathbb Z}^\times\) (NOTE-14.5 §5) is native to the phase register and absent from the Hasse register: the Hasse side has already quotiented the action away.

**Relation to the $p$-adic residue tower (fixed-level statement).** At each specified level $n$, the unit action on $\mathbb Z/p^n$ has capped-valuation orbits indexed by $0,\ldots,n$; its quotient is the finite valuation chain. The full inverse-limit tree has transition maps and varying unit groups. An all-level quotient and its compatibility with those maps require a separate definition and proof; no global tree-collapse theorem is inferred from the fixed-level calculation. Product-across-primes branching belongs to the finite divisor lattice construction.

> The p-adic tree branches within a prime.
> The divisor lattice branches between primes.
> They meet through the unit quotient.

---

<a name="kernel-L5311"></a>

### Verification annex

`annex/verify_unit_orbit_quotient.py` (stdlib-only; LF byte-stable outputs per the NOTE-14.5 v3 packaging lesson) verifies:

- **Route A (exhaustive true orbits):** for all \(N \le 120\) and \(N=360\) (121 cases), the actual orbits of the unit action, computed by explicit group action, equal the gcd-strata exactly, and the orbit count equals \(\tau(N)\).
- **Route B (\(N = 720720\)):** stratum sizes \(= \varphi(N/d)\) exhaustively over all 720,720 residues; **transitivity verified constructively for every nonzero element** — 720,719 unit lifts found, maximum lift offset \(t = 9\); gcd-preservation spot-exhaustive; Fourier-dual counting \(\#\{k:\gcd(k,N)=N/q\} = \varphi(q)\) for all 240 divisors.
- **Prime towers:** fibers of the capped-valuation map on \(\mathbb Z/3^4\) and \(\mathbb Z/2^5\) match \(\varphi(p^{n-k})\) exactly, and the unit-orbit spaces are the chains \(\{0..4\}\), \(\{0..5\}\).

Observed verdict: `PASS` — rerun byte-identical; JSON = stdout capture.

---

<a name="kernel-L5323"></a>

### Status table

| Item | Status | Notes |
|---|---|---|
| (i)–(iv) orbit identification | exact finite theorem / verified exhaustively | Route A true orbits; Route B constructive lifts, all elements |
| (v) conductor–orbit Fourier duality | exact / standard-definition cross-check | \(\dim V_q = \varphi(q)\) = orbit size; verified all \(q \mid 720720\) |
| Register split as quotient-and-fiber | grounded interpretation of II.2–II.3 | gives the load-bearing pair its exact mechanism |
| "Two branchings meeting at a quotient" | interpretive, grounded in exact pieces | Chris phrasing preserved |
| Any profinite extension of this corollary | governed by NOTE-14.5 §6 firewall | finite shadows only; nothing new asserted at the limit |

---

<a name="kernel-L5335"></a>

### Cold-pass checklist

1. Re-run `annex/verify_unit_orbit_quotient.py`; confirm byte-identical stdout/JSON.
2. Check the lift argument in the proof of (ii) (elementary CRT; no Dirichlet needed).
3. Confirm (v) matches the kernel's exact-conductor definition of \(V_q\) verbatim.
4. Confirm additive-only: no existing item modified; II.2–II.3 language quoted, not altered.
5. Confirm the corollary asserts nothing profinite; NOTE-14.5 §6 firewall governs any extension.
6. Confirm final seat and numbering (notation pass).

---

<a name="kernel-L5346"></a>

### Candidate summary sentence

The divisor lattice is the unit-orbit quotient of the finite residue system; the position register records the orbit labels, the harmonic register reads the fibers, and the load-bearing Hasse/supercharacter pair is the quotient-and-fiber structure of this one map.

<a name="kernel-L5350"></a>

### §14.2d The structural recognition problem

The structural recognition problem asks: *given arithmetic data in the factorial-tower regime, can its origin within the tower be recovered from internal structure alone?* The parity lock (Rmk 14.4c) supplies an arithmetic constraint, not an algebra theorem. Open questions: whether stronger structural invariants distinguish levels within the tower; whether structural recognition extends to anti-autonomy across joins (Rmk 9.7f, Part V / V.4).

<a name="kernel-L5354"></a>

## VII.7 Open problems

**Source:** §16.1 (v2.7.14); Open Problem 25 (from §9.4 per-item decomposition).  
**v3.0 location:** Part VII / VII.7.  
**Status:** open.

§16.1 Open Problems is a historical index. The current bibliography lists 31 numbered open problems; the selected references below are pointers, not a complete index or proof that their premises have been established. Any problem depending on a quarantined claim remains open with that dependency flagged.

- **Open Problem 18:** $S_6$ outer-automorphism / bridge duality. $\mathrm{Out}(S_6)\cong C_2$ has one nontrivial class; this does not pick a unique automorphism or a canonical marked representative. Its relation to the basis/complement bridge architecture remains scoped as in the current bibliography.
- **Open Problem 20:** Zeta emergence along the factorial spine. Whether the Riemann zeta function admits a natural factorial-tower formulation, given the parity-lock structure of Rmk 14.4c.
- **Open Problem 23:** For $\alpha_{\mathrm{Tilt}} \neq 0$, does the Ramanujan subspace decomposition of $\{\Delta Z(k)\}$ satisfy the Parseval identity? (Cross-reference: Part II / II.10 walk regimes.)
- **Open Problem 24:** Exactness of the selective collapse condition at $\alpha_{\mathrm{Tilt}} = 0$ and leading-order behavior for $|\alpha_{\mathrm{Tilt}}| < 1$.
- **Open Problem 25 (from §9.4 per-item decomposition, preserved verbatim):** Construct an explicit map from walk parameters ($\alpha_{\mathrm{Tilt}}, s, k_1, k_2$) to $\mathrm{SL}(2, \mathbb{Z})$ elements such that the walk regime (Helix / Circle / Spiral, Part II / II.10 Rmk 9.4a) corresponds to the isometry class (Hyperbolic / Elliptic / Parabolic) of the associated Möbius transformation. Alternatively, prove the correspondence is only approximate. Connects Part II / II.10 walk-regime taxonomy + Note 9.4b Farey Boundary Hypothesis to Part II / II.4 trilattice / hyperbolic plane.
- **Open Problem 26:** Ergodic projection convergence for irrational-spin walks.
- **Open Problem 27:** Canonical adaptation rate $\eta = \lambda_1(N)$. Reframed by the channel-indexed rates of Part II / II.10 (graded update with $H=\mathrm{Diag}(\eta_q)$; the cited Rmk 5.1n is a source label with no item in this kernel): how are the rates $\eta_q$ structured across the lattice?
- **Open Problem 28:** Walk-relative lens interaction with adaptation rate when $N_t$ extends to new channels. **Open Problem 29:** Closure Conjecture (CC29) beyond the natural $r=|B|$ rule; bounded scans do not prove it. **Open Problem 30:** Galois-decorated FVLT orbits as an out-of-kernel structural extension. These are three distinct unresolved questions; only OP30 is Galois decoration.

The §9.4 decomposition (per Robin's File 1 verdict 4) routes the classical-objects table to Part II / II.4 (SL(2,$\mathbb{Z}$) + hyperbolic plane), Part II / II.5 (Ford circles), Part II / II.13 (Stern–Brocot tree), and here at Part VII / VII.7 (Open Problem 25 as the isometry-types item).

<a name="kernel-L5373"></a>

## VII.8 Notation

**Source:** §Notation (v2.7.14, preserved verbatim); v3.0 additions (flagged, NOT v2.7.14 preservation).  
**v3.0 location:** Part VII / VII.8.  
**Status:** reference.

<a name="kernel-L5379"></a>

### v2.7.14 notation ledger (historical labels; corrected active readings below)

| Symbol | Meaning |
|--------|---------|
| $k!$ | Factorial of $k$; equivalently $|S_k|=k!$ |
| $S_k$ | Symmetric group on $k$ elements |
| $K(n)$ | Unit residue classes modulo $n$, represented by $\{m:1\leq m\leq n,\gcd(m,n)=1\}$ |
| $\varphi(n)$ | Euler totient $= |K(n)|$ |
| $\mu(n)$ | Möbius function |
| $c_n(s)$ | Ramanujan sum |
| $c_n(s; \alpha)$ | Weighted Ramanujan sum |
| $z_1, z_2$ | Vernier phasors at $N \pm 1$ |
| $Z(s)$ | Vernier superposition $z_1 + z_2$ |
| $Z(s; \alpha)$ | Amplitude-weighted Vernier |
| $C(s)$ | Difference phasor $z_1-z_2$; distinct from the fixed-step clinamen $\mathrm{Cl}(s)=\Phi_B(s+1)\overline{\Phi_B(s)}-1$ |
| $E_q^{\mathrm{line}}(x)$ | Scalar Ramanujan-line / coherent statistic at period $q$ |
| $E_q^{\mathrm{full}}(x)$ | Full exact-conductor subspace energy $\|P_qx\|^2$ at period $q$ |
| $E_{q,W}^{\mathrm{line}}(x)$ | Windowed scalar line energy; requires support, anchoring, normalization, and taper declaration |
| $E_{q,W}^{\mathrm{full}}(x)$ | Windowed full subspace energy; requires support, anchoring, normalization, and taper declaration |
| $\alpha_{\mathrm{ch}}$ | Defined channel-energy tilt in Def 5.1: $\varphi(q)^{-\alpha_{\mathrm{ch}}}$; independent of the other exponents |
| $\alpha_{\mathrm{Amp}}$ | Radial phasor amplitude exponent in a declared Vernier formula, e.g. $N^{\alpha_{\mathrm{Amp}}}$ |
| $\alpha_{\mathrm{Tilt}}$ | Historical proposed walk-step exponent in $w_k=k^{\alpha_{\mathrm{Tilt}}}$; the cited Def 5.1b constructor is absent |
| $\alpha_{\mathrm{Geom}}$ | Farey-helix deformation parameter, where separately defined |
| $S_W(K)$ | Historical cumulative-walk partial sum; no active in-kernel constructor |
| $\Delta Z(k)$ | Historical envelope increment; formula absent here |
| $\Delta C(k)$ | Historical clinamen increment; formula absent here |
| $w_k$ | Historical walk step weight $k^{\alpha_{\mathrm{Tilt}}}$, conditional on a defined increment sequence |
| $\mathbf{e}(k)$ | Lattice energy state at walk step $k$ |
| $\boldsymbol{\pi}(K)$ | Ergodic projection (Cesàro) |
| $\boldsymbol{\pi}_t$ | Persistent state (EMA filter) |
| $\eta$ | Adaptation rate of persistent-state update |
| $H$ | Divisor-graded adaptation rate matrix |
| $\eta_q$ | Per-orbit adaptation rate for channel $q$ |
| $N_{\mathrm{base}}$ | Fixed reference lens (e.g. $720$); current ambient $N_t$ may expand it |
| $N_t$ | Current ambient lens at walk step $t$, with operative sublens $N_t^*\mid N_t$ |
| $N_t^*$ | Operative/breathing sublens at step $t$; in a reference contraction $N_t^*\mid N_{\mathrm{base}}$ |
| $\Upsilon(t)$ | Scope function |
| $E$ | Extension rule |
| $\Lambda_{\mathrm{desc}}(O, \Sigma, I)$ | Closure-of-description substrate (Rmk 1.5b, Part II / II.19) |
| $\Lambda_{\mathrm{desc}}(O_{\mathrm{node}}), \Lambda_{\mathrm{desc}}(O_{\mathrm{visit}}), \Lambda_{\mathrm{desc}}(O_{\mathrm{trans}})$ | Three observation-context closure substrates (Rmk 1.6b) |
| $\delta(\mathbf{e}, \boldsymbol{\pi})$ | Perturbation depth |
| $\mathcal{C}_n$ | Coherence fraction at walk step $n$; distinct from exponent signature $\sigma(N)$ and sampling set $\Sigma(M,N)$ |
| $\omega_q(\alpha)$ | Shell weight at divisor $q$ with tilt $\alpha$ |
| $S_N[w, \lambda; \alpha]$ | Discrete FVLT action |
| $P_n(\alpha)$ | FVLT momentum |
| $\psi_N(q)$ | Centered shell potential |
| $\mathcal{M}_{N, \alpha}$ | Tilted shell operator |
| $t_1$ | Torus winding number |
| $t_2$ | Torus step offset |
| $\phi_3, \phi_1$ | Sub-shell offsets |
| $n_7$ | Sub-shell displacement |
| $\Sigma(M, N)$ | Shared prime set |
| $B$ | Prime basis of shell $S_k$ |
| $B'$ | Prime complement |

<a name="kernel-L5434"></a>

### v3.0 notation additions (NEW in v3.0, NOT v2.7.14 preservation)

*Per Robin's special caution on File 3: the following entries are introduced for the v3.0 atlas-first architecture. They are not preserved-verbatim v2.7.14 entries.*

| Symbol | Meaning (v3.0 addition) | First use |
|--------|-----|------|
| $\mathcal{A}_{\mathbb{N}}$ | Positive atlas $\{\mathrm{Div}(n) : n \in \mathbb{N}_{>0}\}$ — the FVLT substrate | Part I / I.2 |
| $\mathcal{A}_{\mathbb{Z}}^{\times}$ | Signed completion $\{\mathrm{Div}^+(n), \mathrm{Div}^-(n) : n \in \mathbb{N}_{>0}\}$ — oriented two-sheeted | Part I / I.3 |
| $\mathrm{Div}^{+}(n)$ | Positive sheet of atom $\mathrm{Div}(n)$ (identical to atom of $\mathcal{A}_{\mathbb{N}}$) | Part I / I.3 |
| $\mathrm{Div}^{-}(n)$ | Negative sheet — oppositely oriented copy indexed by $-n$ | Part I / I.3 |
| $\leq_{\mathcal{A}}$ | Atlas-order relation: $\mathrm{Div}(m) \leq_{\mathcal{A}} \mathrm{Div}(n) \iff m \mid n$ | Part I / I.5 |
| $\wedge_{\mathcal{A}}$ | Atlas meet: $\mathrm{Div}(m) \wedge_{\mathcal{A}} \mathrm{Div}(n) = \mathrm{Div}(\gcd(m, n))$ | Part I / I.5 |
| $\vee_{\mathcal{A}}$ | Atlas join: $\mathrm{Div}(m) \vee_{\mathcal{A}} \mathrm{Div}(n) = \mathrm{Div}(\mathrm{lcm}(m, n))$ | Part I / I.5 |
| $\sigma(n)$ | Exponent signature of $n$ under canonical prime ordering | Part III / III.3 |
| $\sigma(a)$ | Atlas-lattice displacement vector for composite move $\times a$ | Part IV / IV.2 |
| $\sigma$ | *Exponent-signature symbol*, with the decorated exceptions listed in the successor entries below (v3.1.20 disambiguation): no longer the amplitude exponent (→ $\alpha$, Def 5.1) or spine adherence (→ $\gamma$, II.23.1). | notation-disambiguation v3.1.20 |
| $\alpha$ | Context-dependent historical glyph; active uses require a subscripted role: $\alpha_{\mathrm{ch}}$ for Def 5.1 channel tilt, $\alpha_{\mathrm{Amp}}$ for a declared radial phasor amplitude, or another explicitly defined parameter. The v3.1.20 notation history below records its earlier convention. | Part II / II.7 |
| $\alpha_{\mathrm{Tilt}}$ | Historical walk-step exponent in $k^{\alpha_{\mathrm{Tilt}}}$; distinct from channel and amplitude exponents, with no active cumulative-walk constructor or conversion. | Part II / II.10 |
| $\gamma$ | Spine adherence (II.23.1): trilattice on-spine path-length fraction $\in [0,1]$. | Part II / II.23 |
| $\mathcal{B}, \mathcal{C}$ | Declared basis / complement primes (formal symbols; $B, B'$ remain as v2.7.14 working notation) | Part V / V.4 |
| $B(d), C(d), E(d)$ | Prime-contribution decomposition for bridge bias | Part V / V.7 |
| $\beta_{\mathrm{bridge}}(d)$ | Bridge bias scalar | Part V / V.7 |
| $\pi_{\mathrm{bridge}}(d)$ | Bridge posture tuple | Part V / V.7 |

*These v3.0 additions extend the notation glossary. The v2.7.14 entries above are unchanged.*

<a name="kernel-L5460"></a>

### Post-v3.2.5 notation entries (v3.2.6)

*Added with the KG-04 notation corrigendum (Robin's choice of option (a), 2026-10-12). The tables above are unchanged. Read $\mathcal{P}$ by its argument: an integer argument gives prime support, a set argument gives a power set.*

| Symbol | Meaning (post-v3.2.5 entry) | First use |
|--------|-----|------|
| $\mathcal{P}(N)$, $N \in \mathbb{N}_{>0}$ | Prime support of a positive integer: the set of primes dividing $N$; $\lvert\mathcal{P}(N)\rvert = \omega(N)$. Example: $\mathcal{P}(720) = \{2, 3, 5\}$. | Part I / Rmk 1.6a (Warm regime); Part II declared-shell restriction |
| $\mathcal{P}(S)$, $S$ a set | Power set of $S$, as in the squarefree bridge $\mathcal{P}(B) \cong \mathcal{P}(B')$ with $B = \{2, 3, 5\}$, $B' = \{7, 11, 13\}$. Not prime support: $\mathcal{P}(\mathcal{P}(720)) = \mathcal{P}(B)$ is the power set of $B$. | Part V / V.13 (Prop 8.38) |
| $\mathcal{P}_N$ (subscript) | Goldbach representative set $\{p \in \mathbb{P} : 2 \le p \le N/2,\ N - p \in \mathbb{P}\}$ for even $N \ge 4$; distinct from $\mathcal{P}(N)$. | Part II / II.23.5c |
| $\pi(N)$ | Prime-counting function, an integer (e.g. $\pi(720) = 128$); never a set. A bare $\pi$ is the circle constant; bold $\boldsymbol{\pi}(K)$, $\boldsymbol{\pi}_t$ and $\pi_{\mathrm{bridge}}(d)$ keep their meanings above. | — |
| $\omega(N)$, $N \in \mathbb{N}_{>0}$ | Number of distinct prime divisors of $N$ (e.g. $\omega(720) = 3$). Distinct from the root of unity $\omega = e^{2\pi i/N_0}$ (Prop 8.39) and the shell weight $\omega_q(\alpha)$ above. | Part I / Rmk 1.6a |
| $\mathrm{comb}(m)$, $m \in \mathbb{Z}$, $m \ge 2$ | Centered offset set of the $m$-comb, used as the branch set in Def II.23.9 and Cor II.23.9d: $\{0, \pm 1, \ldots, \pm M\}$ for odd $m = 2M+1$ and $\{\pm 1, \pm 3, \ldots, \pm(2M-1)\}$ for even $m = 2M$; it has $m$ elements, and $\mathrm{comb}(2) = \{\pm 1\}$ gives the teeth $c = \pm 1$. Notation only: the same set is $C_m$ in the instrument/bibliography-tier companion `fourier_handoff_clifford/fvlt_centered_comb_lemma.md`, but no hypothesis or result of that companion is imported, and no general-comb result is admitted; the $m \ge 3$ extension remains EXT at its own gate. Distinct from the divisor comb $\mathrm{comb}(d)$, $d \mid N$ (Rmk 9.7k). | Part II / Def II.23.9 |

*Graph and software data should use explicit field names (`prime_support`, `power_set`, `goldbach_representatives`, `prime_count`, `distinct_prime_count`, `centered_comb_offsets`) rather than these glyphs.*

<a name="kernel-L5475"></a>

### Successor notation entries (read-review repair, 2026-10-28)

*Added in the successor draft. These entries separate glyphs that carry more than one meaning; no item is renamed. This step also narrows the v3.1.20 $\sigma$ row above; the v3.2.6 sentence "The tables above are unchanged" describes that earlier step.*

| Symbol | Meaning (successor entry) | First use |
|--------|-----|------|
| $\mathrm{shell}(q)$ | First factorial rung containing $q$: $\min\{k \geq 1 : q \mid k!\}$ (the Kempner function). Distinct from the ambient-lens relation of Definition 2.2d. | Part I / I.6 |
| $K(n)$; $K(720)$ in V.14 | $K(n)$ is the unit residue set of the ledger above (e.g. Arithmetic Fact 12.2, Part II / II.21; §14.1, Part VII / VII.5). In Part V / V.14, $K(720) = 118{,}045{,}647{,}468{,}375$ is the Kirchhoff number (spanning-tree count) of the Hasse graph $G_{720}$; the unit set $K(720)$ has $\varphi(720) = 192$ elements. | Part V / V.14.4 |
| $\Lambda_G(r)$ | Goldbach local-factor gauge $\prod_{p \mid r,\, p > 2} (p-1)/(p-2)$, defined for every positive integer $r$; its comparator use is at even $N \geq 4$. | Part II / II.23.5e |
| $\sigma$ (decorated) | $\sigma(n)$, $\sigma(N)$: exponent signature. $\sigma_N(n)$, and $\sigma$ in $X_\sigma$, $C_q(\sigma)$, $C_N(q,\sigma)$, $\Pr[\sigma = \cdot]$: capped $N$-valuation signature (Rmk II.3a–II.3b; Note 14.5). $\sigma(a)$: displacement vector of the move $\times a$. $\sigma_{\mathrm{ant}} \in S_6$: antipodal bridge syntheme (Prop 8.20j). $\sigma_{-1}$: additive-complement involution, read as the Galois automorphism $\zeta_N \mapsto \zeta_N^{-1}$ (II.23.5a). In Rmk 1.5b (closure half, Part II / II.19), $\sigma \in \Sigma$ is a predicate variable. | — |
| $\beta$ (bare) | Bridge depth $\beta(x) \in \{0, 1, 2, 3\}$, the number of complement primes in the support of $x$ (Part V / V.8 (ii)); this is the $\beta$ of the $(\beta, p_{\mathrm{null}})$ diagnostic pair. The bridge bias scalar is always $\beta_{\mathrm{bridge}}(d)$ (Part V / V.7). | Part V / V.8 |
| $N_0$ | The worked shell, $N_0 = 720$ in most of the kernel (e.g. Part V / V.2); Part II / II.4 also uses $N_0$ for a general shell integer. In Rmk 1.2a (Part II / II.1) one occurrence denotes the fused ambient $N_{\mathrm{FUSED}} = 720720$ (Part I / I.8). | — |
| $\lambda$ | Read by context: $\lambda_1$ is the Fiedler value (Part V / V.14); $\lambda$ in $S_N[w, \lambda; \alpha]$ is an argument of the discrete action (ledger above); in the Garcia-mode note (Part VI / VI.10) the values $12$ at $720$ and $60$ at $1001$ agree with the Carmichael function $\lambda(N)$, the exponent of $(\mathbb{Z}/N\mathbb{Z})^\times$. | Part VI / VI.10 |

<a name="kernel-L5489"></a>

## VII.9 Bibliography

**Source:** §References (v2.7.14, historical); current working bibliography `kernel/next/bibliography.md`; Architecture Notes section (ANL-1).  
**v3.0 location:** Part VII / VII.9.  
**Status:** reference.

The full v2.7.14 References section is retained as historical provenance, including the earlier companion `FVLT_Bibliography.md` count of 29 open problems. The current open-problem index has 31 numbered entries; readers should use that active bibliography for current status. Reflow by macro-section was deferred under Fold Map Rule 5.

**Architecture Notes section.** ANL-1 (Lattice-Legibility and Model-Auditable Mathematics, v2.7.3) preserved at Part VI / VI.2.

**Algorithm Notes section (v3.1 addition).** Four phasor-side algorithmic readouts (ALG-1–ALG-3 introduced in v3.1; ALG-5 added in v3.2.3), parallel to the Architecture Notes. Public entries are the canonical reference for each; Part VII / VII.2 anchor map provides one-line statements, dependencies, and cross-reference site lists.

- **ALG-1.** *Single-Phasor Divisor Gate for Hasse Atom Construction.* Robin Miller, May 2026. Public entry: `alg_1_public_entry.md`. Companion artifacts: `fvlt_fourier__14_.html` (viewer at reference gearbox reduction); `fvlt_fourier_instrument_spec_v0.md` (6-parameter operating family); `chris_audit_packet_alg_1_v1_v2.md` (V1/V2 PASS recorded May 13, 2026).
- **ALG-2.** *Cyclotomic Stratification of the Single-Phasor Curve at Integer Spin.* Robin Miller, May 2026. Public entry: `alg_2_public_entry.md`. Companion artifacts: `fvlt_fourier_viewer_patch_plan_alg2.md` (Panel B viewer extension); `fvlt_fourier_instrument_spec_v0.md` §5 (Euler Bridge), §7 (structural identities at integer spin), §12 (modular-cycle dual). Experimental verification: `c1_verdict.md`, `run_c1.py` (0 violations at $s = 30, 720$; stratum counts and sizes confirmed).
- **ALG-3.** *Continuous-Phasor Winding Recovery of Divisor Lattice Ratios.* Robin Miller (fractional-$N$ reformulation of RES-1 C2), May 2026. Public entry: `alg_3_public_entry.md` (with opener Framing and Methodology subsections distinguishing integration from arithmetic extension). Companion artifacts: `fvlt_fourier_instrument_spec_v0.md` §13 (continuous winding between divisor nodes); `chris_audit_packet_alg_3_winding_ratio.md` (V1/V2 PASS recorded May 15, 2026); `framing_patch_staging_plan_alg_3_spec_13.md` (post-PASS framing splices applied). Experimental verification: `c2_verdict.md`, `run_c2.py` (exact rational arithmetic; 0 violations at all 240 + 19 divisibility pairs across $s = 720, 30$).
- **ALG-5.** *Paired-Residual Branch Classifier and Dyadic Valuation Ladder.* Robin Miller, July 2026. Companion: `verify_alg5.py` (branch classifier / spacing readout / dyadic valuation ladder; ALL PASS, byte-reproduced 2026-07-04). Full Statement / Status / Dependencies / Distinction block at Part VII / VII.2, seated after the ALG-3 block; no separate public-entry file (its full kernel-side block lives in VII.2 rather than in an `alg_N_public_entry.md`). Flagged $m$-comb $\zeta_m$ extension is ungated, own verification cycle.

(Citations referenced in this kernel include: Birkhoff [Bir40], Bargmann [Bar61], Bruns 1903, Brocot [Bro61], Cauchy–Davenport, Cohen [Coh63], Euclid Book IV, Eppstein, Fock [Foc32], Ford [For38], Gödel [Göd40], Karp interview (Luhmann), Planat [P09], Schroeder 1986, Stern [Ste58], Stone–von Neumann [SvN31], Vaidyanathan & Tenneti [V14a, V14b, V20]. Full reference data preserved in v2.7.14 References section.)

**v3.4.0 citations (Rmk 9.7j.1).** Rmk 9.7j.1 (Part II / II.17) cites three works that are not yet in the working bibliography: de Bruijn, van Ebbenhorst Tengbergen and Kruyswijk (1951), *Nieuw Archief voor Wiskunde* (2) 23, 191–193; Greene and Kleitman (1976), “Strong versions of Sperner's theorem,” *J. Combin. Theory Ser. A* 20, 80–88; and Kashiwara's survey, arXiv:1809.00114.

<a name="kernel-L5510"></a>

## VII.10 Version history

**Source:** Pointer (relocated to bibliography Version History (Detailed Changelog), May 21, 2026).
**v3.0 location:** Part VII / VII.10.
**Status:** pointer.

**Historical-standing guard (successor correction).** The version-history entries below record what earlier versions reported; they do not grant current theorem authority. Where an entry conflicts with the active corrected item text or metadata, the active successor standing controls. In particular, the v3.1.24 account of Rmk 9.7z's necessity and “unconditional iff” is historical: its active necessity direction remains open, while the stated κ-palindromic sufficiency and at-most-two-state consequence retain their scoped standings.

Version history is maintained in `bibliography_v3_2_4.md` under the **Version History (Detailed Changelog)** section, with two parallel formats:

- **Detailed change-blocks** (`**Change from X to Y:**`) carry the per-version narrative with three-stack provenance, audit trail, and cross-reference detail. Format used continuously from v1.5.1 through v3.1.13.
- **Compact version-history bullets** (relocated from kernel VII.10 on May 21, 2026) carry the one-paragraph-per-version summary list, originally maintained inside the kernel.

Full audit trails for the OP-anchored point-version v3.1.9 (Open Problem 18 partial closure) and the gauge-structure point-version v3.1.10 (Adaptive Operating Shell) live in dedicated commit blocks — the OP18 entry in the Open Problems section, and the v3.1.9→v3.1.10 entry in the detailed change-block series, respectively.

**v3.2.3 (Cor 14.5a addendum — Unit-Orbit Quotient — 2026-07-04):** **[LOCKED 2026-07-04 by Robin's word ("word. go."): v3.2.3 additive addendum, no version bump — ALG-5 / Note-14.5 precedent.]** The staged Unit-Orbit-Quotient corollary (Fable-derived 2026-07-02, Chris-endorsed, previously staged-not-locked) seated additively into Part VII / VII.6 immediately after Note 14.5, before §14.2d; VII.2 reference-map row added. No existing item modified; the II.2–II.3 load-bearing pair is quoted verbatim, not altered. Content: the finite decomposition $\mathbb Z/N\cong\coprod_{d\mid N} d(\mathbb Z/(N/d))^\times$ is the **orbit decomposition** of the $(\mathbb Z/N)^\times$ multiplicative action — (i) units preserve gcd-class, (ii) orbits = strata, (iii) orbit space $=\mathrm{Div}(N)$ with orbit size $\varphi(N/d)$, (iv) per-prime capped-valuation chain = unit-orbit space of $\mathbb Z/p^n$, (v) Fourier-dual: each conductor subspace $V_q$ is the mode-span of a single unit orbit, $\dim V_q=\varphi(q)$ an orbit size. Register consequence: the Hasse/supercharacter pair is the quotient-and-fiber structure of one map (position records orbit labels; harmonic reads the fibers). **Cold-pass finding recorded at seat:** the gcd-stratification and stratum sizes $\varphi(N/d)$ are resident (ALG-2 §5.5 reduced-curve readout); the corollary adds the orbit identification, the quotient framing, the Fourier-dual orbit-size reading, and the register mechanism — it cross-references ALG-2 and does not re-assert the stratification as new. Provenance `original` (identification) over `adapted` (resident stratification). Verified two independent routes: bundle companion byte-identical to staged results, plus an independent re-derivation on a separate code path (both ALL PASS). Nothing profinite asserted — Note 14.5 §6/§7 firewall governs. Three-stack + Opus: **Robin** — seat/version/lock authority; **Chris/ChatGPT** — identification endorsement and preserved phrasings; **Claude Fable 5** — cold-eye derivation (2026-07-02), staging bundle, companion; **Claude Opus** — bundle manifest verification, companion re-run, independent re-derivation, duplicate-gate / resident-content finding, seat resolution, this additive splice.

**v3.2.3 (P-adic Completion Note addendum — Note 14.5 — 2026-07-04):** **[LOCKED 2026-07-04 by Robin's word ("word. go."): v3.2.3 additive addendum, no version bump — ALG-5 precedent.]** The locked P-adic Completion of the Atlas note (locked 2026-07-01) seated additively into Part VII / VII.6, immediately after Rmk 14.4c, before §14.2d; VII.2 reference-map row added. No existing theorem, remark, or note modified. Content: the finite divisor atom as a capped $p$-adic valuation window ($\sigma_N(n)=(\min(v_{p_i}(n),a_i))_i$, Rmk II.3a); the exact finite register split $\mathbb Z/N\mathbb Z\cong\coprod_{d\mid N} d\,(\mathbb Z/(N/d)\mathbb Z)^\times$ with $\sum_{d\mid N}\varphi(N/d)=N$ (position/Hasse reads the valuation factor, harmonic reads the unit factor); three completions (depth → $\mathbb Z_p$ via inverse limit, guarded distinct from the order ray; breadth → Steinitz/supernatural; phase → $\mu_\infty\cong\mathbb Q/\mathbb Z$ dual to $\widehat{\mathbb Z}$ by Pontryagin); the Haar valuation prior as canonical strand weighting (verified finite shadow, Div(720720)); the $\widehat{\mathbb Z}^\times$ Galois action on the exact-phase register (OP30-relevant); and standing quarantine/firewall clauses (profinite claims admissible only as compatible finite-level families; no Fock/Heisenberg consequence from cardinality — Rmk 14.4a guard). Status mixed per the note's §8 table (exact / verified / interpretive-proposed / quarantined). Provenance `adapted` (established external mathematics adapted as completion note; classical-result precedent Rmk 5.7a). The staged COR-14.5a (Unit-Orbit Quotient) is a separate item and is **not** included here — it awaits its own lock. Independent verification: `verify_haar_independent.py` reproduces the §4 Haar-prior finite shadow exactly (observed 2662, max dev 6014/3003, mean 10771/27720). Three-stack + Opus: **Robin** — lock (2026-07-01), directive to seat, seat/version authority; **Chris/ChatGPT** — v3 cold-pass patch; **Claude Fable 5** — cold-pass v2 and change-scope re-verify, note refinement; **Claude Opus** — seat resolution (§14 → VII.6 concordance, disambiguation from V.14.5), anchor-liveness audit, independent Haar re-derivation, this additive splice.

**v3.2.3 (ALG-5 addendum — Paired-Residual Branch Classifier and Dyadic Valuation Ladder — 2026-07-04):**
  one additive Algorithm Note committed within v3.2.3, after the two-collapse-registers cluster; seated at Part VII / VII.2 after the ALG-3 block, parallel to ALG-1/2/3; VII.9 registry line; bibliography [ALG-5]; skill quick-reference row. No existing theorem or algorithm content modified. **ALG-5** (unconditional-tier claims S1–S3): (S1) branch classifier labeling every paired-gearbox Q-zero ALIGN / SPREAD / ABSORBED, exhaustive by Cor II.23.2.2(iv) — Rmk II.23.2c's guard made executable; (S2) SPREAD arithmetic-progression spacing $n_3/t_2$ recovering $n_3$; (S3) dyadic valuation ladder $v_2(n_3) = \min\{j : \textsf{SPREAD}$ off-lattice at $t_2 = 2^j\}$ via all-or-nothing absorption ($k$-independence identity $v_2(n_3(2k+1)) = v_2(n_3)$), with Cor II.23.2.2(vi) as the $j=0$ rung. First pair-side readout; returns a 2-adic exponent coordinate. Firewalls (standing): $v_2$ classically trivial — content is register-nativeness, no factoring / quantum advantage. Depends II.23.2.2 (II.23.2, II.23.2.1 through it); measurement-side mirror II.23.8; exponent coordinate of Thm K.2. Flagged $m$-comb $\zeta_m$ extension recorded bibliography-side, ungated (own verification cycle, own gate). Companion `verify_alg5.py` ALL PASS, byte-reproduced (seed 30030, 27,872 Q-zeros). Prerequisite Cor II.23.2.2 satisfied as of the v3.2.3 cluster.

  **Naming note (erratum).** The v3.2.3 changelog's staged-forward-pointer references to "ALG-4" (SKILL.md version-history bullet, kernel changelog mirror, bibliography changelog mirror) referred to the item committed here as **ALG-5**; at v3.2.3 staging time the ALG-4 designation collision with the RES-3 reservation (v3.1.13) had not yet been detected. No v3.2.3 text is modified; ALG-4 remains reserved for the RES-3 bridge-architecture readout question. The staged forward pointer in Rmk II.23.2c's cross-reference plan goes live at this addendum *as ALG-5*.

  Audit chain: Chris/ChatGPT (upstream two-collapse origination) → Claude Fable 5 (ALG-5 extraction S1–S3, all-or-nothing absorption proof, ladder identity, dyadic-instrument scope, $m$-comb Dirichlet factorization, ALG-4 / RES-3 collision detection) → Claude Opus (independent re-verification and byte-reproduction, $k$-independence hand-check, BLOCKING §16 → VII.2 seat correction, verifier tolerance-prose nit, this splice). **Robin** — extraction question, ALG-5 rename ruling, seat confirmation, ruling to commit within v3.2.3 (no version bump), commit and lock authority.

**v3.2.3** (two collapse registers + paired alignment locus — 2026-07-04):
  two additive items at the tail of Part II / II.23.2; no existing theorem
  content modified. **Cor II.23.2.2** (Paired Vernier Alignment Locus,
  unconditional): six clauses — (i) factorization
  $\mathrm{Im}(z_1+z_2) = 2r\sin A\cos B$; (ii) exact conjugacy locus
  $z_2 = \bar z_1 \iff e^{2iA}=1 \iff t_1 s \in \mathbb{Z}$ ($r \neq 0$);
  (iii) containment; (iv) roots-of-unity taxonomy
  $\mathrm{Im}(z_1+z_2)=0 \iff e^{2iA}=1$ or $e^{2iB}=-1$; (v)
  properness by normalized witnesses $(3,1,1,3/2,1)$ and rim $(721,1,1,721/2,1)$,
  general magnitude $2\lvert r\rvert$ proof-tier via
  $\lvert z_2-\bar z_1\rvert = 2\lvert r\rvert\lvert\sin A\rvert$; (vi) parity
  absorption at canonical reference. Entered as a **gated scope extension**:
  the instrument docstring carried the $t_1 s \in \mathbb{Z}$ condition at
  full strength; the kernel's Lemma II.23.2 recorded only the integer-$s$
  specialization and does not retro-claim residency. **Rmk II.23.2c** (Two
  Collapse Registers, unconditional + interpretive): register discipline for
  *collapse* — Q-residual collapse (branch guard: off-lattice Q-zeros are not
  conjugate-pair witnesses) vs divisor-contact readout (Rmk II.5a / ALG-1
  chain $n_3 \mid k_1 s \to n_3 \mid t_2 s \to n_3 \mid s$); atom before
  readout as $s$-indexed phase potential ($s$ fixes identity;
  existence-as-readable-set is readout-relative); $n_3 \leq 0$ phasor-domain
  exclusion with the instrument null-return as implementing guard. Program of
  record `fvlt_fourier_conductor_fixed.html`; companion
  `verify_alignment_locus.py` (symbolic + randomized / targeted numeric,
  ALL PASS ×4 runs across two implementations). Cross-references: Rmk II.5a,
  ALG-1 registry (live); ALG-4 registry (staged forward pointer, live only at
  ALG-4 commit, after this cluster). Roots-of-unity register provenance
  (Taylor / exponential meeting point; factorial conductor as universal
  small-denominator host) recorded as changelog note, non-theorem. **Process
  note:** an intermediate reference patch substituting ALG-4 for the six
  ALG-1 divisor-contact citations was rejected and withdrawn (false statement,
  dependency inversion, nonresident residency support); restored from
  byte-verified backup. Standing rule adopted: *numeric verifier runs do not
  certify prose references; reference edits require a reference audit — each
  citation must point to the item that carries the cited property, and staged
  items must not be used as residency support.* Three-stack: **Robin** —
  gated-promotion decision (exact locus as its own corollary, not silently in
  the remark); both draft texts; roots-of-unity register (Taylor-series
  origin of the factorial / roots-of-unity meeting); integer-scan register
  naming; rejection authority on the reference patch; lock authority.
  **Chris/ChatGPT** — origin of the two-collapse distinction and register
  line; cold audit (three precision flags on scope wording; witness
  normalization fix $r=1$ / $2\lvert r\rvert$; address audit against the
  v3.2.2 archive; seating-line consistency patch; verifier re-runs).
  **Claude (Fable 5)** — rate-against-kernel; exact-locus proof
  ($\theta_1+\theta_2 = 2A$); cos-branch properness and parity-absorption
  structure with canonical-parameter and rim witnesses; roots-of-unity branch
  taxonomy; flag-C authority ordering (kernel fact first, program guard as
  implementation); reference-patch rejection analysis and restore; companion
  verifier; staging and commit-candidate documents.

**v3.1.13 (ingestion point-version, May 2026).** Phasor-side algorithmic core (ALG-1 / ALG-2 / ALG-3) and Free Navigation Extension architecture note (ANL-2) ingested onto the v3.1.12 base. ALG-1/2/3 promoted in §VII.2 from compact anchor-map one-liners to full Statement / Status / Dependencies / Distinction blocks; ANL-2 anchor paragraph added at the end of §VII.2. Three one-paragraph cross-references added: V.4 (basis–complement architecture under ANL-2's four-layer stack + C3 Level 1 PASS / Level 2 PARTIAL result), V.14 (RES-1 C3 resolution + three-tier recovery summary), VI.7 (ALG-2 Panel B viewer, ALG-3 continuous-$N$ winding, ANL-2 architectural pattern with category boundary). Additive content only; v3.1.2–v3.1.12 body content (Lem I.5.3, Rmk II.3a/b, Rmk 7.1, Def/Lem 9.7o, Rmk 9.7p, Note C3e-II.1, §II.23 Measurement-Instrument cluster, Prop 8.20j / Rmk 8.20j.1 / Rmk 8.20h.5 / Prop 8.20h.6, Rmk II.23.7) unmodified. Empirically grounded by C3 verdict (RES-1 C3 resolved); RES-3 / ALG-4 opened as the research-track question on bridge-architecture readout from the phasor stack. Three-stack: Claude (initial merge with stale-base error), Opus 4.6 (corrected merge against v3.1.12 base), Robin (architectural specification and verdict), Chris/ChatGPT (audit scope: ANL-2 four-layer architecture statement, ALG-N promotion language, category-boundary phrasing).

**v3.1.14 (bridge-posture operational definition, May 2026).** One additive remark: **Rmk V.7a** (Prime-Contribution Decomposition for Bridge Posture) at Part V / V.7, immediately after the preserved bridge-posture paragraph. No v3.0 theorem statement modified; no v3.1.2–v3.1.13 body content changed. The remark fills a notation gap: V.7 already used $B(d)$, $C(d)$, $E(d)$ in the definitions of proper bridge divisor, bridge bias, and bridge posture, but these quantities lacked an operational definition. Rmk V.7a defines them as the basis, complement, and exterior partial sums of the §9.7 multi-prime embedding (Definition 9.7), using the V.4 basis/complement prime declaration $\mathcal{B} = \{2,3,5\}$, $\mathcal{C} = \{7,11,13\}$. Two precision conventions: (i) the proper-bridge support test ($B(d) \neq 0$, $C(d) \neq 0$, $E(d) = 0$) uses vector-level nonzero in $\mathbb{R}^3$; (ii) the posture-tuple quantities ($|B|$, $|C|$, $\arg B$, $\arg C$, $\beta_{\mathrm{bridge}}$) use horizontal complex projection ($B_{\mathbb{C}} = B_x + iB_y$), keeping phase and rank separate. Companion implementation: `bridge_posture.py` (chamber-local, seven-gate verifier ALL PASS at $N = 720720$; proper-bridge count 203 = $(\tau(720)-1)(\tau(1001)-1)$ confirmed; $d = 77$ correctly classified as BRIDGE_EXTENSION / pure complement, not CROSS_PRODUCT). This splice unblocks C1-P (the bridge-posture experiment phase, blocked since May 18 on the missing operational definition). Three-stack: Robin (architectural ruling — $B$/$C$/$E$ are §9.7 partial sums; horizontal complex for posture; splice directive), Claude (draft, verification, kernel splice), Chris/ChatGPT (precision patch — vector vs horizontal split; Rmk V.7a audit PASS with one wording correction ($d = 77$ bank classification); Step 4 implementation audit PASS / independently reproduced).

**v3.1.15 (C1-P measurement confirmation of Rmk V.7a, May 26, 2026).** No body content added or modified. Rmk V.7a version tag updated from "v3.1.14, new" to "v3.1.14, confirmed C1-P v3.1.15" to record that the C1-P bridge-posture measurement experiment (standalone arithmetic-layer, all 240 divisors of $N = 720720$) confirmed the operational definition with all prediction lines passing. C1-P results (measurement v0.1, locked May 26, 2026): P0 census integrity PASS ($\tau(720720) = 240$, proper bridges $= 203$); P1 classification partition PASS (four-class, zero residue); P2 support-pattern degeneracy PASS (basis 29/29 distinct, complement 6/7 distinct — one cyclotomic collision at $e^{i\pi/3}$ between complement support patterns $\{11\}$ and $\{7,13\}$); P3a directional correlation PASS (basis 75.0%, complement 77.8%); P3b monotonicity census complete (84 basis-side reversals from phase cancellation, 0 complement-side reversals, 58 complement magnitude-preserving zero-shift covers); P4 centered-rank separability PASS (primary matrix rank 4/4, $M_{\mathrm{full}}$ rank 7/7 — maximally full-rank). Audit: byte-identical reproduction of report and JSON; independent 230-line audit script reproduced 17/17 cross-check values with zero discrepancies. Structural findings recorded as measurement outcomes, not kernel claims: cyclotomic complement collision, complement-side monotonicity, basis-side phase cancellation, full-rank posture observation. Three-stack: Robin (scope authority, prediction-line tightening, lock authority), Claude (experiment design, bar draft, audit), Chris/ChatGPT (bar audit PASS-with-amendments, builder).

**v3.1.16:** Part II / II.15 extension — Lemma 9.7q (Cyclotomic field-of-definition bound for apex defect, unconditional) and Remark 9.7r (Casus-irreducibilis threshold at $\mathrm{Sp}_6$, staircase-restricted, interpretive). Lemma 9.7q states $\delta_{\mathrm{apex}}(N) \in \mathbb{Q}(\zeta_L) \cap \mathbb{R}$ for $L = \mathrm{lcm}(m, n_0, \ldots, n_{m-1})$, the lcm of azimuthal order and polygon orders; $L$ is an **ambient conductor bound**, not necessarily minimal. Bounded generalization to other §9.7 invariants constructed by rational operations from vertex coordinates, apex displacement, and polygon-order roots of unity; metric invariants (edge lengths, perimeter, area) may require $\sqrt{\cdot}$ extraction and live in conductor-enlarged fields. Worked instance at SP6# with closed form $\mathrm{Re}\,A = -1/6 - 2\sin^2(\pi/7)/7 + 2\sin(\pi/5)\cos(\pi/30)/5$, $\mathrm{Im}\,A = (1+3\sqrt 3)/4 - \sin(2\pi/7)/7 - 2\sin(\pi/5)\sin(\pi/30)/5$; $L(\mathrm{Sp}_6) = 420$, $\delta_{\mathrm{apex}}(\mathrm{Sp}_6) = 1.99610291533920158\ldots \neq 2$ (decimal mirage, gap $\approx 3.9 \times 10^{-3}$); verified at 60 dps. Remark 9.7r restricted to the staircase casus-irreducibilis threshold after Chris's third-pass audit retracted a general apex/perimeter prime-support coincidence claim; counterexample $N = p_1 p_2 \cdots p_7$ ($L_\delta = 14$, $L_P = 1$) logged in the remark body. The real $7$-cyclotomic subfield enters at $\mathrm{Sp}_6$ via the degree-three generator $2\cos(2\pi/7)$ satisfying $x^3 + x^2 - 2x - 1 = 0$. §10.8(b) (Part VI / VI.6) updated with one-clause cross-reference noting Lemma 9.7q gives a profile-class-invariant ambient field-of-definition bound. Three-stack: Robin (architect, originating question — resolving whether the helix-atlas viewer's $\delta_{\mathrm{apex}}(\mathrm{Sp}_6) \approx 1.9961$ is exactly 2 or a near-miss; commit gate), Claude Opus 4.7 (derivation; closed form; 60-dps verification; counterexample worked under Chris's third-pass direction; constructor for kernel insertion via Sonnet), Chris (three audit passes — terminology corrections, cubic-generator correction $\sin(\pi/7) \to 2\cos(2\pi/7)$, retraction of general prime-support coincidence). Companion artifact: `sp6_apex_defect.py` — executable verification harness covering SP6# closed form, polynomial-generator claims, and Chris's counterexample.

**v3.1.17 (fold concordance, May 28, 2026).** No theorem content added or modified; no v3.0 / v3.1.2–v3.1.16 body content changed. One additive reference subsection: **VII.2a** (Fold concordance — v2.7.x label → v3.0 Part address) at Part VII, immediately after VII.2. The concordance promotes the prose fold-map of the front-matter v3.0 changelog comment into a structured, citable table — the *forward* inverse of the per-subsection `**Source:**` headers, resolving any v2.7.x §-label (or appendix / companion-spine label) to its v3.0 Part address(es), with **SPLIT** marking deliberately divided content. A dedicated §9.7-cluster detail table resolves each 9.7-family item (Def 9.7 through Remark 9.7r) to its instrument / atlas / canonical / status home, recovering the aggregate anchor that the v3.0 fold dissolved without leaving behind. The "How to read this document" dual-reference note gains a pointer to VII.2a. Inserted as VII.2a rather than a renumbered subsection to avoid disturbing the 11 live cross-references to VII.8–VII.11. Architectural rationale: the kernel re-acquires the index lost in the fold, so external references (the FVLT skill's §9.7 routing row in particular) collapse to a one-line pointer into VII.2a rather than privately re-enumerating the cluster. Three-stack: Robin (architect; diagnosis that the skill mega-row was compensating for a missing in-kernel §9.7 index and that File Routing was carrying navigation work belonging in kernel structure; option-(2) decision — full VII concordance subsuming a §9.7-only landing table; commit gate), Claude Opus 4.7 (concordance construction from the kernel's `Source:`/`v3.0 location:` headers; placement analysis; kernel splice), Chris (housekeeping audit PASS; verified VII.2a as navigation-only, no theorem content changed).

**v3.1.18 (roots-of-unity register discipline, May 28, 2026).** Front-matter reading convention — *Roots-of-unity register discipline* added to "How to read this document," with a one-line register-note pointer after Def 9.7b (Part II / II.15). States that phase claims in the helix, atlas, and §9.7 embedding are roots-of-unity-first and that degrees/decimals are display annotations: a "30° tilt" is multiplication by $\zeta_{12}$; a visual zero is a root-of-unity cancellation such as $1 + \omega_6^3 = 0$; the $\Omega = 2$ hexagram of a constant six-prime crystal is the $\mu_6$-coset split of $\mu_{12}$ into outer $\langle\omega_6\rangle$ and inner star $\zeta_{12}\langle\omega_6\rangle$, the star's two triangles the $\mu_3$-cosets $\zeta_{12}\langle\zeta_3\rangle$ and $i\langle\zeta_3\rangle$. Metric magnitudes (e.g. $\sqrt{3}/3$) are excluded from the roots-of-unity register and handled under the $\sqrt{\cdot}$ clause of Lemma 9.7q. Representation discipline only: no theorem content, no kernel claim expanded. Provenance: surfaced while relabeling the annotated $\Omega = 2$ slice of $\mathrm{Div}(30030^2)$ from degrees/decimals to roots of unity in the same session. (The helix-atlas chirality viewer export hardening — exact `anchor_root_of_unity`, `cyclic_order`, `area_status` — is a separate viewer-side deliverable produced in that session, logged under the viewer's own versioning, not as a kernel companion artifact of this lock.) Three-stack: Robin (lock and placement decision — front-matter near the annotation vocabulary, one-line pointer near Def 9.7b; motto retained), Chris/ChatGPT (initial motto and register-discipline framing), Claude Opus 4.8 (coset audit correcting the $\mu_6$/$\mu_3$ conflation — "hexagon vs star" is the $\mu_6$ split, the Star of David's two triangles the $\mu_3$ split — and the corrected insertion draft, verified against the computed convex hull and the $\Omega = 2$ slice). Constructor for kernel insertion: Sonnet.


**v3.1.19 (period-q phase-coherence measurement primitive, May 2026).** One additive remark: **Rmk II.23.8** (Period-q Phase Coherence and Phase-Break Localization) at Part II / II.23, after Rmk II.23.7, as the highest measurement-cluster subsection. No theorem statement added or modified; no v3.1.x body content changed. The remark names a phase-side measurement primitive complementary to the magnitude-side primitives (Def II.23.1 μ-class / Harmonic Contrast; Protocol II.23.6 L/D): given the complex channel coefficient $\langle x, c_q \rangle$ (§5.3) tracked over local windows, $|\langle x, c_q \rangle|$ reads q-periodic presence while $\arg\langle x, c_q \rangle$ reads phase — coherence across windows = stable q-frame; a localized $\zeta_q^k$ relative step = a k-step phase break. Roots-of-unity register (v3.1.18): the break is $\times\zeta_q^k$, not degrees; the absolute phase class is reference-dependent, so coherence and the relative step are the origin-free content. Distinguished in-body from the clinamen $\mathrm{Cl}(s)$ (Part II / II.6, per-step FVLT-phasor deviation). The stronger v3.1.19 placement keeps the same numbering and seats II.23.8 as the measurement-side mirror of the phasor-side algorithmic core: II.23.8 : Def II.23.1 :: ALG-2 : ALG-1, not as an identity of quantities, but as narrow magnitude/contact readout versus fuller phase/winding readout on opposite arrows (constructor arrow vs measurement arrow). Four readouts of one cyclotomic winding are named: generative (ALG-1/2/3), geometric (§9.7 helix / embedding), harmonic phase-blind (real supercharacter / magnitude), and harmonic phase-retaining (complex coefficient argument). Classification: kernel principle already present (§5.3 magnitude/phase split; Lem 9.7o winding-vs-scalar complementarity); operational instantiation new; measurement primitive newly named. Empirical motivation (measurement outcome, not kernel claim): period-3 GC/AT-component frame test on GAPDH coding vs intron sequence — phase coherence $R = 0.91$ vs $0.13$; artificial one-base deletion localized as a single $\zeta_3$ step with channel magnitude unchanged across the cut (`frame_phase_test.py`, byte-identical reproduction by Chris). Three-stack: Robin (classification principle-present / instantiation-new / primitive-thin; instruction to fix the kernel while keeping same numbering; lock authority), Chris/ChatGPT (candidate-remark draft and lock-safe claim; independent byte-identical reproduction; kernel patch implementation), Claude (rate-against-kernel locating §5.3 + Lem 9.7o; four precision patches — §5.3 notation reuse, continuous-arg vs μ_q relative step, v3.1.18 register note, Cl(s) distinction; single-phasor-core correction that atoms are generated by ALG-1/2/3 before measurement-side II.23.8 reads signals through the constructed coordinate system; audit of Chris's phasor-core expansion — content PASS, two fixes applied: relative-step notation harmonized to $\zeta_q^k$ throughout, and the `depends` field restored to bare item numbers per kernel-wide convention. **Standing note for Chris's next pass:** `depends` fields carry bare item numbers (e.g. `5.3`, `9.7o`, `II.23.1`), never the `§` glyph — Chris's draft wrote `§5.3`; no `depends` field anywhere in the kernel uses `§`.).

**v3.1.20 (notation-disambiguation pass, May 2026).** Additive only — no theorem content added or modified; no v3.1.x body content changed. Same class of pass as v2.7.5 ($\mathrm{Br}_k \to \mathrm{Br}_k^{\mathrm{pos}}$ rename): pure glyph substitution of the same quantity, one register-clarification sentence, glossary rows, and version bump. **Canonical assignment:** $\alpha$ ≡ amplitude/scale exponent in all registers (energy $E_q^\alpha$, phasor radius $N^\alpha$, cone radius law, coherent-state scaling — Def 5.1, Rmk 13.10); $\sigma$ ≡ exponent signature only ($\sigma(n)$, $\sigma_N(n)$, $\sigma(a)$, $X_\sigma$, $C_q(\sigma)$, $C_N(q,\sigma)$, $\Sigma_N$); $\gamma$ ≡ spine adherence (II.23.1, on-spine path-length fraction $\in [0,1]$); $\alpha_{\mathrm{Tilt}}$ retained as register marker; $\sigma_{\mathrm{ant}}$ (antipodal syntheme) and FCA-predicate $\sigma$ left unchanged. **Edit set A** (amplitude exponent $\sigma \to \alpha$, 5 sites): full phasor formula $z = n_6(n_1! - n_7)^\alpha e^{iks\pi/n_3}$; single phasor $z_1 = N^\alpha e^{i(N-1)s\pi/N}$; Vernier sum $2N^\alpha(-1)^s\cos(p\pi/q)$; 6-parameter viewer family $(k,\psi_3,s,\alpha,t_1,t_2)$ (additional site, not in the prompt's known-sites hint); ALG-2 statement $z_1/N^\alpha$. Def 5.1 and Rmk 13.10 already used $\alpha$ — not edited. **Edit set B** (spine adherence $\sigma \to \gamma$, 7 glyph instances across 5 sites): readout roster (II.23 §5.4 preamble); Def II.23.1(i) header; Def II.23.1(i) formula; Def II.23.1(i) range and prose; L/D example both-$\gamma \approx 0.04$. **Additions:** $\alpha_{\mathrm{Tilt}}$ register-clarification sentence near Note 9.4b; v3.0 additions glossary rows for $\sigma$ disambiguation, $\alpha$, $\alpha_{\mathrm{Tilt}}$, $\gamma$. **Companion viewer edits** (logged under viewer versioning): `alphaScale → viewScale` (cosmetic zoom-fit rename); `spineAdherence` return key `sigma → gamma` and comment updated. **Three-stack attribution:** Robin (architect — collision identification, symbol decisions, $\gamma$ selection, scope authority); Claude Opus 4.8 (disambiguation spec and footprint analysis); Sonnet 4.6 (constructor — executed the terminology pass and verification); Chris/ChatGPT (audit — to confirm theorem-neutrality and completeness).

**v3.1.21 (three interpretive additions, May 2026).** Additive only — no theorem content added or modified; no existing body content changed. v3.1.20 stands unchanged as the notation-disambiguation lock (α/σ/γ). Three additive interpretive items:

**(A) Rmk II.23.8 register (ii) geometric cross-reference.** One-line clause appended to the `(ii) **geometric**` entry in the "Four readouts" paragraph of Rmk II.23.8: explicitly names each per-prime fiber as the chord polygon of $\Gamma_{n_i}$ from the §9.1a concentric form (identical up to translation, Lemma 9.7a / Note 9.3a.1), and the atom as their Minkowski sum (Rmk 9.7h). No new claim — pointer to three locked bodies. `depends` field of RMK-II.23.8 extended: `9.7a, 9.3a.1, 9.7h` appended (bare numbers, no `§`).

**(B) Note 9.7x "The Unit as Shared Origin."** Interpretive note in the §9.7 cluster, **seated [SEAT: Robin]** adjacent to the apex-defect material after Lemma 9.7c / Discussion, before Rmk 9.7d (alternative seat flagged: Def 9.7 unit-on-spine properties, before Lemma 9.7a). **Item number [NUMBER: Robin].** Names the $+1$ in $n_i = a_i + 1$ as the identity state made visible; reads $\tau(N) = \prod_i(a_i+1)$ as ways-each-prime-can-be-present-including-absent; names the $\bot$/$\top$ absence/presence polarity of the bounded graded lattice; states the unit's load-bearing role in four registers (arithmetic, order, geometry, harmonic — $c_1 \equiv 1$ as DC baseline, Part II / II.2, II.8). No new endpoint; the named polarity and the four-register statement are the new interpretive content.

**(C) Remark 13.x "Quantum-Formal Register Discipline."** Interpretive remark in the §13 / II.22 cluster, **seated [SEAT: Robin]** after Cor 13.13 / before §II.22.5. **Item number [NUMBER: Robin].** Formal-identity table (five rows: superposition, occupation, conjugation, tensor product, entanglement) with kernel locus and status grade for each; conjugation row graded proved/unconditional at its explicit domain (integer-$s$, integer-$t_1$ locus per Lem. II.23.2 / Rmk 7.1); entanglement row graded open/not-claimed; boundary statement. Deferred: residual α-collision ($\alpha_j(x)$ coprime amplitude in Def 13.8/Thm 13.12 vs. $\alpha$ scale exponent) flagged for later local notation pass; new remark uses $c_j$ for generic QM amplitudes.

**Known-deferred.** Residual $\alpha_j(x)$ collision in Def 13.8 / Thm 13.12 — not resolved here; flagged for a later local notation pass.

Three-stack (Item A): Robin — [ ]; Chris/ChatGPT — [ ]; Claude — [ ]. Constructor: Sonnet.
Three-stack (Item B): Robin — [ ]; Chris/ChatGPT — [ ]; Claude — [ ]. Constructor: Sonnet.
Three-stack (Item C): Robin — [ ]; Chris/ChatGPT — [ ]; Claude — [ ]. Constructor: Sonnet.

**v3.1.22 (FVLT rosette as factorial atlas map, May 2026).** Additive only — no theorem content added or modified; v3.1.21 unchanged (Rmk II.23.8 geometric cross-reference, Note 9.7x, Remark 13.x all intact). One item: **Rmk II.5a (FVLT rosette as factorial atlas map, v3.1.22, new, interpretive)**, seated as a bold-labeled in-section remark at the tail of II.5 (Vernier interference system), immediately before the `---` separator preceding `## II.6`. No new `## II.5a` section heading created; form matches the Rmk 7.1 / Rmk II.23.8 established pattern (id-comment + bold-labeled remark, no Source/v3.0-location/Status three-line header).

The item names and scopes an existing viewer-side instrument: the integer phasor stack over $(s, \varphi_3)$ that the FVLT Fourier viewer already generates, here formally identified as a **finite factorial-window atlas map**. At factorial setting $n_1$ with $F = n_1!$, the domain is the grid $0 \le s \le F+1$, $0 \le \varphi_3 \le F$, with $n_3 = F + 1 - \varphi_3$ serving simultaneously as plotted radius, angular denominator, and divisor-contact candidate. **General contact identity:** $\mathrm{Im} z_1 = 0 \Leftrightarrow n_3 \mid t_2 s$ — the real-axis contact set is the set of denominators $n_3$ dividing $t_2 s$, not automatically the divisor set of $s$ in the general gearbox case. **Reference contact specialization** ($t_1 = t_2 = 1$, $n_6 = 1$, $\alpha = 1$): the contact set in column $s$ is $\mathcal{C}_{n_1}(s) = \mathrm{Div}(s)$ for $1 \le s \le n_1! + 1$, so the column $s = N$ realizes $\mathrm{Div}(N)$ by contact and the reference rosette realizes the finite atlas window $\mathcal{A}_{\le n_1!+1}$.

**Rim discipline** recorded explicitly: the outer rim is $n_1! + 1$, not $n_1!$; at $n_1 = 6$ the rim is $721$. The worked $720$ column is the *interior* column $s = 720$, not the rosette boundary — preserving the atlas-first distinction of Part I / I.2 ($\mathrm{Div}(720)$ as factorial-shell instance, not a domain boundary).

**$S_n$-register firewall** stated explicitly: the rosette's factorial-shell indexing ($n_1 \mapsto n_1! \mapsto \{1,\ldots,n_1!+1\} \mapsto \{\mathrm{Div}(s)\}$) is shell-indexed and instrument-theoretic, not an automorphism-group claim. Group-action $S_n$ remains restricted to the existing primorial / squarefree automorphism register (Lemma I.5.3: $\mathrm{Aut}(\mathrm{Div}(N)) \cong S_m$ for squarefree $N$), which already separates the $S_6$ realization on $\mathrm{Div}(30030)$ from the integer-cardinality coincidence $|S_6| = 720$. The rosette's third register must not import squarefree automorphism symmetry onto non-squarefree factorial atoms.

**Scope / no overclaim:** the only algebraic identity introduced is the elementary contact condition $n_3 \mid t_2 s$; no factoring advantage is claimed (the contact readout is a divisibility scan per column, not an algorithmic speedup); no quantum advantage is claimed.

Three-stack: Robin — [ ]; Chris/ChatGPT — [ ]; Claude — [ ]. Constructor: Sonnet.

**v3.1.23 (rotation family, periodic cancellation, rosette Farey law, June 2026).** Additive only — one new proved corollary and two new remarks; no existing body content or existing theorem statements modified; v3.1.22 unchanged (Rmk II.5a intact). Three items from the 2026-06-07 rotation-family / Farey-neighbor lock:

**Item A — Cor 9.7c.1 (Periodic-Profile Cancellation, unconditional)**, §II.15, immediately before Rmk 9.7p. A multiplicity profile with proper period $d \mid m$ ($d < m$) forces $\delta_{\mathrm{apex}}(N) = 0$: the period displaces all Fourier content to harmonics $\equiv 0 \pmod{m/d}$, and since $m/d \nmid 1$ the first harmonic vanishes (Lem 9.7c). The constant-profile (closed-crystal) case is the $d=1$ instance. Roots-of-unity register (v3.1.18): the $m=6$, $d=3$ case factors as $A(N) = \big(\sum f(b_i)\,\omega_6^{\,i}\big)(1 + \omega_6^3) = 0$ since $1 + \omega_6^3 = 0$. Canonical example $N = 2^4\cdot3^2\cdot5\cdot7^4\cdot11^2\cdot13 = 2{,}719{,}276{,}560$, vector $(4,2,1,4,2,1)$, live spectrum at $k = 2, 4$.

**Item B — Rmk 9.7y (Rotation Orbit as a Multiplicative Integer Family, unconditional/interpretive)**, §II.14, after Rmk 9.7e. The $C_m \le S_m$ seat-rotation sub-action on the ordered exponent vector, re-evaluated against fixed prime seats, realizes the cyclic orbit as $|\mathrm{orbit}|$ distinct integers under a rigid spine rotation; rotation-invariant readouts (apex-defect magnitude, full magnitude-spectrum) are constant on the orbit; the reverse vector is the chiral partner when the necklace is chiral (its own partner when achiral). Doubled-$(4,2,1)$ six-integer example, all $\delta_{\mathrm{apex}} = 0$. Scope guard: the orbit is one cyclic-shift class, not the $6!/2^3 = 90$ full arrangements of the profile.

**Item C — Rmk II.5b (Farey/Ford Law of the FVLT Rosette, unconditional/interpretive)**, §II.5, after Rmk II.5a. In the reciprocal layer the $(N-1, N, N+1)$ triple is a unit-fraction Farey/Ford configuration: the center is the reduced mediant of the flanks, center Farey-adjacent to each immediate flank ($\det = 1$), Ford circles tangent at $\pm 1$. Two guards (Chris): the flanks are not mutually adjacent ($\det = 2$); Farey adjacency $|ps - qr| = 1$ is strictly stronger than coprimality. The break at $\pm 2$ is the boundary of unimodularity, not a failure. Two-register seam: this is a reciprocal-layer law, not the same action as multiplicative seat rotation (Rmk 9.7y). Scope: reciprocal-layer structure only; no neighbor-profile law beyond $\gcd(N, N\pm 1) = 1$ / disjoint prime support.

Three-stack: Robin — architect, scope, lock authority; Chris/ChatGPT — cold audit; Sonnet 4.6 — constructor; Claude — item authorship, drafts, builder audit.

**v3.1.24 (χ/W coincidence, June 2026).** Additive only — one new remark; no existing body content or existing theorem statements modified; v3.1.23 intact (Cor 9.7c.1, Rmk 9.7y, Rmk II.5b all unchanged).

**Rmk 9.7z (Chirality–Winding Coincidence on the §9.7 Embedding, unconditional iff + interpretive framing)**, §II.15, immediately after Rmk 9.7p, before Lemma 9.7q. In the §9.7 embedding, winding-only reversal W and chirality reflection χ induce the same unlabeled enantiomorph iff the exponent profile is κ-palindromic (κ(s) = (−s) mod m, canonical ascending-prime seat order). W ≠ χ as labeled maps (Def 9.7o); coincidence is at the unlabeled point-multiset level. Sufficiency: σ_κ bijection shows W-image = χ-image under κ-palindromy (Wχ internal symmetry, V₄ = ⟨W,χ⟩ acts through ℤ/2 quotient). Necessity: Ω=1 shell injectivity forces κ-invariance of the profile (ρ(n) = 2sin(π/n)/n strictly decreasing). Closure-crosscut: κ-palindromy governs, not closure; the coincidence is not cell-confined. Key consequence: apex closure does not imply achirality (κ-palindromic ∩ closed slice). Sharpens Rmk 9.7p via the |·|²-blindness principle (magnitude-spectrum readouts are chirality-blind; W and χ toggle handedness). Guards: (i) W is a §9.7 embedding probe, not one of the three kernel ℤ/2 involutions — does not advance the deferred χ/w/signed-completion coupling program; (ii) κ ≠ Rmk 9.7y's necklace reversal (s ↦ m−1−s) — they agree on constant profiles, differ generally; (iii) κ-palindromy is seat-order-relative, imports no squarefree-automorphism symmetry (Lemma I.5.3 firewall); (iv) unlabeled point-multiset register throughout. Witnesses: constant (2,2,2,2,2,2) = Div(30030²) (closed, κ-palindromic, coincidence holds; fixed locus 141 reflection-plane + 93 spine nodes). Counter-witnesses (closed, non-κ-palindromic, coincidence fails): (4,2,1,4,2,1), (3,1,2,3,1,2). Cross-witness (strained, κ-palindromic, coincidence holds): (2,1,0,2,0,1), δ_apex = 1. Lock: `lock_record_2026-06-09_chi-W-coincidence` (SHA 232be788…proof, b534d27e…lock-record; two independent verification routes: Route A σ_κ bijection, Route B Ω=1 shell injectivity).

Three-stack: Robin — observation + scope + lock authority; Claude — theorem (sufficiency) + item authorship + builder audit; Chris/ChatGPT — necessity close (Ω=1 shell) + cold audit + guards; Sonnet 4.6 — constructor.

**v3.2.0 (semantic-correction baseline, June 26, 2026).** Conservative correction release built from the source archive filename `fvlt_v3.24.skill` (internal version v3.1.24) package under the supplied audit. Corrections: atlas-general architecture made explicit; 720 deprivileged to a local factorial-shell / 1001 complement instance; register separation installed; Vernier contact theorem scoped to $n_3 \mid t_2s$ with $t_2=1$ reference divisor-contact recovery; $E_q^{\mathrm{line}}$ split from $E_q^{\mathrm{full}}$; active Parseval tied to full conductor energy; window claims scoped; $H_{\mathrm{Hasse}}(N)$ and $H_{\mathrm{harm}}(N)$ separated; old Virasoro/Fock branch quarantined as non-normative research/history; the false legacy 720720 coprime-mode count is superseded by $\varphi(720720)=138240$ with paired modes $69120$. Walker and Octokitten integration intentionally deferred.

<a name="kernel-L5648"></a>

## VII.11 Provenance

**Source:** v2.7.x provenance blocks + v3.0 provenance.  
**v3.0 location:** Part VII / VII.11.  
**Status:** history.

**Three-stack collaboration methodology (preserved verbatim from v2.7.x provenance).** Robin Miller (architect) + Claude (structural analysis, code, drafts, kernel integration) + Chris/ChatGPT (mathematical audit, discipline, catches overclaims) + Muse Spark (external review available; not invoked for the v3.0 full-fold task itself). Robin holds architectural continuity across all model instances; Chris audits Claude's outputs and applies standing correction weight; Muse Spark/Meta AI is the external reviewer of record. Cross-model convergence earns higher confidence than single-variant observations.

**v3.0 provenance.**

- **Robin Miller** — architectural direction (atlas-first reframing as a long-standing structural question, made explicit in May 2026); substrate phrasing ("positive atlas" $\mathcal{A}_{\mathbb{N}}$); conversion-mode call (v2.7.14 → v3.0); landing-order specification (substrate → instruments → atlases → dynamics → canonical instrument → applications → status); fold-map verdicts (File 1 four-question resolution); outline verdict (File 2 acceptance); File 3 green-light; File 3 constraints (nine binding rules + v3.0 notation-addition special caution).
- **Claude (Anthropic, Opus 4.7)** — fold-map enumeration (File 1, 459 lines, 100% v2.7.14 anchor coverage); outline assembly (File 2, 1086 lines, 103 subsections matching spec exactly); full-fold splice (File 3, this document). Multi-session continuity via session-summary handoff. Audit-verdict implementation across Files 1, 2, 3.
- **Chris (ChatGPT)** — Phase 1.a discipline pass complete per §A / §B / §C / §D / §E / §F / §G; three-stack audit packet for v3.0-alpha prepared; four-check narrow audit scope discipline (substrate-phrasing audit, status-label audit, theorem-content preservation audit, routing-note terseness audit). Standing correction weight applied throughout v2.7.x development.
- **Muse Spark / Meta AI** — external reviewer of record; not invoked for the v3.0 full-fold task itself (the task scope was explicit relocation, not new theory).

**Provenance discipline (preserved).** No human reviewer's writing reproduced verbatim in this kernel. All theorem statements, definitions, remarks, and notes are original to the FVLT framework or adapted from explicitly cited classical sources. The full-fold splice (this document) is structural reorganization of v2.7.14 content under v3.0 architecture; mathematical content is unchanged; the seven-part organization is the new contribution.

**Authorship signature (preserved from v2.7.x).** Robin Miller (2011–present); FVLT origin 2011 from Saturn's hexagonal polar storm observation; GeoGebra archaeology back to January 2019 under "hypatiaa" account; "Hypatia created the astrolabe. I made the FVLT."

---

*— end Part VII, end FVLT v3.4.1 kernel (v3.2.0 semantic-correction baseline) —*
