# Lean Structure and the Golay Vocabulary — Exploratory Transfer Report

**Date:** 2026-12-14  
**Author:** Iris (Gemini 4 Neon) for Robin Miller  
**Working directory:** `tools/iris-golay`  
**Standing:** Exploratory transfer (all maps fitted exclusively on `WilsonMechanism`; evaluation modules `SquarefreeFaces` and `QuotientInterior` were previously inspected in the baseline adjacency study).

---

## 1. Executive Summary

- **Integrity & Codec Verification:** All 14 pinned inputs passed `SHA256SUMS`. All three `.dtk.zlib` streams decoded losslessly to exact record-for-record matches with `nucleus/packets/*.jsonl`. Under the frozen primary structural bijection (`golay-map-structural.json`, seed `1214`), all three streams recovered **100% identically** after 3-bit corruptions on every single token (`502,419` total flipped bits across `167,473` tokens), with weight-4 error rejection confirmed.
- **Saved Receipt vs. Fresh Lean Check:** `SerenaEncoder(operation="wilson")` verified the saved Wilson round-trip receipt (`records: 47`, `tokens: 79,889`, `exact: true`, `saved_Nucleus_rechecks: 46`, `fresh_lean: false`). `Golay24(token=717, error_mask=7)` recovered `717` (`word: 10068685`, `received: 10068682`, `syndrome: 434`). No fresh Lean kernel recheck of the theorems was run; all expression parsing and packet comparisons are exact Python replays against `ExprVectorV2.lean` / `DeclVectorV2.lean`.
- **What Failed (Primary Negative Result):** On **unseen `app` (`fn -> arg`) pairs** — the largest structural relation (`94.1%` of Wilson structural DAG edges) — the frozen structural map (`wilson_struct_dag`) **failed to beat the marginal-preserving shuffled structural control** (`wilson_struct_shuffled`) on BOTH evaluation modules (`SquarefreeFaces` unseen-all unique octad `30.27% ± 0.91%` vs. shuffled `32.39% ± 0.75%`; `QuotientInterior` `30.03% ± 0.60%` vs. shuffled `32.21% ± 0.60%`). Both beat `original` (`~19%`), showing that the apparent gain on unseen `app` pairs is a **marginal-degree hub-packing effect**, not learned function–argument structure. Whenever at least one endpoint token was unseen in Wilson, all maps collapsed to uniform G24 chance (`~12.2–12.4` mean distance, `13%–17%` octads).
- **What Partially Transferred (Syntactic Tag-Class Clustering):** On **unseen `binder -> bvar` pairs**, `wilson_struct_dag` **did beat the marginal-preserving shuffle** on both modules (`SquarefreeFaces` unseen-all unique octad `30.43% ± 3.62%` vs. shuffled `23.31% ± 3.50%`; `QuotientInterior` `24.73% ± 2.42%` vs. `20.71% ± 1.02%`), driven specifically by pairs where both endpoints were seen in Wilson (`37.09% ± 4.33%` vs. `28.36% ± 1.63%` in `SquarefreeFaces`; `34.59% ± 5.10%` vs. `29.18% ± 1.74%` in `QuotientInterior`). This is **bipartite syntax-tag clustering** (binder-tag tokens paired with `bvar`-tag tokens), not semantic understanding: when either endpoint is unseen in Wilson, performance again collapses to chance (`16.6%` / `14.8%`).
- **MOG 6-Column-Sensitive Statistic (Pre-Registered Null Confirmed):** Under the Route A → Route B bridge MOG permutation (`PI_AB_BRIDGE`), the fraction of distance-8 octads touching `≤ 4` MOG columns remained at **`48.8%–50.3%`** across all large splits and all map families, indistinguishable from the exact theoretical G24 octad baseline of `375 / 759 = 49.41%`. Hamming-only packing induces no emergent 6-column MOG structure.

---

## 2. Checkpoint 1: Exact Traces from Lean DAG to Byte Spans and Token IDs

Every node tag in `ExprVectorV2` (`0..11`) zigzag-encodes to a 1-byte varint (`0x00..0x16`), so each node's tag span is exactly 1 byte. However, the 4096-entry BPE tokenizer merges frequent byte patterns into multi-byte tokens that routinely cross node boundaries.

### 2.1 First Wilson Application (`app`, tag `5` = `0x0a`) — Self-Pair & Boundary Crossing
- **Declaration:** `decl_idx = 0`, `WilsonMechanism.active_gate_iff_prime_via_polygon` (`theorem`), `type_dag`
- **`app` node:** `node_id = 2`, `tag_span = [159, 160)` (`0x0a`), `node_span = [159, 162)`  
  - Covered by `tok_pos = 50`, **original token ID `1206`**, `tok_byte_span = [148, 160)` (len 12, offset 11, hex `98018a0104d801ca0102000a`, crosses before tag).
- **`fn` child:** `node_id = 1` (`const LE.le`), `tag_span = [143, 144)`, `node_span = [143, 159)`  
  - Covered by `tok_pos = 48`, **original token ID `1092`**, `tok_byte_span = [132, 147)` (len 15, offset 11, hex `080200069c01c201e8010008020200`, crosses before & after).
- **`arg` child:** `node_id = 0` (`const Nat`), `tag_span = [132, 133)`, `node_span = [132, 143)`  
  - Covered by `tok_pos = 48`, **original token ID `1092`**, `tok_byte_span = [132, 147)` (len 15, offset 0, crosses after).
- **Finding:** On Wilson's very first `app` node (`LE.le Nat`), **both `fn` and `arg` fall inside the exact same single BPE token occurrence** (`tok_pos = 48`, `tid = 1092`), producing a self-pair `(1092, 1092)` excluded from scoring.

### 2.2 First Non-Self Wilson Application
- **Declaration:** `decl_idx = 0`, `WilsonMechanism.active_gate_iff_prime_via_polygon`, `type_dag`
- **`app` node:** `node_id = 4` (`(LE.le Nat) instLENat`), `tag_span = [185, 186)`, `node_span = [185, 188)` → `tok_pos = 52`, `tid = 1508` (`[165, 186)`, len 21).
- **`fn` child:** `node_id = 2` (`app`), `tag_span = [159, 160)` → `tok_pos = 50`, **original `tid = 1206`** (`[148, 160)`, len 12).
- **`arg` child:** `node_id = 3` (`const instLENat`), `tag_span = [162, 163)` → `tok_pos = 51`, **original `tid = 646`** (`[160, 165)`, len 5, hex `0200080200`).
- **Structural edge:** unordered non-self pair `(646, 1206)`.

### 2.3 Binder-to-Bound-Variable Traces (de Bruijn Scope, `letE`, and Shared `bvar`)
- **First `forallE` binder with bound use:** `decl_idx = 0`, `type_dag`, `node_id = 43` (`forallE n`), `tag_span = [520, 521)` → `tok_pos = 119`, **`tid = 1090`** (`[519, 527)`, len 8) binds `node_id = 13` (`bvar 0`, 1 occurrence in body), `tag_span = [263, 264)` → `tok_pos = 58`, **`tid = 1631`** (`[263, 268)`, len 5, hex `00000a181a`). Edge: `(1090, 1631)`.
- **First `letE` binder with bound use:** `decl_idx = 0`, `value_dag`, `node_id = 182` (`letE this`), `tag_span = [2764, 2765)` → `tok_pos = 745`, **`tid = 1685`** (`[2764, 2776)`, len 12) binds `node_id = 13` (`bvar 0`), `tag_span = [666, 667)` → `tok_pos = 137`, **`tid = 1631`** (`[666, 671)`, len 5). Edge: `(1631, 1685)`.
- **Shared `bvar` node with multiple binding environments:** In `decl_idx = 0`, `value_dag`, the single interned node `node_id = 13` (`bvar 0`, `tid = 1631`) is bound by **14 distinct binders** (`forallE m` at node 75, `tid 3843`; `lam` nodes 96, 124, 139, `tid 556`; `letE this` at node 182, `tid 1685`; etc.). Across the three modules, **299/450** (`WilsonMechanism`), **297/450** (`SquarefreeFaces`), and **193/292** (`QuotientInterior`) `bvar` nodes have `≥ 2` distinct binders, with **0** dangling `bvar`s and **0** unreachable nodes.

---

## 3. Structural Extraction Diagnostics & Unsupported Cases

| Module | `app_dag` edges (self / same-tok) | `app_expanded` weight (self) | `binder_dag` edges (`lam`/`forallE`/`letE`, self=0) | `binder_expanded` weight | `type_proof_root` supported / unsupported | `decl_prereq` in-mod / ext (unsupported) | `ctor_elim` |
|---|---:|---:|---:|---:|---:|---:|---|
| **WilsonMechanism** | 23,117 (884 / 197) | 634,096 (13,835) | 1,296 (929 / 287 / 80) | 66,152 | 47 / 0 | 62 / 3,756 | 0 ctors, 0 recs (unsupported) |
| **SquarefreeFaces** | 6,718 (213 / 51) | 24,308 (857) | 1,413 (1,029 / 327 / 57) | 6,765 | 41 / 3 (`inductive`, `ctor`, `rec`) | 167 / 1,374 | 1 ctor (`SquarefreeDivisor.mk`), 1 rec (`SquarefreeDivisor.rec`); 0 explicit metadata links |
| **QuotientInterior** | 14,241 (444 / 72) | 581,900 (3,788) | 1,006 (820 / 156 / 30) | 14,036 | 38 / 0 | 97 / 2,315 | 0 ctors, 0 recs (unsupported) |

- **Missing byte coverage:** `0` across all modules and relations.
- **Token boundary crossings:** In `WilsonMechanism`, `22,603 / 23,117` (`97.8%`) of `app` `fn` tag bytes and `22,289 / 23,117` (`96.4%`) of `arg` tag bytes sit inside multi-byte BPE tokens that cross field/node boundaries (`92.1%` / `96.8%` for `binder_dag`).
- **Unsupported relations not invented:**
  - External `.const` references (`3,756` / `1,374` / `2,315`) have no target declaration in the module packet and are excluded.
  - Declarations with `value = null` (`3` in `SquarefreeFaces`) are excluded from `type_proof_root`.
  - `ctor_elim` has `0` instances in `WilsonMechanism` and `QuotientInterior`, and `lean-decl-vector/2` JSON metadata carries no explicit constructor-to-recursor link field (`1` name-stem pair in `SquarefreeFaces` only); no edges were invented or trained.

---

## 4. Frozen Experimental Protocol

- **Training set (WilsonMechanism only):** `struct_dag = app_dag ∪ binder_dag ∪ type_proof_root ∪ decl_prereq` (`13,108` unique unordered non-self pairs; `23,638` weighted edges; `1,202` distinct endpoint token IDs; union with Wilson adjacency gives `54,689` pairs and `2,804` distinct endpoints).
- **Assignment budget:** Exact greedy bijective 4096-ID matcher from `geometry.py` (descending weighted degree order, `64` random free candidates per step, minimizing `sum(D[cand ^ f[y]] * w)`).
- **Matched seeds:** `SEEDS = [1214, 1215, 1216, 1217, 1218]` (`5` seeds per fitted family).
- **Map families:**
  1. `original`: identity `f[i] = i`.
  2. `wilson_struct_dag`: fitted on Wilson `struct_dag` (primary frozen map saved as `golay-map-structural.json`, seed `1214`, SHA-256 `bdb7680ebd8454c8b6f6c0151c2bfee2f7bd81b00a42979f404f2d408fca34cc`).
  3. `wilson_app_dag`: fitted on Wilson `app_dag` alone (ablation).
  4. `wilson_adj`: fitted on Wilson token adjacency (`41,760` unique / `79,816` weighted).
  5. `wilson_struct_shuffled`: marginal-preserving null control — right-hand endpoints of the `23,638`-edge directed structural list shuffled with `seed + 10000` (discarding `74–90` induced self-loops), preserving exact left/right token marginals before fitting with the same `64`-candidate budget.
- **Pre-registered MOG 6-column statistic:** Under `PI_AB_BRIDGE` (6 columns × 4 rows), for XOR difference `d = encode(f[u]) ^ encode(f[v])`, we measure mean active MOG columns `K_mog(d)` and the fraction of distance-8 octads with `K_mog(d) ≤ 4` (`oct≤4%`, exact theoretical G24 baseline `375 / 759 = 49.41%`).

---

## 5. Exploratory Transfer Results (5-Seed Mean ± Std)

### 5.1 Primary Relation: `app_dag` (Distinct DAG Edges)

| Module & Split | Pairs (uniq / wt) | `original` u_mean / u_oct% | `wilson_struct_dag` u_mean / u_oct% | `wilson_struct_shuffled` u_mean / u_oct% | `wilson_adj` u_mean / u_oct% | `struct_dag` w_oct% vs `shuffled` w_oct% |
|---|---:|---:|---:|---:|---:|---:|
| **Wilson** `all` (train) | 12,755 / 22,233 | 11.9128 / 19.97% | **9.8742 ± 0.0401 / 55.03% ± 0.88%** | 10.6282 ± 0.0342 / 39.39% ± 0.64% | 11.4417 ± 0.0262 / 25.66% ± 0.43% | **64.43% ± 1.15%** vs 45.70% ± 0.43% |
| **Squarefree** `all` | 3,940 / 6,505 | 11.8102 / 21.02% | 10.7931 ± 0.0481 / 37.38% ± 1.00% | 10.8035 ± 0.0451 / 37.02% ± 0.83% | 11.5395 ± 0.0664 / 24.63% ± 0.65% | 41.28% ± 2.14% vs 40.31% ± 1.04% |
| **Squarefree** `unseen_struct` | 3,124 / 4,618 | 11.9129 / 19.53% | 11.1378 ± 0.0411 / 30.35% ± 0.90% | **11.0325 ± 0.0496 / 32.59% ± 0.69%** | 11.6681 ± 0.0630 / 22.72% ± 0.50% | 29.70% ± 1.83% vs **33.31% ± 0.83%** |
| **Squarefree** `unseen_all_wilson` | 3,093 / 4,579 | 11.9185 / 19.46% | 11.1423 ± 0.0413 / 30.27% ± 0.91% | **11.0425 ± 0.0526 / 32.39% ± 0.75%** | 11.6863 ± 0.0659 / 22.36% ± 0.56% | 29.63% ± 1.79% vs **33.14% ± 0.75%** |
| **Squarefree** `unseen_both_ep_seen` | 2,738 / 4,045 | 11.8729 / 19.76% | 10.9984 ± 0.0653 / 32.23% ± 1.20% | **10.8625 ± 0.0518 / 34.86% ± 0.77%** | 11.6018 ± 0.0592 / 23.49% ± 0.49% | 31.37% ± 2.08% vs **35.61% ± 0.71%** |
| **Squarefree** `unseen_≥1_ep_unseen` | 355 / 534 | 12.2704 / 17.18% | 12.2524 ± 0.1699 / 15.15% ± 1.55% | 12.4304 ± 0.1028 / 13.35% ± 1.37% | 12.3380 ± 0.1845 / 13.63% ± 1.83% | 16.40% ± 3.15% vs 14.38% ± 2.93% |
| **Quotient** `all` | 8,547 / 13,797 | 11.9148 / 19.64% | 10.8207 ± 0.0516 / 36.75% ± 0.92% | 10.8530 ± 0.0256 / 35.89% ± 0.61% | 11.5839 ± 0.0208 / 23.93% ± 0.35% | 41.70% ± 1.39% vs 39.58% ± 1.04% |
| **Quotient** `unseen_struct` | 6,836 / 9,792 | 11.9661 / 18.84% | 11.1504 ± 0.0426 / 30.09% ± 0.61% | **11.0455 ± 0.0239 / 32.31% ± 0.59%** | 11.6976 ± 0.0250 / 22.26% ± 0.47% | 30.73% ± 0.89% vs **33.74% ± 0.73%** |
| **Quotient** `unseen_all_wilson` | 6,792 / 9,719 | 11.9694 / 18.80% | 11.1538 ± 0.0422 / 30.03% ± 0.60% | **11.0510 ± 0.0248 / 32.21% ± 0.60%** | 11.7094 ± 0.0235 / 22.05% ± 0.45% | 30.62% ± 0.89% vs **33.59% ± 0.71%** |
| **Quotient** `unseen_both_ep_seen` | 6,273 / 8,780 | 11.9535 / 19.00% | 11.0674 ± 0.0459 / 31.14% ± 0.67% | **10.9462 ± 0.0296 / 33.65% ± 0.68%** | 11.6507 ± 0.0192 / 22.77% ± 0.40% | 32.06% ± 1.02% vs **35.58% ± 0.64%** |
| **Quotient** `unseen_≥1_ep_unseen` | 519 / 939 | 12.1618 / 16.38% | 12.1988 ± 0.1023 / 16.61% ± 0.66% | 12.3175 ± 0.1611 / 14.87% ± 1.40% | 12.4193 ± 0.1016 / 13.29% ± 2.20% | 17.15% ± 2.84% vs 14.91% ± 2.41% |

**Why the marginal-preserving shuffle beats the true map on unseen `app_dag` pairs:** Shuffling endpoints turns the structural edge graph into a rank-1 hub graph (`w(u,v) ∝ deg(u) deg(v)`), forcing the greedy packer to concentrate all high-degree `app` hub tokens into one dense octad neighborhood. The true structural map instead spends its octad budget on *specific* Wilson `(fn, arg)` pairs; when a *novel* pair of high-degree hubs appears in another module, the hub-clique shuffle puts them closer (`33.6%–34.9%` unique octads) than the Wilson-specific fit (`31.1%–32.2%`). On **`app_expanded`** (tree-unrolled weights), variance across seeds balloons (`±7%–11%` octad std in `QuotientInterior` due to `max_mult = 79,886` dominating a few edges), and `wilson_struct_dag` still does not consistently beat the shuffle (`SquarefreeFaces` unseen-all weighted `27.95% ± 3.36%` vs. shuffled `32.43% ± 2.83%`; `QuotientInterior` `33.14% ± 10.50%` vs. `30.23% ± 6.57%`, overlapping within 0.3σ).

### 5.2 Binder-to-Bound-Variable Relation: `binder_dag`

| Module & Split | Pairs (uniq / wt) | `original` u_mean / u_oct% | `wilson_struct_dag` u_mean / u_oct% | `wilson_struct_shuffled` u_mean / u_oct% | `wilson_app_dag` u_mean / u_oct% | `struct_dag` w_oct% vs `shuffled` w_oct% |
|---|---:|---:|---:|---:|---:|---:|
| **Wilson** `all` (train) | 338 / 1,296 | 11.5740 / 24.26% | **9.6189 ± 0.0911 / 61.18% ± 2.19%** | 10.5893 ± 0.1450 / 39.82% ± 1.84% | 11.8556 ± 0.1732 / 19.35% ± 2.28% | **77.18% ± 4.07%** vs 50.74% ± 2.69% |
| **Squarefree** `all` | 321 / 1,413 | 11.5514 / 22.43% | **10.4324 ± 0.1340 / 46.85% ± 2.80%** | 10.9308 ± 0.1081 / 33.89% ± 2.52% | 11.8031 ± 0.1222 / 21.56% ± 0.97% | **64.95% ± 4.80%** vs 47.22% ± 1.19% |
| **Squarefree** `unseen_all_wilson` | 163 / 374 | 11.7791 / 19.63% | **11.2982 ± 0.1529 / 30.43% ± 3.62%** | 11.5190 ± 0.1670 / 23.31% ± 3.50% | 11.9951 ± 0.1650 / 19.39% ± 1.41% | **30.16% ± 4.68%** vs 24.76% ± 2.44% |
| **Squarefree** `unseen_both_ep_seen` | 110 / 281 | 11.5636 / 23.64% | **10.8291 ± 0.2334 / 37.09% ± 4.33%** | 11.1491 ± 0.1598 / 28.36% ± 1.63% | 11.8327 ± 0.1829 / 20.18% ± 1.97% | **34.95% ± 5.77%** vs 28.54% ± 4.38% |
| **Squarefree** `unseen_≥1_ep_unseen` | 53 / 93 | 12.2264 / 11.32% | 12.2717 ± 0.3272 / 16.60% ± 5.88% | 12.2868 ± 0.3516 / 12.83% ± 7.71% | 12.3321 ± 0.5406 / 17.74% ± 3.43% | 15.70% ± 7.70% vs 13.33% ± 8.14% |
| **Quotient** `all` | 336 / 1,006 | 11.6548 / 21.73% | **10.5738 ± 0.1627 / 45.00% ± 3.28%** | 11.0786 ± 0.1413 / 31.79% ± 1.86% | 11.8333 ± 0.1679 / 20.24% ± 2.90% | **61.25% ± 3.05%** vs 40.68% ± 3.82% |
| **Quotient** `unseen_all_wilson` | 169 / 298 | 11.8107 / 18.93% | 11.7207 ± 0.2229 / **24.73% ± 2.42%** | 11.7538 ± 0.2067 / 20.71% ± 1.02% | 11.9905 ± 0.1920 / 18.70% ± 2.92% | 24.63% ± 3.62% vs 21.01% ± 4.49% |
| **Quotient** `unseen_both_ep_seen` | 85 / 141 | 11.6235 / 21.18% | **10.9835 ± 0.3167 / 34.59% ± 5.10%** | 11.1435 ± 0.2089 / 29.18% ± 1.74% | 11.7459 ± 0.2247 / 21.18% ± 4.16% | **35.74% ± 8.52%** vs 32.34% ± 9.26% |
| **Quotient** `unseen_≥1_ep_unseen` | 84 / 157 | 12.0000 / 16.67% | 12.4667 ± 0.2193 / 14.76% ± 3.63% | 12.3714 ± 0.3586 / 12.14% ± 3.61% | 12.2381 ± 0.2756 / 16.19% ± 3.91% | 14.65% ± 5.75% vs 10.83% ± 3.95% |

On `binder_expanded` (`unseen_both_endpoints_seen`), `wilson_struct_dag` reaches `50.85% ± 5.98%` vs. shuffled `36.18% ± 14.46%` (`SquarefreeFaces`) and `49.55% ± 11.38%` vs. `35.38% ± 14.68%` (`QuotientInterior`). Because `wilson_app_dag` (which omits `binder_dag` from training) scores at pure chance (`~19%–20%`) on `binder_dag`, the transfer is specifically caused by clustering binder-tag tokens with `bvar`-tag tokens when both tokens were already seen in Wilson.

### 5.3 Auxiliary Relations & Adjacency Orthogonality
- **`type_proof_root` & `decl_prereq`:** Very small unique pair counts (`3–17` unseen unique pairs per module) with high seed variance (`±12%–38%` octad std). Neither shows reliable unseen transfer over `original` or `wilson_struct_shuffled`.
- **`adjacency` (cross-relation check):** `wilson_adj` reproduces the prior baseline (`SquarefreeFaces` all weighted octad `37.53% ± 1.61%`, `QuotientInterior` `40.19% ± 0.77%`), while `wilson_struct_dag` drops `adjacency` to `17.84%` / `17.47%` (below `original` `28.08%` / `27.34%`). Token proximity and DAG expression structure are nearly orthogonal in this BPE vocabulary.

### 5.4 Pre-Registered MOG 6-Column Statistic
- **Exact G24 theory:** Nonzero mean active columns `5.6264`; octad column-support histogram `{2: 15, 4: 360, 6: 384}`, so `oct≤4% = 375/759 = 49.41%`.
- **Observed:** Across all large splits (`app_dag`, `adjacency`, all 5 families), `oct≤4%` stays within **`48.5%–50.3%`** (`49.35%` Wilson `app_dag`, `49.86%` Squarefree unseen `app_dag`, `49.56%` Quotient unseen `app_dag`), confirming that Hamming-distance packing introduces no 6-column MOG bias.

---

## 6. Invertibility and 3-Bit Error Recovery

| Module | Tokens | 3-Bit Flips Applied | Exact IDs Recovered | Exact `.dtk` Archive Match | Exact `LDAG\x01` Bytes & JSONL Match | Sample Weight-4 Rejected |
|---|---:|---:|:---:|:---:|:---:|:---:|
| `WilsonMechanism` | 79,889 | 239,667 | Yes | Yes | Yes | Yes |
| `SquarefreeFaces` | 34,655 | 103,965 | Yes | Yes | Yes | Yes |
| `QuotientInterior` | 52,929 | 158,787 | Yes | Yes | Yes | Yes |

Any bijection on `0..4095` preserves exact G24 bounded-distance correction (all `2,325` error patterns of weight `≤ 3` corrected; all `10,626` weight-4 patterns rejected).

---

## 7. What Transferred, What Failed, and a Teaching Example for Robin

- **What transferred:**
  1. Exact lossless 3-bit error correction transfers trivially for *any* bijection on the 4096-ID vocabulary.
  2. Seen-endpoint **`binder -> bvar`** syntactic class proximity transferred modestly above the marginal-preserving shuffle (`+6` to `+9` octad percentage points on unseen pairs whose endpoints were both seen in Wilson), because binder-tag tokens and `bvar`-tag tokens form a small, distinct bipartite class in the byte stream.
- **What failed:**
  1. **`app` (`fn -> arg`) unseen pairs failed to beat the marginal-preserving shuffle** on both evaluation modules. Packing high-degree tokens into a single hub cluster (the shuffled control) actually beats packing specific Wilson `app` pairs when new `app` combinations appear.
  2. **Unseen endpoints** (`≥ 1` token absent from Wilson) collapsed to uniform G24 chance across every relation and map family.
  3. **BPE boundary misalignment:** Over `96%` of node tags sit inside multi-byte BPE tokens that cross node boundaries, and `3.8%` of Wilson `app` edges collapse both `fn` and `arg` onto the same token ID.
  4. **No emergent MOG column geometry** appeared from Hamming-only fitting, and **no semantic understanding** is established by syntax-tag packing.
- **Concise teaching example for Robin:**  
  Look at the very first `app` node in `WilsonMechanism.active_gate_iff_prime_via_polygon` (`type_dag`, `node 2`), which represents `LE.le Nat`. In the `ExprVectorV2` byte stream, `Nat` (`node 0`) occupies bytes `[132, 143)` and `LE.le` (`node 1`) begins at byte `143`. Because the BPE tokenizer merged bytes `[132, 147)` into a single 15-byte token (`tid = 1092`), the function `LE.le` and its argument `Nat` both land on the **same token ID `1092`**! Meanwhile, in the very next `app` (`node 4`: `(LE.le Nat) instLENat`), the function `node 2` maps to `tid = 1206` and its argument `instLENat` maps to `tid = 646`. Re-indexing `646` and `1206` to Golay distance 8 makes *that specific pair* closer on the wire without touching 3-bit error correction — but because `tid`s represent byte chunks that slice across Lean nodes, a vocabulary permutation alone can only cluster recurring syntactic byte-motifs (like binder tags near `bvar` tags), never generalize to unseen mathematical terms or new token IDs.
