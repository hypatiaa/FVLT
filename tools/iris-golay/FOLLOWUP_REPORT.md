# Follow-Up Ablation Report: Within-Binder Shuffle & Node-Aligned vs. BPE Vocabulary

**Date:** 2026-12-14  
**Author:** Iris (Gemini 4 Neon) for Robin Miller  
**Working directory:** `tools/iris-golay`  
**Standing:** Exploratory transfer (fitted exclusively on `WilsonMechanism`, 5 paired seeds `1214..1218`, 64-candidate greedy bijection budget). Installed tokenizer and all 14 pinned inputs verified unchanged (`SHA256SUMS` 14/14 `OK`).

---

## 1. Executive Summary

Both follow-up experiments delivered clean, **negative results under these controls** that sharpen the boundary between **syntactic-class clustering**, **specific relational transfer**, and **mathematical semantics**:

1. **Part 1 — Within-Relation `binder_dag` Shuffle (Installed BPE):**
   - Holding `app_dag` (plus `type_proof_root`, `decl_prereq`) completely fixed and shuffling *only* `binder_dag`'s right-hand (`bvar`) endpoints among themselves (exact bipartite role & marginal preservation; `0` self-loops across all 5 seeds) **eliminates and reverses** the apparent unseen `binder_dag` transfer seen earlier against the pooled shuffle.
   - On `SquarefreeFaces` (`unseen_all_wilson`), `true` ties `within_binder_shuffled` on unique octads (`30.43%` vs. `30.43%`, `Δ = +0.00% ± 6.49%`) and **loses** on weighted octads (`30.16%` vs. `34.55%`, `Δ = -4.39% ± 7.76%`, `1/5` seeds).
   - On `QuotientInterior` (`unseen_all_wilson`), `true` **loses on 5/5 seeds** (`24.73%` vs. `31.36%`, `Δ = -6.63% ± 4.53%` unique; `24.63%` vs. `33.49%`, `Δ = -8.86% ± 8.31%` weighted; and `-10.12% ± 5.56%` unique / `-15.46% ± 12.24%` weighted on `unseen_both_endpoints_seen`).
   - **Interpretation.** The within-role shuffle removes the earlier advantage. These tests found no evidence of specific transfer beyond coarse syntactic class.

2. **Part 2 — Node-Aligned vs. BPE 4096-ID Ablation (Scratch-Only Tokenizer):**
   - Training a lossless 4096-ID byte-level BPE tokenizer on `WilsonMechanism` with merges strictly forbidden from crossing `ExprVectorV2` node boundaries eliminated **100% of node-boundary crossings** (`fn`: `22,461 → 0`, `arg`: `23,046 → 0`), eliminated **100% of same-token `fn`/`arg` collisions** (`197/51/72 → 0/0/0`), dropped `app_dag` self-pairs from `3.82%` to `0.009%` (`884/213/444 → 2/0/2`), and even reduced total token counts on all three streams (`WilsonMechanism` `-23.9%`, `SquarefreeFaces` `-0.6%`, `QuotientInterior` `-5.1%`) with **100% lossless byte/JSONL round-trip** and **100% exact 3-bit Golay error recovery** (`436,374` total flipped bits across `145,458` tokens).
   - **Yet unseen transfer did NOT emerge:**
     - On unseen `app_dag` (`unseen_all_wilson`), `true` still **won against the pooled marginal-preserving shuffle on 0/5 seeds** on both modules (`SquarefreeFaces`: `27.52%` vs. `31.00%`, `Δ = -3.48% ± 0.96%`; `QuotientInterior`: `26.73%` vs. `28.52%`, `Δ = -1.79% ± 0.83%`).
     - On unseen `binder_dag` (`unseen_all_wilson`), `true` still **lost to `within_binder_shuffled`** on both modules (`SquarefreeFaces`: `22.92%` vs. `29.17%`, `Δ = -6.25% ± 6.91%`, `1/5` seeds; `QuotientInterior`: `24.80%` vs. `36.80%`, `Δ = -12.00% ± 6.93%`, `0/5` seeds).
   - **Interpretation.** Fixing the boundaries alone did not produce a transfer advantage for this static mapping.

---

## 2. Part 1: Within-Relation `binder_dag` Shuffle (Installed BPE)

All paired differences are `Δ = true − control` across the 5 matched seeds (`1214..1218`). Positive `Δ u_oct%` / `Δ w_oct%` favors `true`; negative `Δ u_mean` favors `true`.

### 2.1 `binder_dag` (Installed BPE)

| Module & Split | Pairs (uniq / wt) | `orig` u_oct% | `true` u_oct% | `within_shuf` u_oct% | `pooled_shuf` u_oct% | Paired `Δ(true − within)` u_oct% (wins) | Paired `Δ(true − within)` w_oct% (wins) | Paired `Δ(true − within)` u_mean (wins) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Wilson** `all` (train) | 338 / 1,296 | 24.26% | 61.18% | 51.54% | 39.82% | **+9.64 ± 2.43%** (5/5) | +15.10% (5/5) | **-0.4355** (5/5) |
| **Squarefree** `all` | 321 / 1,413 | 22.43% | 46.85% | 45.05% | 33.89% | +1.81 ± 2.25% (4/5) | — | -0.0374 (2/5) |
| **Squarefree** `unseen_all_wilson` | 163 / 374 | 19.63% | 30.43% | **30.43%** | 23.31% | **+0.00 ± 6.49%** (3/5) | **-4.39 ± 7.76%** (1/5) | +0.0589 (3/5) |
| **Squarefree** `unseen_both_ep_seen` | 110 / 281 | 23.64% | 37.09% | **36.91%** | 28.36% | +0.18 ± 8.14% (3/5) | **-4.98 ± 9.34%** (2/5) | +0.0000 (3/5) |
| **Squarefree** `unseen_≥1_ep_unseen` | 53 / 93 | 11.32% | 16.60% | 16.98% | 12.83% | -0.38 ± 6.17% (1/5) | — | +0.1811 (2/5) |
| **Quotient** `all` | 336 / 1,006 | 21.73% | 45.00% | 45.24% | 31.79% | -0.24 ± 3.38% (2/5) | — | +0.0619 (2/5) |
| **Quotient** `unseen_all_wilson` | 169 / 298 | 18.93% | 24.73% | **31.36%** | 20.71% | **-6.63 ± 4.53%** (0/5) | **-8.86 ± 8.31%** (0/5) | **+0.3834** (0/5) |
| **Quotient** `unseen_both_ep_seen` | 85 / 141 | 21.18% | 34.59% | **44.71%** | 29.18% | **-10.12 ± 5.56%** (0/5) | **-15.46 ± 12.24%** (0/5) | **+0.5365** (0/5) |
| **Quotient** `unseen_≥1_ep_unseen` | 84 / 157 | 16.67% | 14.76% | 17.86% | 12.14% | -3.10 ± 4.00% (1/5) | — | +0.2286 (1/5) |

- **Sanity check on held-fixed `app_dag`:** `Δ(true − within_shuf)` on `app_dag` is `−0.02% ± 0.50%` (Wilson), `+0.19% ± 0.86%` (Squarefree unseen), and `−0.09% ± 0.38%` (Quotient unseen), confirming `app_dag` was held cleanly invariant.
- **Mechanism:** `true` beats `within_binder_shuffled` by `+9.64%` (`5/5` seeds) on Wilson training edges because it packs *specific* Wilson `(binder, bvar)` pairs tightly. On unseen pairs, `within_binder_shuffled` packs the *entire bipartite class* of frequent binders near frequent `bvar`s, matching or beating `true` on both evaluation modules.

---

## 3. Part 2: Node-Aligned vs. BPE 4096-ID Ablation (Scratch)

### 3.1 Tokenization, Boundary Crossings, and Lossless Codec Verification

| Module | Installed BPE tokens | Node-Aligned tokens (Δ%) | `app` node-boundary crossings (`fn`/`arg`) | `app` same-token collisions (`same_tok_pos`) | `app` self-pairs | Exact bytes & JSONL | 3-bit flips recovered / W4 rejected |
|---|---:|---:|---:|---:|---:|:---:|:---:|
| **WilsonMechanism** | 79,889 | 60,784 (-23.9%) | 22,461/23,046 → **0/0** | 197 → **0** | 884 → **2** | Exact | 182,352 / Yes |
| **SquarefreeFaces** | 34,655 | 34,462 (-0.6%) | 6,323/6,653 → **0/0** | 51 → **0** | 213 → **0** | Exact | 103,386 / Yes |
| **QuotientInterior** | 52,929 | 50,212 (-5.1%) | 13,962/14,214 → **0/0** | 72 → **0** | 444 → **2** | Exact | 150,636 / Yes |

### 3.2 Exploratory Transfer Under Node-Aligned 4096-ID Vocabulary

| Relation & Module (`unseen_all_wilson`) | Pairs (uniq / wt) | `orig` u_oct% | `true` u_oct% | `within_shuf` u_oct% | `pooled_shuf` u_oct% | Paired `Δ(true − pooled)` u_oct% (wins) | Paired `Δ(true − within)` u_oct% (wins) |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`app_dag` SquarefreeFaces** | 3,543 / 5,310 | 22.75% | 27.52% | 27.33% | **31.00%** | **-3.48 ± 0.96%** (0/5) | +0.19 ± 0.34% (3/5) |
| **`app_dag` QuotientInterior** | 8,234 / 11,400 | 22.10% | 26.73% | 26.62% | **28.52%** | **-1.79 ± 0.83%** (0/5) | +0.11 ± 0.19% (3/5) |
| **`binder_dag` SquarefreeFaces** | 48 / 113 | 18.75% | 22.92% | **29.17%** | 25.42% | -2.50 ± 9.48% (2/5) | **-6.25 ± 6.91%** (1/5) |
| **`binder_dag` QuotientInterior** | 25 / 62 | 16.00% | 24.80% | **36.80%** | 25.60% | -0.80 ± 12.46% (2/5) | **-12.00 ± 6.93%** (0/5) |

- Weighted `app_dag` (`unseen_all_wilson`) shows the exact same failure: `SquarefreeFaces` `27.02%` vs. pooled shuffle `31.15%` (`Δ = -4.13% ± 1.53%`, `0/5` seeds); `QuotientInterior` `27.21%` vs. `29.38%` (`Δ = -2.18% ± 0.95%`, `0/5` seeds).
- One genuine positive effect of node-aligned tokenization is **higher exact-pair overlap** (not unseen generalization): on `binder_dag`, `114/162` (`70.4%`) of `SquarefreeFaces` and `116/141` (`82.3%`) of `QuotientInterior` unique pairs were already seen in Wilson (vs. `~50%` under installed BPE), because clean node tokens stop splitting identical `binder`/`bvar` nodes into distinct boundary-artifact IDs. On `all` `binder_dag`, that lifts `true` to `56.05%` (`SquarefreeFaces`) and `63.26%` (`QuotientInterior`). But on the **unseen** pairs, `true` still loses to the marginal-preserving shuffles.

---

## 4. Three-Level Distinction (Summary)

| Level | Supported by Evidence? | Exact Finding |
|---|:---:|---|
| **Syntactic-class recognition** | **Yes (coarse)** | Both `true` and `within_binder_shuffled` place binder-class tokens near `bvar`-class tokens (`+7%` to `+29%` above pooled shuffle on `all` / installed-BPE unseen). |
| **Specific relational transfer** | **No (refuted on both vocabularies)** | On unseen pairs, `true` fails to beat `within_binder_shuffled` on `binder_dag` (`0/5`–`3/5`, negative on QuotientInterior and both node-aligned modules) and fails to beat `pooled_shuffled` on `app_dag` (`0/5` seeds on both modules in both vocabularies). |
| **Mathematical semantics** | **No** | A static bijection on 4096 G24 codewords packs recurring token marginals and coarse tag classes; it preserves exact 3-bit wire error correction without encoding mathematical meaning. |

---

## 5. Artifacts Created
- `tools/iris-golay/run_followup_ablation.py`
- `tools/iris-golay/followup_results.json`
- `tools/iris-golay/FOLLOWUP_REPORT.md`
- `tools/iris-golay/scratch_node_aligned/node_aligned_merges.json`
- `tools/iris-golay/scratch_node_aligned/golay-map-node-aligned.json`
