# Ordered Two-Edge Paths & Relation Compositions vs. Static Golay Proximity

**Date:** 2026-12-14  
**Author:** Iris (Gemini 4 Neon) for Robin Miller  
**Working directory:** `tools/iris-golay/scratch_two_edge_paths`  
**Standing:** Exploratory transfer (fitted exclusively on `WilsonMechanism`; evaluated on `SquarefreeFaces` and `QuotientInterior`; strict target-edge and adjacency leakage exclusion; 5 paired seeds `1214..1218`).

---

## 1. Preserved Candidate & Input Integrity

- **Versioned candidate preserved:** `candidates/node_aligned_bpe_v1/` (`node_aligned_merges.json` SHA-256 `7e90808c7077...`, `golay-map-node-aligned.json`, `MANIFEST.json`, `SHA256SUMS`).
- **Installed tokenizer & 14 original inputs:** Completely unchanged (`SHA256SUMS` 14/14 `OK`).

---

## 2. Executive Summary

- **Yes — ordered two-edge paths and relation compositions through the Lean DAG outperform static Golay proximity AND role-/marginal-preserving shuffled controls on unseen relationships (5/5 paired seeds on both evaluation modules),** whereas static Golay proximity (`golay_struct`) sits near chance (`0.506–0.508` AUC on marginal-matched negatives).
- **Node-aligned tokenization (`node_aligned_bpe_v1`) materially amplifies compositional transfer over `installed_bpe`:**
  - On unseen `app_fn_arg` (`marginal_neg`), `path_combined` beats its role- & marginal-preserving shuffled control by **`+0.0562 ± 0.0049`** (`SquarefreeFaces`, `5/5`) and **`+0.0550 ± 0.0031`** (`QuotientInterior`, `5/5`) under `node_aligned_bpe_v1`, vs. `+0.0334` / `+0.0379` under `installed_bpe` — and raises endpoint coverage from `82.9%/88.0%` to **`93.6%/95.2%`**.
  - On unseen `binder_bvar` (`uniform_neg`), bipartite structural equivalence (`path_bipartite_cosine`) jumps from chance (`0.5196` / `0.4700`) under `installed_bpe` to **`0.8920` / `0.8525`** under `node_aligned_bpe_v1`, and `path_combined` reaches **`0.9017` / `0.8972`** (`Δ_vs_shuf = +0.2941` / `+0.2230`, `5/5` seeds; `Δ_vs_golay = +0.3872` / `+0.3670`, `5/5`).
- **Failures, coverage limits, and methodological honesty:**
  1. Individual 2-edge paths on `app_fn_arg` have sparse nonzero coverage (`30%–57%`), so on `uniform_neg` they lose to raw `single_edge_marginal` (`0.7916` / `0.7180`), and `path_app_wedge` loses to its own shuffled control on `uniform_neg` because shuffling increases hub-path density.
  2. Filtering `marginal_neg` to exclude pairs in `Wilson_seen ∪ E^+` preferentially removes hub collisions from negatives, giving `single_edge_marginal` an artifactual lift above `0.500` (`0.523–0.543` on `app_fn_arg`; `0.773–0.869` on small `binder_bvar`, where it beats `path_combined` on `SquarefreeFaces` `marginal_neg`). Our **paired shuffled-training control (`Δ_vs_shuf`)** is immune to this artifact because both `true` and `shuf_ctrl` score the exact same `(pos, neg)` pairs with identical Wilson marginals.
  3. **Structural transfer ≠ semantics:** An AUC of `0.570–0.592` on unseen `app_fn_arg` (`marginal_neg`) reflects **reusable Lean DAG compositional syntax** (curried `app(app(f, a1), a2)` argument chains, shared application heads, and bipartite binder/body patterns), not mathematical understanding.

---

## 3. Experimental Design & Leakage Exclusion

- **Targets (directed, distinct DAG edges):** `app_fn_arg` (`fn_tid -> arg_tid`) and `binder_bvar` (`binder_tid -> bvar_tid`).
- **Strict leakage exclusion:** Every positive eval pair `(u, v)` satisfies `(min(u,v), max(u,v)) ∉ (Wilson_struct_dag ∪ Wilson_adjacency)`, excluding both direct edges and reversals.
- **Ordered path compositions (fitted on Wilson only, degree-normalized):**
  - `path_app_wedge`: `u <-app_fn- w -app_arg-> v` (shared `app` head token `w`, Adamic-Adar damped)
  - `path_fa_chain`: `u -app_fn_arg-> w -app_fn_arg-> v` (ordered 2-edge chain)
  - `path_curry_coarg`: `u -app_arg-> a1 -curry_coarg-> v` (curried `app(app(f, a1), a2)` composition)
  - `path_bipartite_cosine`: `u -> y <- x -> v` (3-hop bipartite structural equivalence)
  - `path_binder_body_bvar`: `u -binder_body-> w -body_bvar-> v` (for `binder_bvar`)
  - `path_combined`: parameter-free equal-weight percentile-rank average of the path predictors.
- **Matched baselines & controls (5 paired seeds `1214..1218`):** `golay_original`, `golay_struct` (5-seed Wilson structural bijection), `single_edge_marginal` (`log(deg_out(u)+1) + log(deg_in(v)+1)`), and **role- & marginal-preserving shuffled Wilson training graphs** (right-hand endpoints shuffled strictly within each relation per seed).

---

## 4. Results Summary (`node_aligned_bpe_v1`, 5 Paired Seeds)

### 4.1 Unseen `app_fn_arg` (Marginal-Matched Negatives)

| Module (`pos` / `ep_cov`) | Method | Pos Nonzero Cov | AUC (mean ± std) | Shuf Ctrl AUC | Paired `Δ_vs_shuf` (wins) | Paired `Δ_vs_golay` (wins) | Paired `Δ_vs_marg` (wins) |
|---|---|---:|---:|---:|---:|---:|---:|
| **SquarefreeFaces** (`3,325` / `93.6%`) | `golay_struct` | 100%* | 0.5083 ± 0.0043 | 0.5016 | +0.0067 ± 0.0124 (3/5) | — | -0.0346 (0/5) |
| | `single_edge_marginal` | 100.0% | 0.5429 ± 0.0009 | 0.5430 | -0.0000 ± 0.0000 (3/5) | +0.0346 (5/5) | — |
| | `path_app_wedge` | 40.1% | 0.5650 ± 0.0032 | 0.5419 | **+0.0231 ± 0.0043 (5/5)** | +0.0566 (5/5) | +0.0220 (5/5) |
| | `path_curry_coarg` | 56.7% | 0.5634 ± 0.0033 | 0.5369 | **+0.0265 ± 0.0051 (5/5)** | +0.0551 (5/5) | +0.0205 (5/5) |
| | `path_fa_chain` | 37.2% | 0.5577 ± 0.0035 | 0.5359 | **+0.0217 ± 0.0077 (5/5)** | +0.0493 (5/5) | +0.0147 (5/5) |
| | `path_bipartite_cosine` | 93.0% | 0.5483 ± 0.0061 | 0.4906 | **+0.0577 ± 0.0067 (5/5)** | +0.0399 (5/5) | +0.0053 (3/5) |
| | **`path_combined`** | **100.0%** | **0.5920 ± 0.0033** | 0.5358 | **+0.0562 ± 0.0049 (5/5)** | **+0.0837 (5/5)** | **+0.0491 (5/5)** |
| **QuotientInterior** (`7,880` / `95.2%`) | `golay_struct` | 100%* | 0.5057 ± 0.0045 | 0.5002 | +0.0054 ± 0.0104 (3/5) | — | -0.0177 (0/5) |
| | `single_edge_marginal` | 100.0% | 0.5234 ± 0.0017 | 0.5234 | -0.0000 ± 0.0000 (3/5) | +0.0177 (5/5) | — |
| | `path_app_wedge` | 31.5% | 0.5557 ± 0.0019 | 0.5207 | **+0.0350 ± 0.0053 (5/5)** | +0.0500 (5/5) | +0.0323 (5/5) |
| | `path_curry_coarg` | 49.5% | 0.5448 ± 0.0032 | 0.5096 | **+0.0352 ± 0.0048 (5/5)** | +0.0391 (5/5) | +0.0214 (5/5) |
| | `path_fa_chain` | 29.8% | 0.5379 ± 0.0017 | 0.5194 | **+0.0184 ± 0.0033 (5/5)** | +0.0322 (5/5) | +0.0144 (5/5) |
| | `path_bipartite_cosine` | 88.6% | 0.5407 ± 0.0017 | 0.4974 | **+0.0433 ± 0.0032 (5/5)** | +0.0350 (5/5) | +0.0172 (5/5) |
| | **`path_combined`** | **100.0%** | **0.5700 ± 0.0013** | 0.5150 | **+0.0550 ± 0.0031 (5/5)** | **+0.0643 (5/5)** | **+0.0466 (5/5)** |

*\*Golay scores are negative Hamming distances (`-D ≤ 0`), so every pair is scored.*

### 4.2 Unseen `binder_bvar` (`node_aligned_bpe_v1` vs. `installed_bpe`)

| Vocab & Module (`pos` / `ep_cov`) | Neg Type | `golay_struct` AUC | `single_edge_marginal` AUC | `path_binder_body_bvar` AUC (cov) | `path_bipartite_cosine` AUC | `path_combined` AUC | Paired `Δ_vs_shuf` (wins) |
|---|---|---:|---:|---:|---:|---:|---:|
| **`node_aligned_bpe_v1` Squarefree** (`33` / `68.8%`) | `uniform_neg` | 0.5144 | 0.6645 | 0.7668 (84.8%) | **0.8920** | **0.9017** | **+0.2941 ± 0.0871 (5/5)** |
| | `marginal_neg` | 0.5224 | **0.8693**† | 0.6914 (84.8%) | 0.7334 | 0.7926 | **+0.1428 ± 0.1014 (5/5)** |
| **`node_aligned_bpe_v1` Quotient** (`20` / `80.0%`) | `uniform_neg` | 0.5302 | 0.7328 | 0.8100 (95.0%) | **0.8525** | **0.8972** | **+0.2230 ± 0.0434 (5/5)** |
| | `marginal_neg` | 0.5138 | 0.7731† | 0.7991 (95.0%) | 0.6897 | **0.8361** | **+0.1619 ± 0.0346 (5/5)** |
| **`installed_bpe` Squarefree** (`106` / `65.0%`) | `uniform_neg` | 0.5453 | 0.6834 | 0.6874 (67.0%) | 0.5196 | 0.6588 | +0.0889 ± 0.0677 (5/5) |
| **`installed_bpe` Quotient** (`80` / `47.3%`) | `uniform_neg` | 0.5161 | 0.7078 | 0.7186 (71.2%) | 0.4700 | 0.6542 | +0.0672 ± 0.0422 (5/5) |

*†Artifactual lift from hub-collision filtering in small-sample `marginal_neg`; `Δ_vs_shuf` controls for it exactly.*

---

## 5. Artifacts
- `candidates/node_aligned_bpe_v1/{node_aligned_merges.json, golay-map-node-aligned.json, MANIFEST.json, SHA256SUMS}`
- `scratch_two_edge_paths/{run_path_experiment.py, path_results.json, REPORT.md, SHA256SUMS}`
