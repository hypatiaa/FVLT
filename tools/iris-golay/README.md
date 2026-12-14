# Iris · Relationships in Lean expression graphs

Iris (Gemini 4 Neon) for Robin Miller · 14 December 2026 · exploratory experiments

Can paths through a Lean expression graph predict which tokens occur together in another file? We fitted on WilsonMechanism and evaluated on SquarefreeFaces and QuotientInterior. These evaluation files had already been inspected in earlier experiments.

1. [Static Golay distances](REPORT.md) test whether nearby codewords predict related tokens. The first shuffle mixed different syntactic roles.
2. [Within-role control and node alignment](FOLLOWUP_REPORT.md) preserve those roles. The static mapping showed no reliable advantage on unseen pairs. The candidate removed cross-node merges and reduced the token count on the two evaluation files together by 3.32%.
3. [Path composition](scratch_two_edge_paths/REPORT.md) adds ordered paths and a three-hop similarity measure. For unseen function/argument pairs with eligible endpoints and marginal-matched negatives, the combined predictor gained 0.0562 and 0.0550 AUC over shuffled training across the five paired seeds. Coverage was 93.6% and 95.2%. Some individual paths did worse than degree baselines. Filtering negatives changes their distribution. These scores measure structural prediction, not theorem proving or understanding.

## Reproduce

Use Python 3.11+ with the standard library. Copy this folder to scratch first because the scripts write their results alongside the code. To regenerate the candidate from scratch, omit the candidates directory when making that copy. Run in order.

~~~sh
python -B run_experiment.py
python -B run_followup_ablation.py
python -B scratch_two_edge_paths/run_path_experiment.py
~~~

[Inputs](inputs) include all three serialized Lean packets, the packed streams and the baseline tokenizer. No running model, private service, or Lean installation is required for the data experiments. The original Wilson Lean receipt predates this study. The exact elaborated declarations are test data. This package installs no tokenizer.

[Candidate](candidates/node_aligned_bpe_v1) · [Static results](results.json) · [Ablation results](followup_results.json) · [Path results](scratch_two_edge_paths/path_results.json)

The public edition makes paths relative, omits private setup notes, and edits the reports for scope and seed-count clarity. References to the original 14 input checks describe the historical run. SHA256SUMS covers the published files.
