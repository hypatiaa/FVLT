# JEPA signed-v2.2

JEPA now has an opt-in typed protocol. No extra server or neural model is needed. Older free-text trials remain attestations. Their audit, score and receipt bytes stay readable. Finish in-progress legacy trials with their original code before switching because they pin source hashes. Never mix databases across trust boundaries.

## General example

Use a fresh private FVLT_JEPA_DB and standard MCP tools/call with name JEPA. Save returned trial t. Each row below gives the arguments object. Replace t, f, h and digest with the real returned strings or SHA-256. The evidence string is exact UTF-8 with no added line ending. Compute its digest with hashlib.sha256(evidence.encode("utf-8")).hexdigest().

1. `{"operation":"mask","contract":{"kind":"sample-sum/v2","family":"example","xs":[3],"limit":300000}}`
2. `{"operation":"predict","trial":"t","recipe":{"model":"fixed","rows":[[1]],"assumptions":"one positive excess"}}`
3. `{"operation":"fidelity","trial":"t"}` returns receipt f after recomputation.
4. `{"operation":"freeze","trial":"t","fidelity_receipt":"f"}` returns receipt h.
5. `{"operation":"reveal","trial":"t","commitment":"h","evidence":"{\"cases\":[{\"X\":3,\"samples\":[1,1,-1]}]}","evidence_sha256":"digest"}`
6. Use score, audit and replay with trial t. Replay reruns the frozen forecast and, after reveal, evidence reconstruction. The primary forecast is correct but 1/3 exceeds 300000 ppm. This tests an upper bound independently of accuracy.

Each sample is −1, 0 or +1. X is the sample count. V is the sum. The witness is [V] per X. Up to eight sorted distinct cutoffs, each 1–256, sum at most 512. Family is a lowercase ID, starting with a letter, then letters, digits or hyphens, up to 48 characters. Use the same family ID for all related trials.

## Learning and leakage

The recipe `{"model":"knn3","training":["prior-id-a","prior-id-b"],"assumptions":"local smoothness in X"}` fits a nonparametric nearest-neighbor regressor to identified verified reveals in the same SQLite ledger. Baseline recipe uses model baseline and assumptions only. Fixed forecasts preserve their literal integer inputs. No model-generated source is executed.

Training IDs must be complete before the new mask, chain-valid, source-compatible and use the same feature contract. Reject the current trial, overlapping cutoffs and repeated families, including across training sets. One to sixteen IDs. Abstain without a prediction event below three points or two training families. Neighbor order uses distance in X then smaller X. Average the three signed V/N and mass/N ratios with equal weights. Scale by the new N, round ties to even and project into the declared mass inequalities. The frozen record includes the feature rows [X,N,P], training and reveal IDs, evidence digests, neighbor cutoffs, constants, rules, assumptions, outputs and version. No automatic history scan, gradient training or claim of out-of-sample improvement. The toy test reverses predictions by changing history, then reveals the same held-out examples. Training selection, family labels and prior human access remain external risks.

## Retrospective wheel50/v2

Use `{"kind":"wheel50/v2","family":"historical","xs":[1200000,6000000],"limit":1000}`. Each X ranges from 120 to 6000000, sum at most 8000000. Every X has both (y,q)=(13,17),(23,29). The coprime-six squarefree population N on (X/2,X] and prime count P are public arithmetic features. Supply [V,A13,C17,A23,C29] per X for fixed recipes. N = A13 ≥ C17 ≥ A23 ≥ C29 ≥ max(P, |V|). Each q merge identifies m and qm because endpoints are squarefree. Thus C17 is the mass at wheel 17. Merging 19 and then 23 cannot increase the sum of absolute masses. The same reasoning gives C29 at wheel 29. Band primes exceed 29 and remain singleton fibres since doubling them exceeds X. Fixed predictions must satisfy the whole chain. For kNN, round all three estimated masses with ties to even, then clamp each from left to right between max(P, |V|) and the preceding mass. At y=13 the multiplier layers [1],[5,13],[35,143],[385,1001],[5005] are separated by more than a factor of two, forcing A13=N. These constraints check necessary identities and ranges. They cannot certify feasibility of every count assignment.

Operation validate takes contract, rows and values. Each wheel expands to [A/N,P/A,C/A,|V|/N] in nearest integer ppm. The same N,P,V drive both wheels. No independently rounded products are compared for exact equality. Shape is 8 times the number of cutoffs. Typed predict derives this vector internally. The baseline assumes zero signed excess, no savings and uses the measured public prime count. Evidence is JSON text with cases in cutoff then wheel order. Required case fields are X,y,q,N_band,A_abs,P_fib,C_q,V_X. Optional ppm is checked. Other historical fields are ignored. Reproduction independently sieves the interval, groups signed terms by n/gcd(n,y!), then combines disjoint q pairs. Signed primary is V/N in ppm once per X. Controls and diagnostic errors are separate. The bound checks |V|/N against the frozen limit before rounding. Worst excess is an exact nonnegative rational in ppm.

## Trust and replay

The chain checks event digests. The evidence digest checks supplied UTF-8 bytes. Reproduction checks declared fields only. Neither authenticates the supplier or proves blinding. D50 is retrospective. Samples are input data, not independently observed events. Treat database access as trusted. No caller filenames, URLs, plugins or programs are accepted. 18000 evidence bytes within the existing 24000-character serialized request cap. Isolated predictor mode retains mask and reveal restrictions. Legacy free text is outside typed guarantees. Finite controls do not establish cancellation.

On a fresh extraction run python -B check_install.py, python -B test_typed.py, python -B test_jepa.py and python -B test_orbit.py. The typed test uses temporary storage. An auditor can pass a local copy of the original D50 evidence as the test script's only argument. Only the test harness opens that file. Never put production ledgers in the distribution.
