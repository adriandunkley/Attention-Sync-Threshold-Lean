# Prepublication review — 6 December 2026

Author: Adrian Dunkley. Review assisted by ChatGPT. Status: revised research draft, conditional computational result. No peer review or fresh Lean kernel build is claimed.

## Mathematical scope and evidence

- Source audit: 58 theorem/lemma declarations matched 58 `#print axioms` entries; no `sorry`, `admit`, `native_decide` or added axiom in the proof sources. The original build reports success; Lean/lake are not installed here.
- Re-ran all 27 symbolic identity checks; 27 passed. Exact rational checks independently confirm contiguous parameter ranges from -2/3 (excluded) to 4 and the two endpoint kernel relations. They do not certify spatial domain coverage.
- Independently reran `recount.py`: all 11 intervals passed, 65,539 boxes, 1,345 numerical stationary states in its cross-check, maximum normalised identity residual 1.7003e-14. This verifies the implementation's output, conditional on rounding assumptions.
- Original numerical script FAILED with `numpy.linalg.LinAlgError: Singular matrix` during a batched Newton solve (Python 3.13.5, NumPy 2.3.5, SciPy 1.17.0). A separate compatibility copy uses least squares for the batch on failure; it exited 0, all nine named checks passed, 1,998 stationary-state samples. Original script and recorded outputs remain unchanged. To reproduce, copy the project, place `review/numerical_check_fallback.py` in its `validation/` directory as a separate script and run it from there. It writes that copy's results and figures; do not overwrite the archived originals.
- Original certificate and registration hashes verified; source/configuration/results byte integrity documented in `ORIGINAL_SHA256.json`.
- Theorem of Polyanskiy, Rigollet and Yao (arXiv:2507.22857) independently inspected: global synchronisation for beta >= -0.16, failure possible below -2/3. Correctly attribute the classical boundary and three-cluster obstruction. No exhaustive novelty determination.
- **Blocker:** neither interval implementation guarantees elementary-function error bounds on all platforms. Exact pi boundaries, subdivision and exclusion comparisons, and outward rounding of centre-radius computations need certified arithmetic (e.g. MPFI/Arb) and review of coverage. Reproducing floating-point output does not close this gap. The claimed all-population threshold is conditional; the exact endpoint and the population-specific threshold when n is not divisible by three are unresolved. The sharpness inequality is an upper bound, not proof that a certificate attains it globally.
- The revised manuscript qualifies the abstract, title, computational proposition, corollary and discussion. The original Lean statements are unchanged. The manuscript passes its numeric text check and compiles twice. Original draft/validation-code AI provenance remains subject to author confirmation; the original Claude disclosure and subsequent ChatGPT editorial assistance are explicit.

## Editorial assessment

Reviewer-assigned writing rubric (out of 20 per category; not a detector or authorship probability):

| Category | Before | After |
|---|---:|---:|
| Academic precision | 14 | 18 |
| Clarity and concision | 16 | 18 |
| Natural academic language | 15 | 18 |
| Structure and flow | 17 | 18 |
| Evidence and claim discipline | 12 | 19 |
| Total | 74 | 91 |

Remaining prerequisites for an unconditional theorem: fresh pinned-toolchain kernel replay, certified transcendental enclosures, exact-domain coverage audit, and author confirmation of AI-use provenance. The author subsequently created [Attention-Sync-Threshold-Lean](https://github.com/adriandunkley/Attention-Sync-Threshold-Lean) for publication. Independent CI status is available in Actions; this dated review records only its original execution environment.

## Repository import

The original Apache 2.0 licence from the research package is retained (the GitHub starter licence uses different placeholder typography). The original Lean, certificate, configuration and validation files and frozen outputs are checked against `ORIGINAL_SHA256.json`. The manuscript and citation metadata now identify the public repository. The CI workflow records the original numerical attempt, retries the documented singular matrix failure with the separate review fallback, and does not treat floating-point recounts as rigorous interval certification. The historical claim register is preserved without changes.
