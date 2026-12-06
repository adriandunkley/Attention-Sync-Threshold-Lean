# Status of the registered claims

Register: `REGISTER.md` (SHA-256 in `register.sha256`). Amendments and run records: `LOG.md`.

| id | status | evidence |
|----|--------|----------|
| C1 | CLOSED | `Attention.three_cluster`, `Attention.rhoAngle_sum_neg`, `Attention.rho_sum_neg`; standard axioms only (`Audit.lean`) |
| C2 | CLOSED | `Attention.two_cluster`, `Attention.triangle_stationary`, `Attention.triangle_stable_iff` |
| C3 | CLOSED | `Attention.sum_kernel`, `Attention.harmonic_bound`, `Attention.unstable_of_certificate`, `Attention.unstable_of_strict_certificate` |
| C4 | CLOSED, as widened by amendment A1 to the range (-2/3, 4] | 11 frozen certificates; the independent recount passed on its single run (`results/recount.json`) |
| C4s | subsumed by A1 | the range reached is (-2/3, 4], beyond the stretch target |
| C5 | CLOSED | 1,998 stationary states, all with T1 < 0 and a negative Hessian eigenvalue (`results/numerical.json`) |
| C6 | CLOSED | least slack nonnegative at every beta; the bound is attained at beta = -0.66 by the equal triangle |
| C7 | CLOSED after amendment A3 | first run FAILED for n = 6, 9 (the search did not find the state); the state is now built directly and is stable |
| C8 | CLOSED | n = 9, beta = -0.66: D = 0.109 > 0 with lowest Hessian eigenvalue -2.49 |
| C9 | CLOSED | all 32 runs synchronize; the start near the triangle at beta = -0.70 stays there |
| K1 | PASS | five broken twins rejected |
| K2 | PASS | LP margin -0.071 on [-0.70, -0.69], no kernel returned |
| K3 | PASS | 0 of 20,000 points outside the enclosures; the twin with a dropped term is caught 11,126 times |
| K4 | PASS | antipodal states and the n = 3 triangle recovered; planted configuration rejected |
| K5 | PASS | `validation/check_text.py`: no hand-typed result number; planted twin caught |

## OPEN

* The endpoint beta = -2/3 itself. The equal triangle is degenerate there and the linear test says nothing.
* A formal proof of the interval-arithmetic step. Theorem "certificates exist" is computer-assisted, with two independent implementations in double precision and outward rounding or padding; neither is verified in a proof assistant.
* beta > 4. Not covered by the certificates; the paper cites Polyanskiy, Rigollet and Yao (arXiv:2507.22857) for beta >= -0.16.
* The normalized self-attention dynamics. Not treated.
* A proof of the three-point inequality by hand. Not found.
