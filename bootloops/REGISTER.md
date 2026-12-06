# BootLoops claim register

Project: synchronization threshold of self-attention dynamics on the circle.
Model: `x_i' = - sum_j w_j f(x_i - x_j)`, `f(t) = sin(t) exp(beta cos t)`.
Registered: 2026-12-06 (UTC). This file is hashed (SHA-256) into `register.sha256` before any
confirmatory run. Later changes go to `LOG.md` with a timestamp; this file is not edited.

## What was already known when this was written (development, not evidence)

* Scouting scans (multi-start Newton, n = 3..10) found no stationary state with T1 >= 0 for
  beta > -2/3, and a state with positive Laplacian sum D at n = 9.
* A pen-and-paper proof of the three-cluster inequality; its Lean formalization compiles.
* A linear programme on a grid finds an odd trigonometric polynomial K whose three-point kernel
  is negative; a first interval-arithmetic verifier accepted it on five narrow beta intervals
  between -0.66 and -0.29.

Everything below is to be tested after the hash is taken.

## Claims

| id | claim | how it is closed |
|----|-------|------------------|
| C1 | For beta > -2/3 every stationary state of three clusters at distinct points, with any positive masses, has a cluster of negative stiffness. | Lean proof, standard axioms only |
| C2 | A stationary state of two clusters is antipodal and unstable for every beta. The equilateral triangle with equal masses is stationary, and its linearized form is nonnegative iff beta <= -2/3. | Lean proof |
| C3 | Certificate principle: if a function K makes the three-point kernel <= -eps * spread3 for all triples, then at every stationary state, for any number of clusters, mass * T1 <= -(eps/2) * mass * spread, and an unstable direction exists when the state is not synchronized. | Lean proof |
| C4 | For every beta in [-0.66, -0.16] such a K exists: a finite list of beta intervals covering [-0.66, -0.16], each with an explicit trigonometric polynomial K for which S < 0 on the gap simplex minus its vertices and the Hessian of S is negative definite near the vertex. | certificates frozen and hashed; then verified once by an independent interval-arithmetic recount that shares no code with the builder |
| C4s | Stretch: the same on a wider range, lower end -0.666 and upper end 1. | as C4; reported as reached or not reached |
| C5 | Fresh seeds: every non-synchronized stationary point found for n = 3..12 and beta in {-0.66, -0.6, -0.5, -0.4, -0.25, 0, 0.5, 1} has T1 < 0 and a Hessian with a negative eigenvalue. | seeded multi-start search; any counterexample falsifies C4 as well |
| C6 | At those stationary points T1 <= -(eps/2)(M^2 - R^2), with eps the margin of the certificate for that beta, measured as -max S/delta on a fine grid. | numerical; a violation larger than 1e-9 relative falsifies |
| C7 | Below the threshold the claim fails as it should: at beta = -0.70 the equal three-cluster state (n = 3, 6, 9) is found and is stable (no positive Hessian eigenvalue transverse to rotation). | same search code as C5 |
| C8 | The Laplacian (single-cluster sum) test is not sufficient: there is a stationary state at n = 9, beta = -0.66, with D > 0 that is nevertheless unstable. | recomputed from a seeded search, checked by the recount |
| C9 | Simulated dynamics from random initial conditions synchronize at beta = -0.66 and -0.5 for n in {12, 48}; a start near the triangle stays there at beta = -0.70. | seeded integration |

## Controls (each must be seen to fail on a broken twin)

| id | control | broken twin that must be rejected |
|----|---------|-----------------------------------|
| K1 | the interval verifier accepts the frozen certificates | the same certificate with (a) k_1 halved, (b) all signs flipped, (c) beta interval shifted by -0.05: all rejected |
| K2 | certificates exist above the threshold | below it, on [-0.70, -0.69], the LP has no positive margin and the verifier rejects whatever kernel is returned |
| K3 | interval enclosures contain the true values | 20,000 random points per quantity lie inside their enclosures; a twin with one term of S dropped is caught by the same test |
| K4 | the stationary-point search finds what exists | it recovers the antipodal two-cluster states and, at beta = -0.70, the triangle; a planted non-stationary configuration is rejected by its residual |
| K5 | every number printed in the paper comes from a result file | the text check fails on a twin of the paper with one hand-typed number inserted |

## Independent recount

`validation/recount.py` imports nothing from this repository. It rebuilds the three-point kernel
from its definition as a sum over the six orderings of a triple (not from the gap formula),
carries its own scalar interval arithmetic with outward rounding by `math.nextafter`, and
re-verifies every frozen certificate. It also recomputes T1, the stationarity residual and the
three-point identity at stationary points it finds with its own solver.

## Locked loop

1. Development: certificates are built by LP on a grid, using the vectorized verifier as a
   development tool, including to decide where beta intervals are split.
2. Freeze: `certificates/certificates.json` is written and its SHA-256 recorded in `LOG.md`.
3. Test once: the recount runs on the frozen file. A failure is reported as a failure; the
   certificates are not patched after the fact without a logged amendment.

## Status vocabulary

CLOSED: the stated test passed. OPEN: not established. FAILED: the test ran and did not pass.
