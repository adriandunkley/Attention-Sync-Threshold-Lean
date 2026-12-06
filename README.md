# Three-point certificates for self-attention dynamics on the circle

Tokens on the circle that attract one another through `f_β(θ) = sin θ · exp(β cos θ)`:

    x_i' = -(1/n) Σ_j f_β(x_i - x_j),   i = 1, …, n.

This is the self-attention model of Geshkovski, Letrouit, Polyanskiy and Rigollet on the
circle, and for `β = 0` the Kuramoto model with identical oscillators. Polyanskiy, Rigollet and
Yao (arXiv:2507.22857) proved that almost every start synchronizes for `β ≥ -0.16` and that
this fails for `β < -2/3`. The interval in between was open.

**Result and status.** The three-cluster theorem and conditional certificate principle are expressed in Lean. The proposed all-population threshold `β > -2/3` depends on the certificate enclosures, which remain subject to exact-domain and directed-rounding verification. The prior result for `β ≥ -0.16` is independent. Independent Lean replay is tracked in [GitHub Actions](https://github.com/adriandunkley/Attention-Sync-Threshold-Lean/actions).

Paper: [`paper/main.pdf`](paper/main.pdf).

![Research overview](figures/repository-banner.svg)

See [prepublication review](REVIEW.md) for completed checks, the failed original numerical rerun and separate fallback, and remaining obligations.

## What is proved, and how

| part | statement | status |
|------|-----------|--------|
| three clusters | for `β > -2/3`, every stationary state of three distinct clusters with positive masses has a negative stiffness direction; the equal triangle is sharp at `-2/3` | Lean 4 |
| certificate principle | if the kernel is nonpositive everywhere and vanishes only at coincidence (or has a strictly positive certified margin), every nonsynchronised stationary state is linearly unstable, for all `n` | Lean 4 |
| certificates exist | 11 candidate kernels with at most three sine harmonics cover `(-2/3, 4]` | floating-point checks by two programs; exact enclosure and coverage verification outstanding |
| synchronization | almost every start converges if the certificate claim holds | conditional on enclosures and cited gradient-flow results |

At the threshold the kernel is `K0(θ) = -(13/9)(sin θ + sin 2θ) + (17/18) sin 3θ`.

The Lean development has 58 theorems in 947 lines. The static source audit found all 58 matching axiom-audit entries and no unproved placeholders or added axioms. See [GitHub Actions](https://github.com/adriandunkley/Attention-Sync-Threshold-Lean/actions) for current kernel build status.

```lean
theorem three_cluster {β : ℝ} {w x : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) (h01 : x 0 < x 1)
    (h12 : x 1 < x 2) (h20 : x 2 < x 0 + 2 * π) (hs : IsStationary β w x)
    (hβ : -2 / 3 < β) : ∃ i, stiffness β w x i < 0

theorem unstable_of_strict_certificate {β : ℝ} {w x : Fin n → ℝ} {K : ℝ → ℝ}
    (hw : ∀ i, 0 < w i) (hs : IsStationary β w x) (hK : ∀ p q r, kernel K β p q r ≤ 0)
    (hK0 : ∀ p q r, kernel K β p q r = 0 → cos (p - q) = 1) {i j : Fin n}
    (hij : cos (x i - x j) < 1) :
    form β w x (fun i => sin (x i)) < 0 ∨ form β w x (fun i => cos (x i)) < 0
```

## Layout

* `Attention/Basic.lean`: forces, stationarity, stiffness, the linearized form.
* `Attention/Algebra.lean`: the half-angle inequality.
* `Attention/Three.lean`: two and three clusters, the equilateral triangle.
* `Attention/Certificate.lean`: the three-point identity and its consequences.
* `certificates/certificates.json`: the frozen table of kernels (SHA-256 alongside).
* `validation/certificate.py`: LP builder and vectorized interval verifier (development).
* `validation/recount.py`: independent interval verifier; imports nothing from this repository.
* `validation/symbolic_check.py`, `validation/numerical_check.py`: identities, stationary
  states, dynamics, controls with broken twins.
* `validation/make_numbers.py`, `validation/check_text.py`: every number in the paper is
  generated from `results/`; the check fails on a hand-typed one.
* `bootloops/`: the claim register (hashed before the confirmatory runs), the log of
  amendments and runs, and the final status of each claim.

## Reproduce

```
lake exe cache get && lake build          # Lean proofs and the axiom audit
cd validation
pip install -r requirements.txt
python symbolic_check.py                  # 27 identities
python recount.py ../certificates/certificates.json ../results/recount.json
python numerical_check.py                 # original script; may fail on a singular Newton matrix
python make_numbers.py && python check_text.py
```

Run the numerical scripts in a disposable checkout: they write result files and figures. The CI workflow retries only the documented singular-matrix failure with the separate `review/numerical_check_fallback.py`; all other failures remain failures. The review logs record the original failure and successful fallback. The original archived results and certificate files are not replaced.

The original `bootloops/STATUS.md` is a historical claim register; its C4 closure is superseded by the conditional status in [REVIEW.md](REVIEW.md).

## Limits

The interval verification runs in double precision with outward padding and is not formalized. Its transcendental enclosures, exact-domain coverage and rounding must be independently certified. See REVIEW.md. The endpoint `β = -2/3` is undecided. For `β > 4` the paper relies on the earlier
theorem. See `bootloops/STATUS.md` for the full list of what is open.

## Licence

Apache 2.0.
