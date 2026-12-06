"""Three-point certificates for the instability of non-synchronized stationary states.

Model:  x_i' = - sum_j w_j f(x_i - x_j),   f(t) = sin(t) exp(beta cos t).

For an odd trigonometric polynomial K(t) = sum_m k_m sin(m t) put, for gaps a, b, c >= 0 with
a + b + c = 2 pi,

    S(a, b, c) = sum_cyc [ 2 G(a) - K(a) (f(b) + f(c)) ],     G(t) = f'(t) (1 - cos t).

If S <= 0 on the gap simplex, with equality only at its vertices, then every stationary state
that is not synchronized has T1 = sum_ij w_i w_j G(x_i - x_j) < 0, so it is linearly unstable
(Lean: Attention.unstable_of_certificate).

This module (i) builds K by linear programming on a grid and (ii) verifies S < 0 on the whole
simplex, for every beta in an interval, by interval arithmetic: double precision, every
operation padded outwards.  Near the vertex the check is concavity (negative definite Hessian).
At the threshold beta = -2/3 the kernel also vanishes at the equilateral triple T and at the
edge point E = (0, 2pi/3, 4pi/3); `verify_endpoint` treats those by concavity at beta = -2/3
together with dS/dbeta < 0.
"""
from __future__ import annotations
import json, math, sys, time
import numpy as np
from scipy.optimize import linprog

TWO_PI = 2.0 * math.pi
SCALE = 2 ** 20          # coefficients are stored as integers k_m * SCALE (exact in binary)
PAD = 8e-16              # outward padding per operation (several ulp)

# ----------------------------------------------------------------------------- floating point
def f_(t, beta):   return np.sin(t) * np.exp(beta * np.cos(t))
def fp_(t, beta):  return np.exp(beta * np.cos(t)) * (np.cos(t) - beta * np.sin(t) ** 2)
def G_(t, beta):   return fp_(t, beta) * (1.0 - np.cos(t))

def lp_columns(a, b, beta, MK):
    """S = g0 + sum_m k_m col_m on points (a, b), c = 2 pi - a - b."""
    u = a + b
    fa, fb, fu = f_(a, beta), f_(b, beta), f_(u, beta)
    cols = [-np.sin(m * a) * (fb - fu) - np.sin(m * b) * (fa - fu) + np.sin(m * u) * (fa + fb)
            for m in range(1, MK + 1)]
    g0 = 2.0 * (G_(a, beta) + G_(b, beta) + G_(u, beta))
    delta = (1 - np.cos(a)) + (1 - np.cos(b)) + (1 - np.cos(u))
    return np.array(cols).T, g0, delta

def S_float(k, a, b, beta):
    A, g0, _ = lp_columns(a, b, beta, len(k))
    return A @ k + g0

def fundamental_grid(h):
    na, nb = int(round(TWO_PI / 3 / h)) + 1, int(round(math.pi / h)) + 1
    A, B = np.meshgrid(np.arange(na) * h, np.arange(nb) * h, indexing="ij")
    A, B = A.ravel(), B.ravel()
    keep = (A <= B + 1e-12) & (A + 2 * B <= TWO_PI + 1e-12) & (A + B > 1e-12)
    return A[keep], B[keep]

def build(beta0, beta1, MK=10, h=TWO_PI / 240, eta=0.5, frac=0.6, cap=40.0):
    """LP certificate for beta in [beta0, beta1]: returns integer coefficients and the LP margin."""
    a, b = fundamental_grid(h)
    rows, rhs, dl = [], [], []
    for beta in (beta0, beta1):
        A, g0, delta = lp_columns(a, b, beta, MK)
        rows.append(A); rhs.append(-g0); dl.append(delta)
    A = np.vstack(rows); rhs = np.concatenate(rhs); delta = np.concatenate(dl)
    slope = np.arange(1, MK + 1, dtype=float)[None, :]            # K'(0) = sum m k_m <= -(1+eta)
    # stage 1: largest margin
    A1 = np.vstack([np.hstack([A, delta[:, None]]), np.hstack([slope, [[0.0]]])])
    b1 = np.concatenate([rhs, [-(1 + eta)]])
    c1 = np.zeros(MK + 1); c1[-1] = -1
    r1 = linprog(c1, A_ub=A1, b_ub=b1, bounds=[(-cap, cap)] * MK + [(None, 5)], method="highs")
    if r1.status != 0 or r1.x[-1] <= 0:
        return None, (r1.x[-1] if r1.status == 0 else float("nan"))
    eps = frac * r1.x[-1]
    # stage 2: smoothest kernel with margin eps  (k = p - n, minimize sum m^2 (p + n))
    A2 = np.vstack([np.hstack([A, -A]), np.hstack([slope, -slope])])
    b2 = np.concatenate([rhs - eps * delta, [-(1 + eta)]])
    wgt = np.arange(1, MK + 1, dtype=float) ** 2
    r2 = linprog(np.concatenate([wgt, wgt]), A_ub=A2, b_ub=b2, bounds=[(0, cap)] * (2 * MK), method="highs")
    if r2.status != 0:
        return None, r1.x[-1]
    k = r2.x[:MK] - r2.x[MK:]
    return [int(round(v * SCALE)) for v in k], float(r1.x[-1])

# ----------------------------------------------------------------------------- interval arithmetic
class IV:
    __slots__ = ("lo", "hi")
    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

def _pad(lo, hi):
    return IV(lo - (np.abs(lo) * PAD + 1e-300), hi + (np.abs(hi) * PAD + 1e-300))
def iadd(x, y): return _pad(x.lo + y.lo, x.hi + y.hi)
def isub(x, y): return _pad(x.lo - y.hi, x.hi - y.lo)
def imul(x, y):
    p1, p2, p3, p4 = x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi
    return _pad(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)),
                np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)))
def iscal(c, x):
    return _pad(c * x.lo, c * x.hi) if c >= 0 else _pad(c * x.hi, c * x.lo)
def ineg(x): return IV(-x.hi, -x.lo)
def isq(x):
    l2, h2 = x.lo * x.lo, x.hi * x.hi
    lo = np.where((x.lo <= 0) & (x.hi >= 0), 0.0, np.minimum(l2, h2))
    r = _pad(lo, np.maximum(l2, h2))
    return IV(np.maximum(r.lo, 0.0), r.hi)
def iexp(x): return _pad(np.exp(x.lo), np.exp(x.hi))
def icos(x):
    cl, ch = np.cos(x.lo), np.cos(x.hi)
    r = _pad(np.minimum(cl, ch), np.maximum(cl, ch))
    tol = 1e-9                                   # declaring an extremum that is not there is safe
    kmax = np.ceil((x.lo - tol) / TWO_PI)
    hi = np.where(kmax * TWO_PI <= x.hi + tol, 1.0, r.hi)
    kmin = np.ceil((x.lo - math.pi - tol) / TWO_PI)
    lo = np.where(kmin * TWO_PI + math.pi <= x.hi + tol, -1.0, r.lo)
    return IV(np.maximum(lo, -1.0), np.minimum(hi, 1.0))
def isin(x): return icos(IV(x.lo - (math.pi / 2 + 1e-15), x.hi - (math.pi / 2 - 1e-15)))
def const(v, like): return IV(np.full_like(like, v), np.full_like(like, v))

def icmul(lo, hi, x):
    """[lo, hi] * x for a scalar interval."""
    p1, p2, p3, p4 = lo * x.lo, lo * x.hi, hi * x.lo, hi * x.hi
    return _pad(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)),
                np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)))

def coeff_intervals(k, scale):
    """Enclosures of the rational coefficients k_m / scale."""
    return [(math.nextafter(n / scale, -math.inf), math.nextafter(n / scale, math.inf)) for n in k]

class Angle:
    """Enclosures of f, G, K and their derivatives on an angle interval."""
    def __init__(self, th: IV, beta: IV, kiv, order, wbeta=False):
        s, c = isin(th), icos(th)
        s2 = isq(s)
        E = iexp(imul(beta, c))
        one = const(1.0, th.lo)
        omc = isub(one, c)
        self.f = imul(s, E)
        q1 = isub(c, imul(beta, s2))                                    # cos - beta sin^2
        self.f1 = imul(E, q1)
        self.G = imul(self.f1, omc)
        zero = const(0.0, th.lo)
        K, K1, K2 = zero, zero, zero
        for m, (kl, kh) in enumerate(kiv, start=1):
            if kl <= 0.0 <= kh and kh - kl < 1e-300:
                continue
            mt = iscal(float(m), th)
            sm, cm = isin(mt), icos(mt)
            K = iadd(K, icmul(kl, kh, sm))
            if order >= 1: K1 = iadd(K1, iscal(float(m), icmul(kl, kh, cm)))
            if order >= 2: K2 = iadd(K2, iscal(-float(m * m), icmul(kl, kh, sm)))
        self.K, self.K1, self.K2 = K, K1, K2
        if wbeta:                                                       # derivatives in beta
            self.fb = imul(c, self.f)
            self.Gb = imul(isub(imul(c, self.f1), imul(E, s2)), omc)
        if order >= 1:
            b2 = isq(beta)
            q2 = isub(isub(imul(b2, s2), iscal(3.0, imul(beta, c))), one)   # beta^2 sin^2 - 3 beta cos - 1
            self.f2 = imul(imul(E, s), q2)
            self.G1 = iadd(imul(self.f2, omc), imul(self.f1, s))
        if order >= 2:
            q3 = iadd(iscal(2.0, imul(b2, c)), iscal(3.0, beta))            # 2 beta^2 cos + 3 beta
            inner = iadd(iadd(ineg(imul(imul(beta, s2), q2)), imul(c, q2)), imul(s2, q3))
            self.f3 = imul(E, inner)
            self.G2 = iadd(iadd(imul(self.f3, omc), iscal(2.0, imul(self.f2, s))), imul(self.f1, c))

def enclose(a: IV, b: IV, beta: IV, kiv, order, wbeta=False):
    """Enclosures of S (order 0), its gradient (1), its Hessian (2), and dS/dbeta on boxes."""
    u = iadd(a, b)
    A, B, U = (Angle(t, beta, kiv, order, wbeta) for t in (a, b, u))
    out = {}
    def value(GA, GB, GU, fA, fB, fU):
        S = iscal(2.0, iadd(iadd(GA, GB), GU))
        S = isub(S, imul(A.K, isub(fB, fU)))
        S = isub(S, imul(B.K, isub(fA, fU)))
        return iadd(S, imul(U.K, iadd(fA, fB)))
    out["S"] = value(A.G, B.G, U.G, A.f, B.f, U.f)
    if wbeta:
        out["Sbeta"] = value(A.Gb, B.Gb, U.Gb, A.fb, B.fb, U.fb)
    if order >= 1:
        def grad(P, Q):   # dS/dp, P the angle differentiated, Q the other
            g = iscal(2.0, iadd(P.G1, U.G1))
            g = isub(g, imul(P.K1, isub(Q.f, U.f)))
            g = iadd(g, imul(P.K, U.f1))
            g = isub(g, imul(Q.K, isub(P.f1, U.f1)))
            g = iadd(g, imul(U.K1, iadd(P.f, Q.f)))
            g = iadd(g, imul(U.K, P.f1))
            return g
        out["Sa"], out["Sb"] = grad(A, B), grad(B, A)
    if order >= 2:
        def second(P, Q):
            h = iscal(2.0, iadd(P.G2, U.G2))
            h = isub(h, imul(P.K2, isub(Q.f, U.f)))
            h = iadd(h, iscal(2.0, imul(P.K1, U.f1)))
            h = iadd(h, imul(P.K, U.f2))
            h = isub(h, imul(Q.K, isub(P.f2, U.f2)))
            h = iadd(h, imul(U.K2, iadd(P.f, Q.f)))
            h = iadd(h, iscal(2.0, imul(U.K1, P.f1)))
            h = iadd(h, imul(U.K, P.f2))
            return h
        out["Saa"], out["Sbb"] = second(A, B), second(B, A)
        m = iscal(2.0, U.G2)
        m = isub(m, imul(A.K1, isub(B.f1, U.f1)))
        m = iadd(m, imul(A.K, U.f2))
        m = isub(m, imul(B.K1, isub(A.f1, U.f1)))
        m = iadd(m, imul(B.K, U.f2))
        m = iadd(m, imul(U.K2, iadd(A.f, B.f)))
        m = iadd(m, imul(U.K1, iadd(A.f1, B.f1)))
        out["Sab"] = m
    return out

def _cells(box, n):
    ea, eb = np.linspace(box[0], box[1], n + 1), np.linspace(box[2], box[3], n + 1)
    la, lb = np.meshgrid(ea[:-1], eb[:-1], indexing="ij"); ha, hb = np.meshgrid(ea[1:], eb[1:], indexing="ij")
    return IV(la.ravel(), ha.ravel()), IV(lb.ravel(), hb.ravel())

def hessian_negative(kiv, beta0, beta1, box, n=8):
    """True if the Hessian of S in (a, b) is negative definite on the box, for all beta in range."""
    a, b = _cells(box, n)
    H = enclose(a, b, IV(np.full(a.lo.shape, beta0), np.full(a.lo.shape, beta1)), kiv, 2)
    det = isub(imul(H["Saa"], H["Sbb"]), isq(H["Sab"]))
    return bool(np.all(H["Saa"].hi < 0) and np.all(H["Sbb"].hi < 0) and np.all(det.lo > 0))

def beta_derivative_negative(kiv, beta0, beta1, box, n=8):
    a, b = _cells(box, n)
    D = enclose(a, b, IV(np.full(a.lo.shape, beta0), np.full(a.lo.shape, beta1)), kiv, 0, True)["Sbeta"]
    return bool(np.all(D.hi < 0))

def region_negative(kiv, beta0, beta1, skip, n0=24, max_depth=12, max_boxes=300000):
    """S < 0 on the fundamental domain a <= b <= c minus the boxes in `skip`, for all beta in
    [beta0, beta1].  Centred form plus bisection."""
    ea, eb = np.linspace(0, TWO_PI / 3, n0 + 1), np.linspace(0, math.pi, n0 + 1)
    a0, b0 = np.meshgrid(ea[:-1], eb[:-1], indexing="ij"); a1, b1 = np.meshgrid(ea[1:], eb[1:], indexing="ij")
    box = np.stack([a0.ravel(), a1.ravel(), b0.ravel(), b1.ravel()], axis=1)
    total, worst = 0, -np.inf
    for depth in range(max_depth + 1):
        keep = (box[:, 0] <= box[:, 3]) & (box[:, 0] + 2 * box[:, 2] <= TWO_PI)
        for (s0, s1, t0, t1) in skip:
            keep &= ~((box[:, 0] >= s0) & (box[:, 1] <= s1) & (box[:, 2] >= t0) & (box[:, 3] <= t1))
        box = box[keep]
        if len(box) == 0:
            return dict(ok=True, boxes=total, worst=float(worst))
        if len(box) > max_boxes:
            return dict(ok=False, reason="too many boxes", boxes=total)
        total += len(box)
        nb = len(box)
        bet = IV(np.full(nb, beta0), np.full(nb, beta1))
        a, b = IV(box[:, 0].copy(), box[:, 1].copy()), IV(box[:, 2].copy(), box[:, 3].copy())
        E = enclose(a, b, bet, kiv, 1)
        ma, mb = 0.5 * (box[:, 0] + box[:, 1]), 0.5 * (box[:, 2] + box[:, 3])
        ra, rb = (box[:, 1] - box[:, 0]) * (0.5 + 1e-12), (box[:, 3] - box[:, 2]) * (0.5 + 1e-12)
        Cc = enclose(IV(ma, ma.copy()), IV(mb, mb.copy()), bet, kiv, 0)["S"]
        ub_c = Cc.hi + np.maximum(np.abs(E["Sa"].lo), np.abs(E["Sa"].hi)) * ra \
                     + np.maximum(np.abs(E["Sb"].lo), np.abs(E["Sb"].hi)) * rb
        ub = np.minimum(ub_c * (1 + 1e-12) + 1e-300, E["S"].hi)
        good = ub < 0
        if good.any():
            worst = max(worst, ub[good].max())
        bad = box[~good]
        if len(bad) == 0:
            return dict(ok=True, boxes=total, worst=float(worst))
        am, bm = 0.5 * (bad[:, 0] + bad[:, 1]), 0.5 * (bad[:, 2] + bad[:, 3])
        box = np.concatenate([np.stack([bad[:, 0], am, bad[:, 2], bm], 1), np.stack([am, bad[:, 1], bad[:, 2], bm], 1),
                              np.stack([bad[:, 0], am, bm, bad[:, 3]], 1), np.stack([am, bad[:, 1], bm, bad[:, 3]], 1)])
    return dict(ok=False, reason="depth", boxes=total)

R_TRY = (0.4, 0.3, 0.2, 0.15, 0.1, 0.07, 0.05, 0.03, 0.02)
TP = TWO_PI / 3

def _pieces(kiv, lo, hi, skip_of, min_width, stats):
    """Verify on [lo, hi] in beta, bisecting the beta range when a check does not go through."""
    stack = [(lo, hi)]
    while stack:
        b0, b1 = stack.pop()
        skip = skip_of(b0, b1)
        res = region_negative(kiv, b0, b1, skip) if skip is not None else dict(ok=False)
        if res["ok"]:
            stats["pieces"] += 1; stats["boxes"] += res["boxes"]; stats["worst"] = max(stats["worst"], res["worst"])
        elif b1 - b0 > min_width:
            m = 0.5 * (b0 + b1)
            stack += [(b0, m), (m, b1)]
        else:
            return False
    return True

def verify(k, scale, beta0, beta1, min_width=2e-4):
    """Regular certificate: for all beta in [beta0, beta1], S < 0 on the simplex minus its vertices
    and the Hessian at the vertex is negative definite."""
    kiv = coeff_intervals(k, scale)
    stats = dict(pieces=0, boxes=0, worst=-math.inf, r=1.0)
    def skip_of(b0, b1):
        for r in R_TRY:
            if hessian_negative(kiv, b0, b1, (0.0, r, 0.0, r)):
                stats["r"] = min(stats["r"], r)
                return [(0.0, r, 0.0, r)]
        return None
    ok = _pieces(kiv, beta0, beta1, skip_of, min_width, stats)
    return dict(ok=ok, **stats)

def endpoint_relations(k, scale):
    """Exact (integer) form of K(2pi/3) = 0 and K'(2pi/3) = 5."""
    s1 = sum(n for m, n in enumerate(k, 1) if m % 3 == 1) - sum(n for m, n in enumerate(k, 1) if m % 3 == 2)
    s2 = sum(2 * m * n for m, n in enumerate(k, 1) if m % 3 == 0) - sum(m * n for m, n in enumerate(k, 1) if m % 3 != 0)
    return s1 == 0 and s2 == 10 * scale

def verify_endpoint(k, scale, beta1, min_width=2e-4):
    """Threshold certificate: for all beta in (-2/3, beta1], S < 0 on the simplex minus its vertices
    and the Hessian at the vertex is negative definite.  At beta = -2/3 the kernel vanishes, with
    zero gradient, at T and E; there the check is concavity at beta = -2/3 and dS/dbeta < 0."""
    if not endpoint_relations(k, scale):
        return dict(ok=False, reason="K(2pi/3) = 0, K'(2pi/3) = 5 do not hold exactly")
    kiv = coeff_intervals(k, scale)
    q = -2.0 / 3.0
    s_lo, s_hi = math.nextafter(q, -math.inf), math.nextafter(q, math.inf)      # encloses -2/3
    rho = dict(T=0.0, E=0.0)
    for name, box_of in (("T", lambda r: (TP - r, TP + r, TP - r, TP + r)), ("E", lambda r: (0.0, r, TP - r, TP + r))):
        for r in R_TRY:
            if hessian_negative(kiv, s_lo, s_hi, box_of(r), n=12) and beta_derivative_negative(kiv, s_lo, beta1, box_of(r), n=12):
                rho[name] = r
                break
        if rho[name] == 0.0:
            return dict(ok=False, reason=f"concavity or beta-derivative at {name}")
    special = [(TP - rho["T"], TP + rho["T"], TP - rho["T"], TP + rho["T"]), (0.0, rho["E"], TP - rho["E"], TP + rho["E"])]
    stats = dict(pieces=0, boxes=0, worst=-math.inf, r=1.0)
    def skip_of(b0, b1):
        for r in R_TRY:
            if hessian_negative(kiv, b0, b1, (0.0, r, 0.0, r)):
                stats["r"] = min(stats["r"], r)
                return [(0.0, r, 0.0, r)] + special
        return None
    ok = _pieces(kiv, s_lo, beta1, skip_of, min_width, stats)
    return dict(ok=ok, rho_T=rho["T"], rho_E=rho["E"], **stats)

if __name__ == "__main__":
    t = time.time()
    print(verify_endpoint([-26, -26, 17], 18, -0.63), f"{time.time()-t:.1f}s")
    for b0, b1 in [(-0.3, -0.2), (-0.66, -0.64)]:
        k, eps = build(b0, b1, MK=3)
        t = time.time(); print(b0, b1, k, eps, verify(k, SCALE, b0, b1), f"{time.time()-t:.1f}s")
