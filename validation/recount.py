"""Independent recount (BootLoops).  Imports nothing from this repository.

Re-verifies the frozen certificates with its own tools:

* scalar interval arithmetic, rounded outwards with math.nextafter;
* derivatives by forward-mode automatic differentiation over intervals (no hand-derived
  derivative formulas);
* the three-point kernel built from its definition, as a sum over the six orderings of the
  triple (0, a, a + b), not from the gap formula.

For each certificate it checks, for every beta in the stated range:
  (V) the Hessian of the kernel in (a, b) is negative definite on a square at the vertex;
  (R) the kernel is negative on the rest of the fundamental domain a <= b <= c.
For the threshold certificate, whose range starts at beta = -2/3 (excluded), also:
  (X) K(2pi/3) = 0 and K'(2pi/3) = 5, in exact rational arithmetic;
  (T), (E) at beta = -2/3 the Hessian is negative definite on boxes at T and E, and the
           beta-derivative of the kernel is negative there for the whole range;
and (R) then skips those boxes.

It ends with a numerical cross-check of the three-point identity at stationary states found by
its own Newton solver, and a 40-digit evaluation of the kernel and its gradient at T and E.
"""
import json, sys, time, hashlib, itertools
from math import nextafter, inf, sin, cos, exp, pi, ceil
from fractions import Fraction
from multiprocessing import Pool

TWO_PI = 2 * pi
def dn(x): return nextafter(x, -inf)
def up(x): return nextafter(x, inf)

# ---------------------------------------------------------------- intervals as (lo, hi) tuples
def iadd(x, y): return (dn(x[0] + y[0]), up(x[1] + y[1]))
def isub(x, y): return (dn(x[0] - y[1]), up(x[1] - y[0]))
def imul(x, y):
    a, b, c, d = x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1]
    return (dn(min(a, b, c, d)), up(max(a, b, c, d)))
def ineg(x): return (-x[1], -x[0])
def icos(x):
    lo, hi = x
    if hi - lo >= TWO_PI:
        return (-1.0, 1.0)
    cl, ch = cos(lo), cos(hi)
    l, h = dn(dn(min(cl, ch))), up(up(max(cl, ch)))
    if ceil((lo - 1e-9) / TWO_PI) * TWO_PI <= hi + 1e-9: h = 1.0          # a maximum inside
    if ceil((lo - pi - 1e-9) / TWO_PI) * TWO_PI + pi <= hi + 1e-9: l = -1.0  # a minimum inside
    return (max(l, -1.0), min(h, 1.0))
def isin(x): return icos((x[0] - pi / 2 - 1e-15, x[1] - pi / 2 + 1e-15))
def iexp(x): return (dn(dn(exp(x[0]))), up(up(exp(x[1]))))
ZERO, ONE = (0.0, 0.0), (1.0, 1.0)

# ---------------------------------------------------------------- jets in the variables (a, b, beta)
# order 0: [v]; order 1: [v, d0, d1, d2]; order 2: + [h00, h01, h02, h11, h12, h22]
PAIRS = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
def jconst(c, order): return [c] + [ZERO] * (3 if order >= 1 else 0) + [ZERO] * (6 if order >= 2 else 0)
def jlin(v, coef, order):
    j = jconst(v, order)
    if order >= 1:
        for i in range(3): j[1 + i] = (float(coef[i]), float(coef[i]))
    return j
def jadd(x, y): return [iadd(p, q) for p, q in zip(x, y)]
def jsub(x, y): return [isub(p, q) for p, q in zip(x, y)]
def jmul(x, y):
    n = len(x)
    out = [imul(x[0], y[0])]
    if n >= 4:
        for i in range(3):
            out.append(iadd(imul(x[1 + i], y[0]), imul(x[0], y[1 + i])))
    if n >= 10:
        for t, (i, j) in enumerate(PAIRS):
            h = iadd(imul(x[4 + t], y[0]), imul(x[0], y[4 + t]))
            h = iadd(h, iadd(imul(x[1 + i], y[1 + j]), imul(x[1 + j], y[1 + i])))
            out.append(h)
    return out
def jcomp(u, h0, h1, h2):
    """h(u) given enclosures of h, h', h'' on the range of u."""
    n = len(u)
    out = [h0]
    if n >= 4:
        for i in range(3): out.append(imul(h1, u[1 + i]))
    if n >= 10:
        for t, (i, j) in enumerate(PAIRS):
            out.append(iadd(imul(h2, imul(u[1 + i], u[1 + j])), imul(h1, u[4 + t])))
    return out
def jsin(u): s, c = isin(u[0]), icos(u[0]); return jcomp(u, s, c, ineg(s))
def jcos(u): s, c = isin(u[0]), icos(u[0]); return jcomp(u, c, ineg(s), ineg(c))
def jexp(u): e = iexp(u[0]); return jcomp(u, e, e, e)
def jscale(c, x): return [imul(c, p) for p in x]

def kernel(a, b, beta, kiv, order):
    """Jet of sum over orderings (i, j, k) of g(p_i - p_j) + K(p_i - p_k) f(p_i - p_j),
    p = (0, a, a + b);  a, b, beta are intervals."""
    coef = [(0, 0, 0), (1, 0, 0), (1, 1, 0)]                       # p_i as a linear form in (a, b)
    val = [ZERO, a, iadd(a, b)]
    B = jlin(beta, (0, 0, 1), order)
    one = jconst(ONE, order)
    F, Gs, Ks = {}, {}, {}
    for i in range(3):
        for j in range(3):
            if i == j: continue
            c = tuple(coef[i][t] - coef[j][t] for t in range(3))
            th = jlin(isub(val[i], val[j]), c, order)
            s, co = jsin(th), jcos(th)
            E = jexp(jmul(B, co))
            f = jmul(s, E)
            f1 = jmul(E, jsub(co, jmul(B, jmul(s, s))))            # f' = E (cos - beta sin^2)
            F[i, j] = f
            Gs[i, j] = jmul(f1, jsub(one, co))
            K = jconst(ZERO, order)
            for m, km in enumerate(kiv, start=1):
                if km[0] == 0.0 and km[1] == 0.0: continue
                mth = jlin(imul((float(m), float(m)), th[0]), tuple(m * t for t in c), order)
                K = jadd(K, jscale(km, jsin(mth)))
            Ks[i, j] = K
    S = jconst(ZERO, order)
    for i, j, k in itertools.permutations(range(3)):
        S = jadd(S, jadd(Gs[i, j], jmul(Ks[i, k], F[i, j])))
    return S

def coeffs(cert):
    out = []
    for n in cert["k"]:
        q = n / cert["scale"]
        out.append((dn(q), up(q)))
    return out

def grid(lo, hi, n): return [(lo + (hi - lo) * t / n, lo + (hi - lo) * (t + 1) / n) for t in range(n)]

def hessian_negative(kiv, box, beta, n):
    for a in grid(box[0], box[1], n):
        for b in grid(box[2], box[3], n):
            S = kernel(a, b, beta, kiv, 2)
            haa, hab, hbb = S[4], S[5], S[7]
            det = isub(imul(haa, hbb), imul(hab, hab))
            if not (haa[1] < 0 and hbb[1] < 0 and det[0] > 0):
                return False
    return True

def dbeta_negative(kiv, box, beta, n):
    for a in grid(box[0], box[1], n):
        for b in grid(box[2], box[3], n):
            if not kernel(a, b, beta, kiv, 1)[3][1] < 0:
                return False
    return True

def region_negative(kiv, beta_lo, beta_hi, skip, n0=12, dbeta=0.05, max_boxes=600000):
    """Kernel < 0 on {a <= b <= c} x [beta_lo, beta_hi] minus boxes in `skip`.  Centred form in
    all three variables; bisect beta when it dominates the error, otherwise a and b."""
    nb = max(1, ceil((beta_hi - beta_lo) / dbeta))
    stack = [(a0, a1, b0, b1, g0, g1) for (a0, a1) in grid(0.0, TWO_PI / 3, n0) for (b0, b1) in grid(0.0, pi, n0)
             for (g0, g1) in grid(beta_lo, beta_hi, nb)]
    count = 0
    while stack:
        a0, a1, b0, b1, g0, g1 = stack.pop()
        if a0 > b1 or a0 + 2 * b0 > TWO_PI: continue                       # outside a <= b <= c
        if any(a0 >= s[0] and a1 <= s[1] and b0 >= s[2] and b1 <= s[3] for s in skip): continue
        count += 1
        if count > max_boxes: return False, count
        J = kernel((a0, a1), (b0, b1), (g0, g1), kiv, 1)
        ma, mb, mg = 0.5 * (a0 + a1), 0.5 * (b0 + b1), 0.5 * (g0 + g1)
        ra, rb, rg = up(0.5 * (a1 - a0)), up(0.5 * (b1 - b0)), up(0.5 * (g1 - g0))
        mid = kernel((ma, ma), (mb, mb), (mg, mg), kiv, 0)[0]
        ea, eb, eg = max(abs(J[1][0]), abs(J[1][1])) * ra, max(abs(J[2][0]), abs(J[2][1])) * rb, max(abs(J[3][0]), abs(J[3][1])) * rg
        if min(up(mid[1] + up(ea + up(eb + eg))), J[0][1]) < 0:
            continue
        if a1 - a0 < 1e-7:
            return False, count
        if eg > ea + eb and g1 - g0 > 1e-9:
            stack += [(a0, a1, b0, b1, g0, mg), (a0, a1, b0, b1, mg, g1)]
        else:
            stack += [(a0, ma, b0, mb, g0, g1), (ma, a1, b0, mb, g0, g1), (a0, ma, mb, b1, g0, g1), (ma, a1, mb, b1, g0, g1)]
    return True, count

R_TRY = (0.2, 0.15, 0.1, 0.07, 0.05, 0.03, 0.02)
TP = TWO_PI / 3

def check(cert):
    t0 = time.time()
    kiv = coeffs(cert)
    hi = up(cert["hi"][0] / cert["hi"][1])
    lo = dn(cert["lo"][0] / cert["lo"][1])
    out = dict(lo=cert["lo"], hi=cert["hi"], type=cert["type"], k=cert["k"], scale=cert["scale"])
    chunks = grid(lo, hi, max(1, ceil((hi - lo) / 0.05)))
    r = next((r for r in R_TRY if all(hessian_negative(kiv, (0.0, r, 0.0, r), g, 6) for g in chunks)), None)
    out["vertex_r"] = r
    if r is None:
        return dict(out, ok=False, reason="vertex")
    skip = [(0.0, r, 0.0, r)]
    if cert["type"] == "endpoint":
        ks = [Fraction(n, cert["scale"]) for n in cert["k"]]
        rel1 = sum(k * (1 if m % 3 == 1 else -1 if m % 3 == 2 else 0) for m, k in enumerate(ks, 1))   # K(2pi/3) * 2/sqrt(3)
        rel2 = sum(m * k * (1 if m % 3 == 0 else Fraction(-1, 2)) for m, k in enumerate(ks, 1))       # K'(2pi/3)
        out["exact_relations"] = (rel1 == 0 and rel2 == 5)
        if not out["exact_relations"]:
            return dict(out, ok=False, reason="exact relations")
        star = (dn(-2.0 / 3.0), up(-2.0 / 3.0))
        for name, box_of in (("T", lambda q: (TP - q, TP + q, TP - q, TP + q)), ("E", lambda q: (0.0, q, TP - q, TP + q))):
            q = next((q for q in R_TRY if hessian_negative(kiv, box_of(q), star, 10)
                      and all(dbeta_negative(kiv, box_of(q), g, 6) for g in chunks)), None)
            out["rho_" + name] = q
            if q is None:
                return dict(out, ok=False, reason="concavity at " + name)
            skip.append(box_of(q))
    ok, n = region_negative(kiv, lo, hi, skip)
    return dict(out, ok=ok, boxes=n, seconds=round(time.time() - t0, 1))

def numerical_cross_check(certs):
    """Own Newton solver; three-point identity 6 M T1 = sum_ijk S(x_i, x_j, x_k); T1 < 0."""
    import numpy as np
    rng = np.random.default_rng(20261206)
    def K_of(beta):
        for c in certs:
            if c["lo"][0] / c["lo"][1] < beta <= c["hi"][0] / c["hi"][1]:
                return np.array(c["k"], float) / c["scale"]
    worst_T1, worst_id, found = -np.inf, 0.0, 0
    for beta in (-0.66, -0.5, 0.0, 1.0, 3.0):
        k = K_of(beta); ms = np.arange(1, len(k) + 1)
        f = lambda t: np.sin(t) * np.exp(beta * np.cos(t))
        f1 = lambda t: np.exp(beta * np.cos(t)) * (np.cos(t) - beta * np.sin(t) ** 2)
        g = lambda t: f1(t) * (1 - np.cos(t))
        K = lambda t: np.sin(np.multiply.outer(t, ms)) @ k
        for n in (3, 4, 5, 6, 7):
            for _ in range(60):
                x = rng.uniform(0, TWO_PI, n)
                for it in range(60):
                    d = x[:, None] - x[None, :]
                    F = f(d).sum(1)
                    J = f1(d); np.fill_diagonal(J, 0.0); J = np.diag(J.sum(1)) - J
                    step = np.linalg.lstsq(J + 1e-12 * np.eye(n), -F, rcond=None)[0]
                    x = x + step / max(1.0, np.abs(step).max() / 0.5)
                d = x[:, None] - x[None, :]
                if np.abs(f(d).sum(1)).max() > 1e-11: continue
                if (1 - np.cos(d)).max() < 1e-8: continue                       # synchronized
                found += 1
                T1 = g(d).sum()
                tot = 0.0
                for i, j, kk in itertools.product(range(n), repeat=3):
                    p = (x[i], x[j], x[kk])
                    for a, b, c in itertools.permutations(range(3)):
                        tot += g(p[a] - p[b]) + K(p[a] - p[c]) * f(p[a] - p[b])
                worst_id = max(worst_id, abs(tot - 6 * n * T1) / (1 + abs(tot)))
                worst_T1 = max(worst_T1, T1 / n ** 2)
    return dict(stationary_states=found, max_T1_over_n2=float(worst_T1), max_identity_residual=float(worst_id))

def high_precision_zeros(cert):
    """Kernel and gradient at T and E for beta = -2/3, 40 digits."""
    import mpmath as mp
    mp.mp.dps = 40
    beta = mp.mpf(-2) / 3
    ks = [mp.mpf(n) / cert["scale"] for n in cert["k"]]
    f = lambda t: mp.sin(t) * mp.exp(beta * mp.cos(t))
    g = lambda t: mp.exp(beta * mp.cos(t)) * (mp.cos(t) - beta * mp.sin(t) ** 2) * (1 - mp.cos(t))
    K = lambda t: sum(k * mp.sin(m * t) for m, k in enumerate(ks, 1))
    def S(a, b):
        p = (mp.mpf(0), a, a + b)
        return sum(g(p[i] - p[j]) + K(p[i] - p[k]) * f(p[i] - p[j]) for i, j, k in itertools.permutations(range(3)))
    tp = 2 * mp.pi / 3
    out = {}
    for name, (a, b) in (("T", (tp, tp)), ("E", (mp.mpf(0), tp))):
        out[name] = dict(value=float(abs(S(a, b))), grad_a=float(abs(mp.diff(lambda t: S(t, b), a))),
                         grad_b=float(abs(mp.diff(lambda t: S(a, t), b))))
    return out

if __name__ == "__main__":
    path = sys.argv[1] if len(sys.argv) > 1 else "../certificates/certificates.json"
    raw = open(path, "rb").read()
    certs = json.loads(raw)["certificates"]
    t0 = time.time()
    with Pool(2) as pool:
        res = pool.map(check, certs, chunksize=1)
    for r in res:
        print(r, flush=True)
    covered = all(certs[i]["hi"] == certs[i + 1]["lo"] for i in range(len(certs) - 1))
    out = dict(sha256=hashlib.sha256(raw).hexdigest(), certificates=res, contiguous=covered,
               all_ok=bool(covered and all(r["ok"] for r in res)),
               range=[certs[0]["lo"], certs[-1]["hi"]], seconds=round(time.time() - t0, 1))
    out["zeros_at_threshold"] = high_precision_zeros(certs[0])
    out["cross_check"] = numerical_cross_check(certs)
    print({q: out[q] for q in ("all_ok", "contiguous", "range", "seconds", "zeros_at_threshold", "cross_check")})
    if len(sys.argv) > 2:
        json.dump(out, open(sys.argv[2], "w"), indent=1)
