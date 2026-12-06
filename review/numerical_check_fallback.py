"""Confirmatory numerical checks (claims C5 to C9, controls K1 to K4) and the figures.
Seeded; writes results/numerical.json.  Run after the register and the certificates are hashed."""
import json, math, sys, time, itertools
import numpy as np
from scipy.integrate import solve_ivp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import certificate as C

SEED = 20261207
rng = np.random.default_rng(SEED)
certs = json.load(open("../certificates/certificates.json"))["certificates"]
def cert_for(beta):
    for c in certs:
        if c["lo"][0] / c["lo"][1] < beta <= c["hi"][0] / c["hi"][1] or (c is certs[1] and beta == -0.63):
            return c
    raise ValueError(beta)
def kvec(c): return np.array(c["k"], float) / c["scale"]
FA, FB = C.fundamental_grid(C.TWO_PI / 900)
def margin(beta, c=None):
    """eps(beta) = -max S/delta on a fine grid, for the certificate that covers beta."""
    k = kvec(c or cert_for(beta))
    A, g0, d = C.lp_columns(FA, FB, beta, len(k))
    return float(-((A @ k + g0) / d).max())

f = lambda t, be: np.sin(t) * np.exp(be * np.cos(t))
f1 = lambda t, be: np.exp(be * np.cos(t)) * (np.cos(t) - be * np.sin(t) ** 2)
g = lambda t, be: f1(t, be) * (1 - np.cos(t))

def stationary_states(n, beta, starts, iters=80):
    """Batched damped Newton on the force equations; returns distinct non-synchronized states."""
    x = rng.uniform(0, C.TWO_PI, (starts, n))
    eye, ones = np.eye(n), np.ones((n, n)) / n
    for _ in range(iters):
        d = x[:, :, None] - x[:, None, :]
        F = f(d, beta).sum(2)
        J = -f1(d, beta); idx = np.arange(n); J[:, idx, idx] = 0.0
        J[:, idx, idx] = -J.sum(2)
        try:
            step = np.linalg.solve(J + ones + 1e-13 * eye, -F[:, :, None])[:, :, 0]
        except np.linalg.LinAlgError:
            # Review compatibility fallback: solve each system, using least squares only if singular.
            step = np.stack([np.linalg.lstsq(A, b, rcond=None)[0] for A, b in zip(J + ones + 1e-13 * eye, -F)])
        x = x + step / np.maximum(1.0, np.abs(step).max(1, keepdims=True) / 0.5)
    out, seen = [], set()
    for xs in x:
        d = xs[:, None] - xs[None, :]
        if not np.all(np.isfinite(xs)) or np.abs(f(d, beta).sum(1)).max() > 1e-10: continue
        if (1 - np.cos(d)).max() < 1e-8: continue
        sig = tuple(np.round(np.sort(np.abs(np.exp(1j * xs)[:, None] - np.exp(1j * xs)[None, :]).ravel()), 5))
        if sig in seen: continue
        seen.add(sig); out.append(np.mod(xs, C.TWO_PI))
    return out

def describe(xs, beta):
    n = len(xs); d = xs[:, None] - xs[None, :]
    H = -f1(d, beta); np.fill_diagonal(H, 0.0); np.fill_diagonal(H, -H.sum(1))
    ev = np.linalg.eigvalsh(H)
    apart = (1 - np.cos(d)) > 1e-9
    return dict(T1=float(g(d, beta).sum()), V=float(n * n - abs(np.exp(1j * xs).sum()) ** 2),
                lam_min=float(ev[0]), lam_2=float(ev[1]), D=float((f1(d, beta) * apart).sum()))

res, t0 = {}, time.time()

# ---- C5, C6, C8: stationary states above the threshold
betas = [-0.66, -0.6, -0.5, -0.4, -0.25, 0.0, 0.5, 1.0]
rows, scatter, worstD = [], [], None
for beta in betas:
    eps = margin(beta)
    cnt, maxT, maxlam, minslack = 0, -np.inf, -np.inf, np.inf
    for n in range(3, 13):
        for xs in stationary_states(n, beta, 400):
            s = describe(xs, beta); cnt += 1
            maxT = max(maxT, s["T1"] / n ** 2); maxlam = max(maxlam, s["lam_min"] / n)
            minslack = min(minslack, (-(eps / 2) * s["V"] - s["T1"]) / s["V"])
            scatter.append((beta, s["T1"] / s["V"]))
            if beta == -0.66 and n == 9 and s["D"] > 0 and (worstD is None or s["D"] > worstD["D"]):
                worstD = dict(D=s["D"], lam_min=s["lam_min"], T1=s["T1"], angles_deg=sorted(float(v) for v in np.degrees(xs)))
    rows.append(dict(beta=beta, states=cnt, max_T1_over_n2=maxT, max_lam_min_over_n=maxlam, eps=eps, min_slack=minslack))
    print(rows[-1], flush=True)
res["C5_C6"] = rows
res["C5_total_states"] = sum(r["states"] for r in rows)
res["C5_pass"] = all(r["max_T1_over_n2"] < 0 and r["max_lam_min_over_n"] < -1e-9 for r in rows)
res["C6_pass"] = all(r["min_slack"] > -1e-9 for r in rows)
res["C8"] = worstD
res["C8_pass"] = worstD is not None and worstD["lam_min"] < -1e-6

# ---- C7 and K4: below the threshold the triangle is found and is stable
c7 = []
for n in (3, 6, 9):
    xs = np.repeat([0.0, C.TWO_PI / 3, 2 * C.TWO_PI / 3], n // 3)
    s = describe(xs, -0.70)
    resid = float(np.abs(f(xs[:, None] - xs[None, :], -0.70).sum(1)).max())
    found = any(abs(np.exp(3j * ys).sum()) > n - 1e-6 and abs(np.exp(1j * ys).sum()) < 1e-6 for ys in stationary_states(n, -0.70, 2000))
    c7.append(dict(n=n, residual=resid, lam_min=s["lam_min"], lam_2=s["lam_2"], T1=s["T1"], found_by_search=bool(found)))
res["C7"] = c7
res["C7_pass"] = all(b["residual"] < 1e-12 and b["lam_min"] > -1e-9 and b["lam_2"] > 0 and b["T1"] > 0 for b in c7) and c7[0]["found_by_search"]
anti = [any(abs(abs(np.exp(1j * xs).sum()) - abs(n - 2 * round((np.cos(xs - xs[0]) < 0).sum()))) < 1e-6 and
            np.allclose(np.abs(np.cos(xs - xs[0])), 1, atol=1e-7) for xs in stationary_states(n, -0.5, 300)) for n in (4, 5, 6)]
planted = np.array([0.0, 0.3, 0.9, 2.0, 4.0])
res["K4"] = dict(antipodal_found=[bool(v) for v in anti], triangle_found=c7[0]["found_by_search"],
                 planted_residual=float(np.abs(f(planted[:, None] - planted[None, :], -0.5).sum(1)).max()))
res["K4_pass"] = all(anti) and res["K4"]["triangle_found"] and res["K4"]["planted_residual"] > 1e-3

# ---- C9: dynamics
def flow(x0, beta, T):
    n = len(x0)
    rhs = lambda t, x: -f(x[:, None] - x[None, :], beta).sum(1) / n
    return solve_ivp(rhs, (0, T), x0, rtol=1e-9, atol=1e-11).y[:, -1]
c9 = []
for beta in (-0.66, -0.5):
    for n in (12, 48):
        R = [abs(np.exp(1j * flow(rng.uniform(0, C.TWO_PI, n), beta, 4000.0)).mean()) for _ in range(8)]
        c9.append(dict(beta=beta, n=n, runs=len(R), min_order_parameter=float(min(R))))
        print(c9[-1], flush=True)
x0 = np.repeat([0.0, C.TWO_PI / 3, 2 * C.TWO_PI / 3], 4) + 0.02 * rng.standard_normal(12)
xe = flow(x0, -0.70, 4000.0)
res["C9"] = dict(sync=c9, triangle_order_parameter=float(abs(np.exp(1j * xe).mean())), triangle_third_harmonic=float(abs(np.exp(3j * xe).mean())))
res["C9_pass"] = all(r["min_order_parameter"] > 1 - 1e-6 for r in c9) and res["C9"]["triangle_order_parameter"] < 1e-3 and res["C9"]["triangle_third_harmonic"] > 1 - 1e-6

# ---- K1, K2, K3: the verifier and its broken twins
up, dn = (lambda v: math.nextafter(v, math.inf)), (lambda v: math.nextafter(v, -math.inf))
dev = []
for c in certs:
    hi = up(c["hi"][0] / c["hi"][1])
    r = C.verify_endpoint(c["k"], c["scale"], hi) if c["type"] == "endpoint" else C.verify(c["k"], c["scale"], dn(c["lo"][0] / c["lo"][1]), hi)
    dev.append(dict(ok=r["ok"], pieces=r["pieces"], boxes=r["boxes"], r=r["r"], rho_T=r.get("rho_T"), rho_E=r.get("rho_E")))
res["verifier_on_frozen"] = dev
c1 = certs[1]; lo, hi = dn(c1["lo"][0] / c1["lo"][1]), up(c1["hi"][0] / c1["hi"][1])
twins = dict(k1_halved=C.verify([c1["k"][0] // 2] + c1["k"][1:], c1["scale"], lo, hi)["ok"],
             signs_flipped=C.verify([-v for v in c1["k"]], c1["scale"], lo, hi)["ok"],
             beta_shifted=C.verify(c1["k"], c1["scale"], lo - 0.05, hi - 0.05)["ok"],
             endpoint_relation_broken=C.verify_endpoint([-26, -26, 16], 18, up(-0.63))["ok"],
             endpoint_range_stretched=C.verify_endpoint([-26, -26, 17], 18, up(-0.55))["ok"])
res["K1"] = twins
res["K1_pass"] = all(d["ok"] for d in dev) and not any(twins.values())
kk, eps_below = C.build(-0.70, -0.69, MK=3)
res["K2"] = dict(lp_margin_below_threshold=float(eps_below), kernel_returned=kk is not None)
res["K2_pass"] = eps_below < 0 and kk is None
N = 20000
k = kvec(c1); kiv = C.coeff_intervals(c1["k"], c1["scale"])
al, bl = rng.uniform(0, 2.0, N), rng.uniform(0, 3.0, N); wa, wb = rng.uniform(0, 0.05, N), rng.uniform(0, 0.05, N)
Eb = C.enclose(C.IV(al, al + wa), C.IV(bl, bl + wb), C.IV(np.full(N, lo), np.full(N, hi)), kiv, 2, True)
ta, tb, tbe = al + wa * rng.uniform(0, 1, N), bl + wb * rng.uniform(0, 1, N), rng.uniform(lo, hi, N)
S = lambda x, y, be=tbe: C.S_float(k, x, y, be)
h = 1e-4
vals = dict(S=S(ta, tb), Sa=(S(ta + h, tb) - S(ta - h, tb)) / (2 * h), Sb=(S(ta, tb + h) - S(ta, tb - h)) / (2 * h),
            Saa=(S(ta + h, tb) - 2 * S(ta, tb) + S(ta - h, tb)) / h ** 2, Sbb=(S(ta, tb + h) - 2 * S(ta, tb) + S(ta, tb - h)) / h ** 2,
            Sab=(S(ta + h, tb + h) - S(ta + h, tb - h) - S(ta - h, tb + h) + S(ta - h, tb - h)) / (4 * h * h),
            Sbeta=(S(ta, tb, tbe + 1e-6) - S(ta, tb, tbe - 1e-6)) / 2e-6)
tol = dict(S=1e-10, Sa=1e-5, Sb=1e-5, Saa=1e-4, Sbb=1e-4, Sab=1e-4, Sbeta=1e-6)
outside = {q: int(((v < Eb[q].lo - tol[q]) | (v > Eb[q].hi + tol[q])).sum()) for q, v in vals.items()}
twin = S(ta, tb) - 2 * G_twin if (G_twin := C.G_(ta + tb, tbe)) is not None else None       # S with the term 2 G(a+b) dropped
res["K3"] = dict(points=N, outside=outside, twin_outside=int(((twin < Eb["S"].lo - 1e-10) | (twin > Eb["S"].hi + 1e-10)).sum()))
res["K3_pass"] = sum(outside.values()) == 0 and res["K3"]["twin_outside"] > 0

# ---- certificate table and margins
table = []
for c, d in zip(certs, dev):
    lo_f, hi_f = c["lo"][0] / c["lo"][1], c["hi"][0] / c["hi"][1]
    table.append(dict(lo=lo_f, hi=hi_f, k=c["k"], scale=c["scale"], pieces=d["pieces"], boxes=d["boxes"],
                      eps_lo=margin(lo_f + (1e-4 if c["type"] == "endpoint" else 0.0), c), eps_hi=margin(hi_f, c)))
res["table"] = table
res["dev_boxes_total"] = sum(d["boxes"] for d in dev)
slope = [margin(-2 / 3 + tau, certs[0]) / tau for tau in (1e-4, 1e-3, 1e-2)]
res["margin_over_tau"] = slope
res["seed"] = SEED
res["seconds"] = round(time.time() - t0, 1)
res["all_pass"] = all(res[q] for q in res if q.endswith("_pass"))
json.dump(res, open("../results/numerical.json", "w"), indent=1)
print({q: res[q] for q in res if q.endswith("_pass")}, res["all_pass"], res["seconds"], "s")

# ---- figures (legends below the axes)
plt.rcParams.update({"font.size": 9, "font.family": "serif"})
bs = np.concatenate([-2 / 3 + np.geomspace(1e-4, 0.03, 25), np.linspace(-0.63, 4.0, 400)])
ms = np.array([margin(b_) for b_ in bs])
fig, ax = plt.subplots(figsize=(5.6, 3.3))
ax.plot(bs, ms, color="#1f3864", lw=1.4, label=r"margin $\varepsilon(\beta)$ of the certificate in force")
for c in certs[1:]:
    ax.axvline(c["lo"][0] / c["lo"][1], color="0.8", lw=0.6)
ax.axvline(-2 / 3, color="#a23b3b", lw=1.0, ls="--", label=r"threshold $\beta=-2/3$")
ax.set_xlabel(r"$\beta$"); ax.set_ylabel(r"$-\max S/\delta$"); ax.set_ylim(0, None)
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=2, frameon=False)
fig.savefig("../paper/figures/fig_margin.pdf", bbox_inches="tight"); fig.savefig("../paper/figures/fig_margin.png", dpi=200, bbox_inches="tight"); plt.close(fig)

aa, bb = np.meshgrid(np.linspace(0, C.TWO_PI / 3, 300), np.linspace(0, math.pi, 450), indexing="ij")
mask = (aa <= bb) & (aa + 2 * bb <= C.TWO_PI)
Sv = C.S_float(kvec(certs[0]), aa.ravel(), bb.ravel(), -2 / 3).reshape(aa.shape); Sv[~mask] = np.nan
fig, ax = plt.subplots(figsize=(5.6, 3.6))
cs = ax.contourf(np.degrees(bb), np.degrees(aa), Sv, levels=[-80, -40, -20, -10, -5, -2, -1, -0.3, -0.05, 0.0], cmap="Blues_r")
fig.colorbar(cs, ax=ax, label=r"$S(a,b,c)$ at $\beta=-2/3$")
for (x_, y_, lab, mk) in ((0, 0, "V: three points together", "o"), (120, 0, "E: two together, one at 120 degrees", "s"), (120, 120, "T: equilateral", "^")):
    ax.plot([x_], [y_], mk, color="#a23b3b", ms=7, clip_on=False, label=lab)
ax.set_xlabel("gap $b$ (degrees)"); ax.set_ylabel("gap $a$ (degrees)")
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=1, frameon=False)
fig.savefig("../paper/figures/fig_kernel.pdf", bbox_inches="tight"); fig.savefig("../paper/figures/fig_kernel.png", dpi=200, bbox_inches="tight"); plt.close(fig)

sc = np.array(scatter)
fig, ax = plt.subplots(figsize=(5.6, 3.3))
ax.plot(sc[:, 0] + 0.012 * rng.standard_normal(len(sc)), sc[:, 1], ".", ms=2.5, color="#1f3864", alpha=0.5, label=r"stationary states, $n=3,\dots,12$")
bl_ = np.linspace(-0.66, 1.0, 200)
ax.plot(bl_, [-margin(b_) / 2 for b_ in bl_], color="#a23b3b", lw=1.2, label=r"certificate bound $-\varepsilon(\beta)/2$")
ax.axhline(0, color="0.5", lw=0.6)
ax.set_xlabel(r"$\beta$"); ax.set_ylabel(r"$T_1/(M^2-R^2)$")
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=2, frameon=False)
fig.savefig("../paper/figures/fig_states.pdf", bbox_inches="tight"); fig.savefig("../paper/figures/fig_states.png", dpi=200, bbox_inches="tight"); plt.close(fig)
sys.exit(0 if res["all_pass"] else 1)
