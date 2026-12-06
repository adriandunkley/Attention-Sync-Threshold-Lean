"""Symbolic checks (SymPy) of every identity the proofs and the verifier rely on."""
import json, sys
import sympy as sp

t, b, a, c, be = sp.symbols("theta b a c beta", real=True)
k1, k2, k3 = sp.symbols("k1 k2 k3", real=True)
E = sp.exp(be * sp.cos(t))
f = sp.sin(t) * E
f1 = E * (sp.cos(t) - be * sp.sin(t) ** 2)
f2 = E * sp.sin(t) * (be ** 2 * sp.sin(t) ** 2 - 3 * be * sp.cos(t) - 1)
q2 = be ** 2 * sp.sin(t) ** 2 - 3 * be * sp.cos(t) - 1
f3 = E * (-be * sp.sin(t) ** 2 * q2 + sp.cos(t) * q2 + sp.sin(t) ** 2 * (2 * be ** 2 * sp.cos(t) + 3 * be))
G = f1 * (1 - sp.cos(t))
G1 = f2 * (1 - sp.cos(t)) + f1 * sp.sin(t)
G2 = f3 * (1 - sp.cos(t)) + 2 * f2 * sp.sin(t) + f1 * sp.cos(t)
K = k1 * sp.sin(t) + k2 * sp.sin(2 * t) + k3 * sp.sin(3 * t)
F_, G_, K_ = (sp.Lambda(t, e) for e in (f, G, K))

def gap(x, y):
    u = x + y
    return 2 * (G_(x) + G_(y) + G_(u)) - K_(x) * (F_(y) - F_(u)) - K_(y) * (F_(x) - F_(u)) + K_(u) * (F_(x) + F_(y))

def perm_sum(p):
    import itertools
    return sum(G_(p[i] - p[j]) + K_(p[i] - p[k]) * F_(p[i] - p[j]) for i, j, k in itertools.permutations(range(3)))

def zero(e):
    e = sp.simplify(sp.expand_trig(sp.expand(e)))
    return e == 0 or sp.simplify(e.rewrite(sp.exp)) == 0

checks = {}
checks["f' is the derivative of f"] = zero(sp.diff(f, t) - f1)
checks["f'' as used by the verifier"] = zero(sp.diff(f1, t) - f2)
checks["f''' as used by the verifier"] = zero(sp.diff(f2, t) - f3)
checks["G' and G'' as used by the verifier"] = zero(sp.diff(G, t) - G1) and zero(sp.diff(G1, t) - G2)
checks["f'/f = cot - beta sin"] = zero(f1 / f - (sp.cos(t) / sp.sin(t) - be * sp.sin(t)))
checks["d f/d beta = cos f and d G/d beta as used"] = zero(sp.diff(f, be) - sp.cos(t) * f) and \
    zero(sp.diff(G, be) - (sp.cos(t) * f1 - E * sp.sin(t) ** 2) * (1 - sp.cos(t)))

# half-angle algebra: t1 + t2 + t3 = t1 t2 t3
t1, t2 = sp.symbols("t1 t2", positive=True)
t3 = (t1 + t2) / (t1 * t2 - 1)
P, e2 = t1 * t2 * t3, t1 * t2 + t2 * t3 + t3 * t1
cot = lambda x: (1 - x ** 2) / (2 * x)
sn = lambda x: 2 * x / (1 + x ** 2)
checks["sum of cotangents = (e2 - P^2)/(2P)"] = sp.simplify(cot(t1) + cot(t2) + cot(t3) - (e2 - P ** 2) / (2 * P)) == 0
checks["sum of sines = 4P/(e2 - 1)"] = sp.simplify(sn(t1) + sn(t2) + sn(t3) - 4 * P / (e2 - 1)) == 0
Ps, es = sp.symbols("P e")
checks["3(P^2-e)(e-1) - 16P^2 = (P^2-3e)(3e-19) + 6e(e-9)"] = sp.expand(3 * (Ps ** 2 - es) * (es - 1) - 16 * Ps ** 2 - ((Ps ** 2 - 3 * es) * (3 * es - 19) + 6 * es * (es - 9))) == 0
checks["equality at the equilateral triangle"] = sp.simplify(((Ps ** 2 - es) * (es - 1) / (8 * Ps ** 2)).subs({Ps: 3 * sp.sqrt(3), es: 9}) - sp.Rational(2, 3)) == 0

# kernel identities
checks["gap formula = sum over the six orderings"] = zero(gap(a, b) - perm_sum((0, a, a + b)))
checks["reflection S(a, b) = S(-a, a + b)"] = zero(gap(a, b) - gap(-a, a + b))
checks["cyclic symmetry S(a, b) = S(b, 2pi - a - b)"] = zero(gap(a, b) - gap(b, 2 * sp.pi - a - b))
H = sp.hessian(gap(a, b), (a, b)).subs({a: 0, b: 0})
checks["vertex Hessian = exp(beta)(1 + K'(0)) [[4,2],[2,4]]"] = sp.simplify(H - sp.exp(be) * (1 + k1 + 2 * k2 + 3 * k3) * sp.Matrix([[4, 2], [2, 4]])) == sp.zeros(2, 2)
p, q = sp.symbols("p q", real=True)
checks["(sin p - sin q)^2 + (cos p - cos q)^2 = 2(1 - cos(p - q))"] = zero((sp.sin(p) - sp.sin(q)) ** 2 + (sp.cos(p) - sp.cos(q)) ** 2 - 2 * (1 - sp.cos(p - q)))
tp = 2 * sp.pi / 3
checks["f'(2pi/3) = -exp(-beta/2)(1/2 + 3beta/4)"] = sp.simplify(f1.subs(t, tp) + sp.exp(-be / 2) * (sp.Rational(1, 2) + 3 * be / 4)) == 0
checks["S(T) + 3 S(E) = -(81/4) exp(-beta/2)(beta + 2/3) for every K"] = sp.simplify(gap(tp, tp) + 3 * gap(0, tp) + sp.Rational(81, 4) * sp.exp(-be / 2) * (be + sp.Rational(2, 3))) == 0

# the threshold kernel
K0 = {k1: sp.Rational(-13, 9), k2: sp.Rational(-13, 9), k3: sp.Rational(17, 18)}
star = {be: sp.Rational(-2, 3)}
S0 = gap(a, b).subs(K0)
checks["K0(2pi/3) = 0 and K0'(2pi/3) = 5"] = sp.simplify(K.subs(K0).subs(t, tp)) == 0 and sp.simplify(sp.diff(K, t).subs(K0).subs(t, tp)) == 5
for name, pt in (("T", {a: tp, b: tp}), ("E", {a: 0, b: tp})):
    checks[f"threshold: S({name}) = 0"] = sp.simplify(S0.subs(star).subs(pt)) == 0
    checks[f"threshold: grad S({name}) = 0"] = all(sp.simplify(sp.diff(S0, v).subs(star).subs(pt)) == 0 for v in (a, b))
checks["dS/dbeta at T = -(27/4) e^(1/3)"] = sp.simplify(sp.diff(S0, be).subs(star).subs({a: tp, b: tp}) + sp.Rational(27, 4) * sp.exp(sp.Rational(1, 3))) == 0
checks["dS/dbeta at E = -(9/2) e^(1/3)"] = sp.simplify(sp.diff(S0, be).subs(star).subs({a: 0, b: tp}) + sp.Rational(9, 2) * sp.exp(sp.Rational(1, 3))) == 0
Hs = sp.hessian(S0, (a, b)).subs(star)
values = {}
for name, pt in (("T", {a: tp, b: tp}), ("E", {a: 0, b: tp}), ("V", {a: 0, b: 0})):
    M = sp.simplify(Hs.subs(pt))
    ev = sorted(float(v) for v in M.eigenvals())
    values[f"hessian_eigs_{name}"] = ev
    checks[f"threshold: Hessian at {name} negative definite"] = ev[1] < 0
values["dSdbeta_T"] = float(-sp.Rational(27, 4) * sp.exp(sp.Rational(1, 3)))
values["dSdbeta_E"] = float(-sp.Rational(9, 2) * sp.exp(sp.Rational(1, 3)))

for kname, ok in checks.items():
    print("PASS" if ok else "FAIL", kname)
out = dict(checks={kname: bool(v) for kname, v in checks.items()}, passed=sum(map(bool, checks.values())), total=len(checks), values=values)
json.dump(out, open("../results/symbolic.json", "w"), indent=1)
print(out["passed"], "of", out["total"], values)
sys.exit(0 if out["passed"] == out["total"] else 1)
