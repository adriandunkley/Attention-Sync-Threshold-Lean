"""Development stage (BootLoops loop, step 1): build the table of certificates.

* (-2/3, -0.63]: the threshold kernel K0 = -(13/9)(sin t + sin 2t) + (17/18) sin 3t.
* [-0.63, END]: greedy.  From the current left end, take the widest beta interval on which an LP
  kernel with few harmonics, rounded to two decimals, passes the interval verifier.

beta is kept in integer micro-units so that neighbouring intervals share endpoints exactly."""
from __future__ import annotations
import json, math, sys, time
import numpy as np
import certificate as C

UNIT = 10 ** 6
WIDTHS = (500000, 400000, 300000, 200000, 150000, 100000, 70000, 50000, 30000, 20000, 10000, 5000, 2000)

def fl(m, up):
    v = m / UNIT
    return math.nextafter(v, math.inf) if up else math.nextafter(v, -math.inf)

def greedy(start, end, groups=((2, 3), (4, 5, 6), (8, 10, 12))):
    """Fewest harmonics first; within a group of sizes, the widest interval that verifies."""
    out, lo = [], start
    while lo < end:
        found = None
        for group in groups:
            for w in WIDTHS:
                hi = min(lo + w, end)
                for MK in group:
                    k, eps = C.build(fl(lo, False), fl(hi, True), MK=MK)
                    if k is None:
                        continue
                    k100 = [int(round(v / C.SCALE * 100)) for v in k]
                    while k100 and k100[-1] == 0:
                        k100.pop()
                    res = C.verify(k100, 100, fl(lo, False), fl(hi, True))
                    if res["ok"]:
                        found = dict(type="regular", lo=[lo, UNIT], hi=[hi, UNIT], k=k100, scale=100,
                                     dev=dict(lp_margin=eps, **res))
                        break
                if found:
                    break
            if found:
                break
        if not found:
            print("stuck at", lo / UNIT); break
        out.append(found); lo = found["hi"][0]
        print(f"  [{found['lo'][0]/UNIT:+.3f}, {found['hi'][0]/UNIT:+.3f}]  k/100 = {found['k']}  lp margin {found['dev']['lp_margin']:.3f} "
              f"pieces {found['dev']['pieces']} boxes {found['dev']['boxes']}", flush=True)
    return out

if __name__ == "__main__":
    end = int(sys.argv[1]); out_path = sys.argv[2]
    t0 = time.time()
    e_hi = -630000
    res = C.verify_endpoint([-26, -26, 17], 18, fl(e_hi, True))
    assert res["ok"], res
    certs = [dict(type="endpoint", lo=[-2, 3], hi=[e_hi, UNIT], k=[-26, -26, 17], scale=18, dev=res)]
    print(f"  (-2/3, {e_hi/UNIT}]  k/18 = [-26, -26, 17]  {res}", flush=True)
    certs += greedy(e_hi, end)
    json.dump(dict(unit=UNIT, certificates=certs), open(out_path, "w"), indent=1)
    print(f"{len(certs)} certificates, covered up to {certs[-1]['hi'][0]/UNIT}, {time.time()-t0:.0f}s")
