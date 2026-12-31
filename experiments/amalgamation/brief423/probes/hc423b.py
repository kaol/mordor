"""SAMPLES ONLY.  Which z certify HingeCover, by action:  Y = {a(z) : z flat, z <= a(z)}.
  MAXALL: every maximal element of Y has hc;  ROWZ: some flat row c of C with c <= a(c) has hc(a(c));
  ATOMZ: some edge atom m with m <= a(m) has hc(a(m));  ANYHC: some y in Y has hc (= HCA)."""
import json, sys, hashlib, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief423/probes')
from lib423 import Lat, Model, simple_cycles, load
paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief423/runs/models_in.json')) + sys.argv[1:]
st = collections.Counter(); lats = {}; seen = set()
for p in paths:
    d = load(p); key = hashlib.md5(json.dumps([d['sets'], d['F']]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key); lk = tuple(d['sets'])
    if lk not in lats: lats[lk] = Lat(d['sets'])
    M = Model(d, lats[lk]); L = M.L; le, F, A, R = L.le, M.F, M.A, M.R
    if not M.HU(1): continue
    flat = sorted(R[1]); Y = sorted({A[z] for z in flat if le[z][A[z]]})
    Ymax = [y for y in Y if not any(y != y2 and le[y][y2] for y2 in Y)]
    for C in simple_cycles(sorted(M.rows), {c: M.edges_from(c) for c in M.rows}, maxlen=9, cap=3000):
        n = len(C); ms = [L.meet(C[i], C[(i + 1) % n]) for i in range(n)]
        J = L.joinall(M.lamd[c] for c in C)
        hc = lambda y: le[J][L.joinall([y] + [C[(i + 1) % n] for i in range(n) if le[ms[i]][y]])]
        st['cycles'] += 1
        st['ANYHC %s' % any(hc(y) for y in Y)] += 1
        st['MAXALL %s' % all(hc(y) for y in Ymax)] += 1
        st['ROWZ %s' % any(le[c][A[c]] and hc(A[c]) for c in C if c in R[1])] += 1
        st['ATOMZ %s' % any(le[m][A[m]] and hc(A[m]) for m in set(ms))] += 1
        st['J=top %s' % (J == L.top)] += 1
print(dict(sorted(st.items())))
