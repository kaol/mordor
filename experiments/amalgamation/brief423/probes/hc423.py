"""SAMPLES ONLY.  HingeCover on the stored HU_1 simple cycles (length <= 8 in the full row graph).
  hc(y): J_C <= y v join{c_{i+1} : m_i <= y};  HCA: flat z <= a(z) with hc(a(z));  HCF: flat diag y with hc(y) (mutant);
  GOA for comparison; lemma: every diag y with hc(y) has J_C <= a(y) (asserted, never assumed)."""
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
    st['models'] += 1
    for C in simple_cycles(sorted(M.rows), {c: M.edges_from(c) for c in M.rows}, maxlen=8, cap=3000):
        n = len(C); ms = [L.meet(C[i], C[(i + 1) % n]) for i in range(n)]
        J = L.joinall(M.lamd[c] for c in C)
        hc = lambda y: le[J][L.joinall([y] + [C[(i + 1) % n] for i in range(n) if le[ms[i]][y]])]
        gap1 = lambda y: not any(not le[ms[i]][y] and not le[ms[(i + 1) % n]][y] for i in range(n))
        diag = lambda y: le[y][F[y][y]]
        for y in range(L.n):
            if diag(y) and hc(y): assert le[J][A[y]], (p, C, y)
        st['cycles'] += 1
        st['HCA %s' % any(le[z][A[z]] and hc(A[z]) for z in R[1])] += 1
        st['HCF %s' % any(diag(y) and hc(y) for y in R[1])] += 1
        st['GOA %s' % any(le[z][A[z]] and gap1(A[z]) for z in R[1])] += 1
print(dict(sorted(st.items())))
