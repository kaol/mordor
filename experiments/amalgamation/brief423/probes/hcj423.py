"""SAMPLES ONLY (plus models given as arguments; a model's own stored cycle is used when it has 'sigma').
  covJ(y) = y v join{ b1 : b0 -> b1 an edge of the FULL row graph, atom s = b0 ^ b1 <= y, lam_b0 v lam_b1 <= J_C v y }
  lemma (asserted for every y, never assumed): y <= F(y, J_C v y) and J_C <= covJ(y)  =>  J_C <= a(y)
  HCJ2: some y in R_2 with y <= F(y, J_C v y) and J_C <= covJ(y)        (=> CGS)
  HCJA: some flat z with z <= a(z) and J_C <= covJ(a(z))                (=> CGA)
  HCJF: some flat y with y <= F(y, J_C v y) and J_C <= covJ(y)          (mutant: => J_C <= a(y), y flat = CycleGfpFlat)
  HC2c: the cycle-edge-only form HC2 for comparison"""
import json, sys, hashlib, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief423/probes')
from lib423 import Lat, Model, simple_cycles, load
paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief423/runs/models_in.json')) + sys.argv[1:]
st = collections.Counter(); lats = {}; seen = set(); bad = []
for p in paths:
    d = load(p); key = hashlib.md5(json.dumps([d['sets'], d['F']]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key); lk = tuple(d['sets'])
    if lk not in lats: lats[lk] = Lat(d['sets'])
    M = Model(d, lats[lk]); L = M.L; le, F, A, R, h = L.le, M.F, M.A, M.R, L.h
    if not M.HU(1): continue
    lam = M.lamd
    E = [(b0, b1, L.meet(b0, b1)) for b0 in M.rows for b1 in M.edges_from(b0)]
    E = [(b0, b1, s) for b0, b1, s in E if h[s] == 1]
    cycs = simple_cycles(sorted(M.rows), {c: M.edges_from(c) for c in M.rows}, maxlen=8, cap=3000)
    if 'sigma' in d:
        sig = {int(a): b for a, b in d['sigma'].items()}; c0 = sorted(sig)[0]; C = [c0]
        while sig[C[-1]] != c0: C.append(sig[C[-1]])
        if C not in cycs: cycs = cycs + [C]
    for C in cycs:
        n = len(C); ms = [L.meet(C[i], C[(i + 1) % n]) for i in range(n)]
        J = L.joinall(lam[c] for c in C)
        def covJ(y):
            Jy = L.join(J, y)
            return L.joinall([y] + [b1 for b0, b1, s in E if le[s][y] and le[L.join(lam[b0], lam[b1])][Jy]])
        pre = lambda y: le[y][F[y][L.join(J, y)]]
        ok = lambda y: pre(y) and le[J][covJ(y)]
        for y in range(L.n):
            if ok(y) and not le[J][A[y]]: bad.append((p.split('/')[-1], C, y))
        hc = lambda y: le[y][F[y][y]] and le[J][L.joinall([y] + [C[(i + 1) % n] for i in range(n) if le[ms[i]][y]])]
        st['cycles'] += 1
        st['HCJ2 %s' % any(ok(y) for y in R[2])] += 1
        st['HCJA %s' % any(le[z][A[z]] and le[J][covJ(A[z])] for z in R[1])] += 1
        st['HCJF %s' % any(ok(y) for y in R[1])] += 1
        st['HC2c %s' % any(hc(y) for y in R[2])] += 1
        if len(C) == 9: st['len9: HCJ2 %s HC2c %s' % (any(ok(y) for y in R[2]), any(hc(y) for y in R[2]))] += 1
print(dict(sorted(st.items())))
print('lemma violations', len(bad), bad[:3])
