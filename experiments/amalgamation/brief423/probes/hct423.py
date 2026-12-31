"""SAMPLES ONLY (plus the banked/new 128 models given as arguments).
  cov(y) = y v join{ b1 : b0 -> b1 an edge of the FULL row graph with atom b0 ^ b1 <= y }
  lemma (asserted on every y, never assumed): y <= F(y,top) and cov(y) = top  =>  F(y,top) = top  (hinge at T = top)
  HCT2: some y in R_2 with y <= F(y,top) and cov(y) = top  (=> a(y) = top => CGS)
  HCTA: some flat z with cov(a(z)) = top and a(z) <= F(a(z),top)   HCTF: some flat y with y <= F(y,top), cov(y) = top (mutant)"""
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
    M = Model(d, lats[lk]); L = M.L; le, F, A, R, h, top = L.le, M.F, M.A, M.R, L.h, L.top
    if not M.HU(1): continue
    E = [(b0, b1, L.meet(b0, b1)) for b0 in M.rows for b1 in M.edges_from(b0)]
    cov = lambda y: L.joinall([y] + [b1 for b0, b1, s in E if h[s] == 1 and le[s][y]])
    pre = lambda y: le[y][F[y][top]]
    for y in range(L.n):
        if pre(y) and cov(y) == top and F[y][top] != top: bad.append((p, y))
    cyc = simple_cycles(sorted(M.rows), {c: M.edges_from(c) for c in M.rows}, maxlen=9, cap=3000)
    if not cyc and 'sigma' in d:
        sig = {int(a): b for a, b in d['sigma'].items()}; c0 = sorted(sig)[0]; C = [c0]
        while sig[C[-1]] != c0: C.append(sig[C[-1]])
        cyc = [C]
    if not cyc: continue
    st['models with cycle'] += 1
    hct2 = any(pre(y) and cov(y) == top for y in R[2])
    st['HCT2 %s' % hct2] += 1
    st['HCTA %s' % any(pre(A[z]) and cov(A[z]) == top for z in R[1])] += 1
    st['HCTF %s' % any(pre(y) and cov(y) == top for y in R[1])] += 1
    Js = {L.joinall(M.lamd[c] for c in C) for C in cyc}
    st['some cycle J=top %s' % (top in Js)] += 1
    if not hct2: st['HCT2 fails; cycles with J=top: %s' % (top in Js)] += 1
print(dict(sorted(st.items())))
print('lemma violations', bad[:5], len(bad))
