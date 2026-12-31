"""SAMPLES ONLY. Split the stored HU_1 simple cycles by J_C = top / J_C != top and report CGA, DOMA, LGR, T_psi per branch."""
import json, sys, hashlib, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief423/probes')
from lib423 import Lat, Model, simple_cycles, load
paths = json.load(open('/home/user/mordor/experiments/amalgamation/brief423/runs/models_in.json')) + sys.argv[1:]
st = collections.Counter(); lats = {}; seen = set(); ex = collections.defaultdict(list)
for p in paths:
    d = load(p); key = hashlib.md5(json.dumps([d['sets'], d['F']]).encode()).hexdigest()
    if key in seen: continue
    seen.add(key); lk = tuple(d['sets'])
    if lk not in lats: lats[lk] = Lat(d['sets'])
    M = Model(d, lats[lk]); L = M.L; le, F, A, R, h = L.le, M.F, M.A, M.R, L.h
    if not M.HU(1): continue
    cyc = simple_cycles(sorted(M.rows), {c: M.edges_from(c) for c in M.rows}, maxlen=8, cap=3000)
    flat = sorted(R[1])
    for C in cyc:
        n = len(C); ms = [L.meet(C[i], C[(i + 1) % n]) for i in range(n)]
        lam = {c: M.lamd[c] for c in C}; J = L.joinall(lam.values())
        br = 'Jtop' if J == L.top else f'J!=top(h{h[J]})'
        st[br + ' cycles'] += 1
        if len(ex[br]) < 4: ex[br].append((p.split('/')[-1], C, J))
        def dom(y):
            T = M.least_prefixed_above(lambda x: F[y][x], J)
            return all(le[F[m][T]][F[y][T]] for m in ms)
        cga = [z for z in flat if le[J][A[z]] or le[J][A[A[z]]]]
        st[br + ' CGA ' + str(bool(cga))] += 1
        st[br + ' DOMA ' + str(any(dom(A[z]) for z in flat))] += 1
        st[br + ' DOMA-trivialT(T=J or top)' + str(any(dom(A[z]) and M.least_prefixed_above(lambda x: F[A[z]][x], J) in (J, L.top) for z in flat))] += 1
        st[br + ' top in R3 ' + str(L.top in R[3])] += 1
print(dict(sorted(st.items())))
for k, v in ex.items(): print(k, v)
