"""SAMPLES ONLY (stored models; not evidence).  GapOne: for a simple cycle C (edge atoms m_i = c_i meet c_{i+1}, cyclic),
y "has gap <= 1" iff no two cyclically consecutive m_i, m_{i+1} are both NOT <= y.  Lemma (by hand, brief423):
y <= F(y,y) and gap(y) <= 1  ==>  J_C <= a(y)   (asserted on every instance).
Candidates per cycle:
  GOA  : some flat z with z <= a(z) and gap(a(z)) <= 1            (lead; => J_C <= a(a(z)))
  GOD  : some flat z with a(z) <= F(a(z),a(z)) and gap(a(z)) <= 1
  GO2  : some y in R_2 with y <= F(y,y) and gap(y) <= 1
  mutants: AJD (flat z, z <= a(z), every edge atom <= a(z)), GOF (flat y <= F(y,y) with gap(y) <= 1, implies CGS1)."""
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
        J = L.joinall(M.lamd[c] for c in C)
        gap1 = lambda y: not any(not le[ms[i]][y] and not le[ms[(i + 1) % n]][y] for i in range(n))
        diag = lambda y: le[y][F[y][y]]
        for y in range(L.n):
            if diag(y) and gap1(y): assert le[J][A[y]], ('LEMMA FAILS', p, C, y)
        br = 'Jtop' if J == L.top else 'Jlow'
        st[br] += 1
        r = {'GOA': any(le[z][A[z]] and gap1(A[z]) for z in flat),
             'GOD': any(diag(A[z]) and gap1(A[z]) for z in flat),
             'GO2': any(diag(y) and gap1(y) for y in R[2]),
             'AJD': any(le[z][A[z]] and all(le[m][A[z]] for m in ms) for z in flat),
             'GOF': any(diag(y) and gap1(y) for y in flat),
             'CGA': any(le[J][A[z]] or le[J][A[A[z]]] for z in flat)}
        for k, v in r.items():
            st[f'{br} {k} {v}'] += 1
            if not v and len(ex[k]) < 3: ex[k].append((p.split('/')[-1], C))
print(dict(sorted(st.items())))
for k, v in ex.items(): print('fails', k, v)
