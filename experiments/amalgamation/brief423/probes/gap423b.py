"""SAMPLES ONLY.  Extremal forms of GapOneGfp on the stored HU_1 simple cycles:
  MAXALL : every maximal element of Y = {a(z) : z flat, z <= a(z)} has gap <= 1
  MAXSOME: some maximal element of Y has gap <= 1  (= GOA)
  ESC    : distribution of the number of escaping atoms / max escaping run over the GOA witnesses
  LINE   : some GOA witness z has lam_c <= a(z) for a flat row c;  ROWCOV: a(z) >= some flat row
  JOIN   : the join of all y in Y has gap 0 (all edge atoms below it)"""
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
    Y = sorted({A[z] for z in flat if le[z][A[z]]})
    Ymax = [y for y in Y if not any(y != y2 and le[y][y2] for y2 in Y)]
    for C in cyc:
        n = len(C); ms = [L.meet(C[i], C[(i + 1) % n]) for i in range(n)]
        esc = lambda y: [i for i in range(n) if not le[ms[i]][y]]
        gap1 = lambda y: not any(not le[ms[i]][y] and not le[ms[(i + 1) % n]][y] for i in range(n))
        st['cycles'] += 1
        st['MAXALL ' + str(all(gap1(y) for y in Ymax))] += 1
        if not all(gap1(y) for y in Ymax) and len(ex['MAXALL']) < 3: ex['MAXALL'].append((p.split('/')[-1], C, [(y, esc(y)) for y in Ymax]))
        st['MAXSOME ' + str(any(gap1(y) for y in Ymax))] += 1
        st['#Ymax=%d' % len(Ymax)] += 1
        wit = [z for z in flat if le[z][A[z]] and gap1(A[z])]
        st['min #escapes over GOA witnesses = %d' % min(len(esc(A[z])) for z in wit)] += 1
        st['distinct atoms = %d, length %d' % (len(set(ms)), n)] += 1
        FR = [c for c in C if c in R[1]]
        st['LINE ' + str(any(le[M.lamd[c]][A[z]] for z in wit for c in FR))] += 1
        st['JOIN gap0 ' + str(all(le[m][L.joinall(Y)] for m in ms))] += 1
        st['witness heights ' + str(sorted({h[z] for z in wit}))] += 1
print(dict(sorted(st.items())))
for k, v in ex.items(): print('EX', k, v)
