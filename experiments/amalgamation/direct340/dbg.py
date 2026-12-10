import sys, json
sys.path.insert(0, '..'); import ks_probe as K; ss = K.ss
m = json.load(open(sys.argv[1]))[0]; F = m['F']; L = ss.Lat(m['sets'])
need = set(K.GUARDS['EC4m'])
S, g, readF = K.encode(L, need, None, frozenset(['noCG']))
# find b var ids via readF closure: access V through encode? use readF cells
V = readF.__closure__
import inspect
cv = dict(zip(readF.__code__.co_freevars, [c.cell_contents for c in readF.__closure__]))
Vd = cv['V']; n = L.n; le = L.le; h = L.rank
ass = []
for x in range(n):
    if h[x] > 2: continue
    for y in range(n):
        for u in range(n):
            k = ('b', x, y, u)
            if k in Vd: ass.append(Vd[k] if le[u][F[x][y]] else -Vd[k])
acc = []
for gk in ['w0', 'nsl', 'H', 'ec3', 'ecn', 'ecc', 'ecT']:
    acc.append(g[gk]); print(gk, S.solve(assumptions=ass + acc))
print('free after', S.solve(assumptions=acc))
S3, g3, r3 = K.encode(L, need, None, frozenset(['noCG']))
print('fresh free', S3.solve(assumptions=[g3[k] for k in ['w0', 'nsl', 'H', 'ec3', 'ecn', 'ecc', 'ecT']]))
print(len(ass), sum(1 for a in ass if a > 0))
