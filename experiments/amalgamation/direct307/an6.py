import json, sys, collections
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation')
import tight_probe as tp
ss = tp.ss
C = collections.Counter()
for fn in sys.argv[1:]:
  for M in json.load(open(fn)):
    L = ss.Lat(M['sets']); F = M['F']; n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    c0, tau = M['conf']; m = L.join[c0][tau]
    dm = desc(m); j = max(k for k in range(len(dm)) if le[m][dm[k]]); r, s = dm[j], dm[j+1]
    v = desc(tau); i1 = next(i for i, z in enumerate(v) if h[z] <= 2)
    Y = [L.meet[r][v[i1 - t]] for t in range(i1 + 1)]; ts = next(t for t in range(i1+1) if h[Y[t]] > 2)
    P = Y[ts-1]; e = F[tau][Y[ts]]
    C[(h[P], P == m, e == tau, h[v[i1]], v[i1] == m)] += 1
print('(h(P), P==m, F(tau,Y*)==tau, h(lam tau), lam tau == m):', dict(C))
