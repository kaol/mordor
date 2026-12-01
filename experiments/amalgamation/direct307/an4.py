import json, sys
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation')
import tight_probe as tp
ss = tp.ss
for fn in sys.argv[1:]:
  for M in json.load(open(fn)):
    L = ss.Lat(M['sets']); F = M['F']; n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lamf(x): return next((z for z in desc(x) if h[z] <= 2), None)
    c0, tau, y = M['conf']; m = y
    v = desc(tau); i1 = next(i for i, z in enumerate(v) if h[z] <= 2)
    dm = desc(m); K = next(k for k in range(len(dm)-1) if h[dm[k]] > 2 and le[c0][dm[k]] and not le[c0][dm[k+1]] and le[tau][dm[k+1]]); r, s = dm[K], dm[K+1]
    Y = [L.meet[r][v[i1 - t]] for t in range(i1 + 1)]; ts = next(t for t in range(i1+1) if h[Y[t]] > 2)
    e = F[tau][Y[ts]]
    print(f'n={n} c0={c0} tau={tau} y={y} K={K} | Yh={[h[z] for z in Y]} t*={ts} Y(t*-1)={Y[ts-1]} e={e} e<=m={le[e][m]} | lam(c0)={lamf(c0)} h={h[lamf(c0)] if lamf(c0) is not None else None} Z(c0)={phi[c0]==bot} | lam(y)={lamf(y)} | phi(Y t*-1)={phi[Y[ts-1]]} | Z(y)={phi[y]==bot}')
