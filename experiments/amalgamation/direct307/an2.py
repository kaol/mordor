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
    c0, tau = M['conf']; m = L.join[c0][tau]
    dm = desc(m); j = max(k for k in range(len(dm)) if le[m][dm[k]]); r, s = dm[j], dm[j+1]
    v = desc(tau); i1 = next(i for i, z in enumerate(v) if h[z] <= 2)
    Y = [L.meet[r][v[i1 - t]] for t in range(i1 + 1)]
    bad = [B for B in range(n) if h[B] > 2 and le[F[tau][B]][tau]]
    print(f'n={n} c0={c0} tau={tau} m={m} j={j} i1={i1} r={r} s={s} | Y heights {[h[y] for y in Y]} | F(tau,Y_t) {[F[tau][y] for y in Y]} | Tb viol at {[(B, h[B], F[tau][B], le[B][r], [t for t in range(len(Y)) if Y[t]==B]) for B in bad]} | v={v[:i1+1]} hv={[h[z] for z in v[:i1+1]]}')
