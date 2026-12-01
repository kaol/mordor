import json, sys
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation')
import tight_probe as tp
ss = tp.ss
for fn in sys.argv[1:]:
  for M in json.load(open(fn)):
    L = ss.Lat(M['sets']); F = M['F']; n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    c0, tau = M['conf']; m = L.join[c0][tau]
    v = desc(tau); i1 = next(i for i, z in enumerate(v) if h[z] <= 2)
    dm = desc(m); j = max(k for k in range(len(dm)) if le[m][dm[k]]); r, s = dm[j], dm[j+1]
    Y = [L.meet[r][v[i1 - t]] for t in range(i1 + 1)]; ts = next(t for t in range(i1+1) if h[Y[t]] > 2)
    print(f'tau<=v_k: {[le[tau][z] for z in v[:i1]]} | Y_(t*-1)==m: {Y[ts-1]==m} t*={ts} | F(tau,Y_t*)={F[tau][Y[ts]]} tau={tau}')
