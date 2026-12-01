import json, sys, glob
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation')
import tight_probe as tp
ss = tp.ss
for fn in sys.argv[1:]:
  for M in json.load(open(fn)):
    L = ss.Lat(M['sets']); F = M['F']; n, le, h, bot, top = L.n, L.le, L.rank, L.bot, L.top
    phi = F[bot]; Zs = {y for y in range(n) if phi[y] == bot}
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lam(x):
        d = desc(x); i = next(i for i, z in enumerate(d) if h[z] <= 2); return d[i], i, d
    c0, t1 = M['conf']; m = L.join[c0][t1]
    A = M['anatomy']; t2s = A['univ_fail']
    lm, im, dm = lam(m)
    j = max(k for k in range(len(dm)) if le[m][dm[k]])  # leaving step
    r, s = dm[j], dm[j+1]
    atoms_m = [a for a in range(n) if h[a] == 1 and le[a][m]]
    out = []
    for t2 in t2s:
        l2, i2, d2 = lam(t2)
        out.append(f't2={t2}: lam={l2} h={h[l2]} inZ={l2 in Zs} t2<=lam={le[t2][l2]} i2={i2} t2<=s={le[t2][s]} t2<=phi(r)={le[t2][phi[r]]} t2<=lam(m)={le[t2][lm]}')
    l1, i1, d1 = lam(t1); l0, i0, d0 = lam(c0)
    print(f'n={n} c0={c0} t1={t1} m={m} atoms(m)={atoms_m} | lam(m)={lm} h={h[lm]} inZ={lm in Zs} phi(lam m)={phi[lm]} i(m)={im} | j={j} i0={i0} i1={i1} r={r} s={s} h(s)={h[s]} atoms<=s={[a for a in atoms_m if le[a][s]]} phi(r)={phi[r]} | F(c0,r)={F[c0][r]} F(t1,r)={F[t1][r]} | ' + '; '.join(out))
