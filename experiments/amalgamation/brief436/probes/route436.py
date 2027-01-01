"""brief436 anatomy (SAMPLES ONLY, not evidence): in stored models of HU0+XE+HO2 with u in R_2, which flat z route u,
and where do they sit relative to d, the rows through d, their lines, U_c = hingeTop(d,lam_c,lam_p), psi_c (the hinge
points: height-2 psi with d < psi <= lam_c meet (F(d,U_c) v d))?"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bank436 import collect, hyps

res = collect()
cnt = collections.Counter()
tot = 0
for p, r in res:
    if not (r['HU0'] and r['XE']):
        continue
    o = hyps(r)
    if not o['HO2'] or not r['u_in_R2'] or not o['two']:
        continue
    tot += 1
    L = r['L']; le, h, F = L.le, L.h, L.F
    R1 = r['R'][1]
    u, d = r['u'], r['d']
    A = [z for z in R1 if le[u][L.a(z)]]
    Bz = [z for z in R1 if le[F[z][u]][z]]
    rd = r['rows_d']
    lam = {c: L.lam(c) for c in rd}
    U = {c: L.hingeTop(d, lam[c], L.lam(r['pred'][c])) for c in rd}
    psi = {c: [x for x in range(L.n) if h[x] == 2 and le[d][x] and le[x][L.meet(lam[c], L.join(F[d][U[c]], d))]] for c in rd}
    rt = set(A) | set(Bz)
    f = {}
    f['row_d routes'] = any(c in rt for c in rd)
    f['psi routes'] = any(x in rt for c in rd for x in psi[c])
    f['some z>=d routes'] = any(le[d][z] for z in rt)
    f['some z<=lam_c routes'] = any(le[z][lam[c]] for z in rt for c in rd)
    f['some z<=F(d,U_c) routes'] = any(le[z][F[d][U[c]]] for z in rt for c in rd)
    f['b-route exists'] = bool(Bz)
    f['a-route exists'] = bool(A)
    f['F(d,top)=u'] = F[d][L.top] == u
    f['a(d)=bot'] = L.a(d) == L.bot
    f['b(u)=top'] = L.b(u) == L.top
    f['h(u)=4'] = h[u] == 4
    f['HU1'] = r['HU1']
    f['psi_c = c for all c'] = all(psi[c] == [c] for c in rd)
    f['c <= F(d,U_c) v d all c'] = all(le[c][L.join(F[d][U[c]], d)] for c in rd)
    for k, v in f.items():
        cnt[k] += v
print('models (HU0+XE+HO2, d in two sigma-rows, u in R2):', tot)
for k, v in cnt.items():
    print('  %-28s %d' % (k, v))
