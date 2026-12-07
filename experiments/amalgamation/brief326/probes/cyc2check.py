"""brief run 31: check the §311 localized 2-cycle per-pair closure on a stored model, from the definitions.
Statement (§311, 'new conjecture, one encoding'): a(bot)=bot, ZT, n1, Tb and ColourGain at the two colours c, d of a
2-cycle of atom landings (lambda(c)=d, lambda(d)=c), D_p at every PJ on (c,d)'s frontier  ==>  impossible (no NoFix).
Prints each hypothesis; if all hold, the model refutes the statement."""
import sys; sys.path.insert(0, sys.path[0]); from kan import analyse, load
for p in sys.argv[1:]:
  for k, m in enumerate(load(p)):
    A = analyse(m['sets'], m['F']); L = A['L']; le, h, phi, lam, bot = A['le'], A['h'], A['phi'], A['lam'], A['bot']
    n = A['n']; hi = [y for y in range(n) if h[y] > 2]; F = m['F']
    abot = not any(y != bot and le[y][phi[y]] for y in range(n)); ZT = all(h[y] <= 2 for y in A['Z'])
    n1 = any(h[y] == 2 for y in A['Z'])
    cyc = [(c, d) for c in A['cols'] for d in A['cols'] if c < d and lam[c] == d and lam[d] == c]
    PJ = {z for z in A['Z'] if h[z] == 2 and sum(le[c][z] for c in A['cols']) >= 2}
    for c, d in cyc:
        u, w = A['desc'](c), A['desc'](d); I = u.index(d); J = w.index(c)
        fr = {lam[c], lam[d]}
        for j in range(1, I):
            for kk in range(1, J):
                z = L.meet[u[j]][w[kk]]
                if h[z] <= 2 and h[L.meet[u[j-1]][w[kk]]] > 2 and h[L.meet[u[j]][w[kk-1]]] > 2: fr.add(z)
        tb = all(not le[F[x][y]][x] for x in (c, d) for y in hi)
        cg = all(any(e != x and le[e][lam[x]] for e in A['cols']) for x in (c, d))
        dpfr = all(A['dp'](z) for z in fr if z in PJ)
        print(f"{p.split('/')[-1]}#{k} cycle {c},{d}: a(bot)=bot {abot} ZT {ZT} n1 {n1} Tb {tb} CG {cg} frontier {sorted(fr)} PJs {sorted(fr & PJ)} Dp-at-PJs {dpfr} join {L.join[c][d]} h{h[L.join[c][d]]} -> {'REFUTES' if all((abot, ZT, n1, tb, cg, dpfr)) else 'outside'}")
