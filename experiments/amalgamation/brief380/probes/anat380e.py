"""brief380 anat380e.py (anatomy of given models; no search; not evidence): for every edge of every simple cycle,
J = lam_c v lam_e, h(J), phi(J) = F(bot,J) <= J ?, bridge below J ?, J full ?, phi(lam), psi(lam), and the height-(k+1)
points below J with flat (phi = bot) / full flags.  usage: python3 anat380e.py FILE.json ..."""
import json, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from vrf380 import lattice
def anat(m):
    sets, F, k = m['sets'], m['F'], int(m['k'])
    n, le, J, bot, top, h = lattice(sets)
    def lam(q):
        u = top
        for _ in range(4 * n):
            if h[u] <= k + 1: return u
            u = F[q][u]
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and lam(q) != q]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    cyc = []
    def dfs(s0, p, seen):
        for e in E[p[-1]]:
            if e == s0: cyc.append(list(p))
            elif e > s0 and e not in seen: seen.add(e); p.append(e); dfs(s0, p, seen); p.pop(); seen.discard(e)
    for s0 in rows: dfs(s0, [s0], {s0})
    brs = [r for r in range(n) if F[bot][r] == bot and F[r][top] == top]
    M = lambda x, y: [t for t in range(n) if le[t][x] and le[t][y] and all(le[u][t] for u in range(n) if le[u][x] and le[u][y])][0]
    u1 = F[bot][top]
    print('  n', n, 'H', h[top], 'u1', u1, 'h', h[u1], 'u1 bridge', u1 in brs, 'bridges', brs)
    for cy in cyc:
        print('  cycle', cy)
        for i, c in enumerate(cy):
            e = cy[(i + 1) % len(cy)]; f = cy[(i + 2) % len(cy)]; j = J[lam(c)][lam(e)]
            below3 = [(t, 'flat' if F[bot][t] == bot else '-', 'full' if F[t][top] == top else '-') for t in range(n) if h[t] == k + 1 and le[t][j]]
            print('   %d->%d J=%d h=%d phiJ=%d(h%d)%s bridged=%s Jfull=%s | lam_e=%d phi=%d psi_full=%s | e^f=%d h%d | phiLe<=e^f %s | below: %s' % (
                c, e, j, h[j], F[bot][j], h[F[bot][j]], ' prefixed' if le[F[bot][j]][j] else ' NOTprefixed',
                any(le[r][j] for r in brs), F[j][top] == top, lam(e), F[bot][lam(e)], F[lam(e)][top] == top,
                M(e, f), h[M(e, f)], le[F[bot][lam(e)]][M(e, f)], below3))
for fn in sys.argv[1:]:
    D = json.load(open(fn)); D = D if isinstance(D, list) else [D]
    for m in D:
        if isinstance(m, dict) and 'F' in m: print(fn.split('/')[-1]); anat(m)
