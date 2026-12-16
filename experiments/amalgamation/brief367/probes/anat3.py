"""brief367 bank anatomy 3 (no search): where the one-map hinge at the meet s = ⨅C fails.
T = least F(s,·)-prefixed element above all lines of the cycle; φ(T) = F(s,T); hinge kernels c ⊓ φ(T) per row;
diagonal points (meets of non-adjacent lines of height k) and their type; for every height-k point p on a line:
descent of p (heights)."""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief367/probes')
from bf import load

for fn in sys.argv[1:]:
    m = load(fn); k = m.k; h = m.h; n = m.n; F = m.F; top = m.top; le = m.le; L = m.L
    if not m.core: continue
    cl = [c for c in m.simple_cycles() if m.chordless(c)]
    print('==', fn.split('/')[-1])
    for cy in cl[:2]:
        M = len(cy); lines = [m.lam[c] for c in cy]; s = m.meet(cy)
        Lam = m.join(lines)
        T = min((t for t in range(n) if le[Lam][t] and le[F[s][t]][t]), key=lambda t: h[t])
        cands = [t for t in range(n) if le[Lam][t] and le[F[s][t]][t]]
        T = m.meet(cands)
        phT = F[s][T]
        print('  cycle', cy, 'meet', s, 'Λ', Lam, h[Lam], 'T', T, h[T], 'φ(T)', phT, h[phT], 'kernels', [(c, L.meet[c][phT], h[L.meet[c][phT]]) for c in cy])
        diag = {}
        for i in range(M):
            for j in range(i + 2, M):
                if (j + 1) % M == i: continue
                p = L.meet[lines[i]][lines[j]]
                if h[p] == k: diag[(i, j)] = p
        def typ(p):
            if p in cy: return 'C'
            if p in m.rows: return 'R'
            if F[p][top] == top: return 'F' + ('b' if F[0][p] == 0 else '')
            d = m.desc(p); return 'D' + str([h[x] for x in d][:5])
        print('   diagonal points', {ij: (p, typ(p)) for ij, p in diag.items()})
