"""brief367 bank anatomy 2 (no search): per chordless cycle, per line λ_c: F(λ,⊤), a(λ), b(λ), F(⊥,λ), stage of λ;
per edge c->e: high predecessors d_c, d_e, edge meet m, F(m, d_c), F(e, d_c); height-k points on each line and
their type (cycle row / other row / full point / other)."""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief367/probes')
from bf import load

for fn in sys.argv[1:]:
    m = load(fn); k = m.k; h = m.h; n = m.n; F = m.F; top = m.top; le = m.le; L = m.L
    if not m.core: continue
    cl = [c for c in m.simple_cycles() if m.chordless(c)]
    print('==', fn.split('/')[-1], 'HU2', m.HU(2))
    stg = lambda x: next((j for j in range(len(m.R)) if x in m.R[j]), None)
    for cy in cl[:2]:
        M = len(cy)
        print('  cycle', cy)
        for i, c in enumerate(cy):
            e = cy[(i + 1) % M]; lc = m.lam[c]; d = m.prev_high(c); mm = L.meet[c][e]
            pts = [p for p in range(n) if h[p] == k and le[p][lc]]
            typ = {p: ('C' if p in cy else 'R' if p in m.rows else 'F' if F[p][top] == top else 'o') + ('b' if F[0][p] == 0 else '') for p in pts}
            print(f'   {c}->{e} lam {lc} F(lam,T) {F[lc][top]} a(lam) {m.A[lc]} b(lam) {m.B[lc]} F(0,lam) {F[0][lc]} stg(lam) {stg(lc)} | d_c {d} h{h[d]} m {mm} F(m,d) {F[mm][d]} F(e,d) {F[e][d]} F(c,lam) {F[c][lc]} | pts {typ}')
