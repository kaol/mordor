"""brief385 anat385e.py (samples; exact per fixed model): change lines (edge c -> e with c ⊓ e ⊓ u = ⊥) are flat
(lemma changeLine_flat); per simple cycle: change edges, their lines' fullness; F(⊥,λ_c) ≤ c ⊓ e ⊓ u check."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief385/probes')
from anat385 import analyse
for fn in sys.argv[1:]:
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    out, (n, le, meet, join, h, top, F, X, E, lam, u, W, tr, HTup) = analyse(m, fn.split('/')[-1], verbose=False)
    V = out['S'] or out['Sall']
    cyc = []
    def dfs(s0, path):
        for e in E[path[-1]]:
            if e == s0 and len(path) > 2: cyc.append(list(path))
            elif e > s0 and e not in path and e in V and len(cyc) < 3000: dfs(s0, path + [e])
    for s0 in V: dfs(s0, [s0])
    lemma_ok = True; summ = []
    for cy in cyc:
        ed = [(cy[i], cy[(i + 1) % len(cy)]) for i in range(len(cy))]
        for c, e in ed:
            if not le[F[0][lam(c)]][meet[meet[c][e]][u]]: lemma_ok = False
        ch = [(c, e) for c, e in ed if meet[meet[c][e]][u] == 0]
        summ.append((len(cy), len(ch), sum(F[lam(c)][top] == top for c, e in ch), sum(F[lam(c)][top] == top and F[0][lam(c)] == 0 for c, e in ed)))
    print(fn.split('/')[-1], 'u flat', F[0][u] == 0, 'h(u)', h[u], 'HU1', out['HU1'], 'S', bool(out['S']), 'lemma F(⊥,λc) ≤ c⊓e⊓u holds:', lemma_ok,
          '(len, #change edges, #full change lines, #bridge lines):', sorted(set(summ))[:6])
