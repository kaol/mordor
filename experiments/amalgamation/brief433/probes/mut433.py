"""Stored-model check of the banked mutants used by brief433's lead (lib433 brute force).
For each model: world flags, XDL/XDR, and the mutant statements: BU (b(u) in R_1, the b-route at u alone),
HubStage (u in R_2), HubInt (flat z, d <= z <= u, routing u), HubBelow (flat z <= u routing u)."""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief433/probes')
from lib433 import load_model, analyse
for p in sys.argv[1:]:
    r = analyse(load_model(p)); L = r['L']; le, F, h = L.le, L.F, L.h; u, d = r['u'], r['d']; R1 = r['R'][1]; seq = r['ci']['seq']
    rt = lambda z: z in R1 and (le[u][L.a(z)] or le[F[z][u]][z])
    pins = [B for B in range(L.n) if h[B] >= 4 and le[d][B] and le[F[d][B]][d]] if h[d] == 1 else []
    xdl = not any(any(le[L.lam(c)][B] and le[d][L.lam(c)] for c in seq) for B in pins)
    xdr = not any(any(le[L.lam(c)][B] and le[d][c] for c in seq) for B in pins)
    print(p.split('/')[-1], 'cycle', r['ci']['one_cycle'] and r['ci']['edges_ok'] and r['ci']['Jtop'], 'HU0', r['HU0'], 'HU1', r['HU1'], 'XE', r['XE'],
          'XDA', r['XDA'], 'XDL', xdl, 'XDR', xdr, '| BU', r['BU'], 'HubStage', r['u_R2'],
          'HubInt', any(rt(z) and le[d][z] and le[z][u] for z in range(L.n)), 'HubBelow', any(rt(z) and le[z][u] for z in range(L.n)))
