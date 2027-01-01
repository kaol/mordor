"""Independent check (lib433 brute force) of HubBelow on a model: prints whether some flat z <= u has u <= a(z) or
F(z,u) <= z, and where u's witnesses lie."""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief433/probes')
from lib433 import load_model, analyse
r = analyse(load_model(sys.argv[1])); L = r['L']; le, F = L.le, L.F; u = r['u']; R1 = r['R'][1]
W = [z for z in R1 if le[u][L.a(z)] or le[F[z][u]][z]]
print({k: r[k] for k in ('HU0', 'HU1', 'XE', 'XDA', 'u_R2', 'hu', 'hd')}, 'cycle ok', r['ci']['one_cycle'] and r['ci']['edges_ok'] and r['ci']['Jtop'])
print('witnesses of u', len(W), 'below u', sum(le[z][u] for z in W), 'min heights', sorted(L.h[z] for z in W)[:5], 'u <= a(z) for all', all(le[u][L.a(z)] for z in W))
