"""brief433 stored-model check (bank replay) for the XDL family; independent brute force via lib433.
For every stored model (runs/stored433.json: >= 72 elements, one simple cycle of real row edges, J_C = top) in world
HU_0 + XE, evaluate:
  XDL  = (d atom -> HT at d at every column B, h(B) >= 4, above a sigma-line lam_c with d <= lam_c)
  HubStage_L = (XDL -> u in R_2)     HAS = s_u in R_2     HAS_L = (XDL -> s_u in R_2)
  XDR  = (d atom -> HT at d at every high column above the line lam_c of a sigma-row c with d <= c)
  PIN_R = (u not in R_2 -> d an atom with a pin above the line of a sigma-row through d)
  PIN_L (contradiction-mode P) = (u not in R_2 -> d is an atom and some pin B of d lies above a sigma-line through d)
Prints per-world counts: models | failures.  Samples/stored models only: not evidence."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief433/probes')
from lib433 import load_model, analyse
extra = sys.argv[1:]
st = json.load(open('/home/user/mordor/experiments/amalgamation/brief433/runs/stored433.json'))
paths = [o['path'] for o in st] + extra
cnt = {}
def tally(k, ok):
    a = cnt.setdefault(k, [0, 0]); a[0] += 1; a[1] += (not ok)
for p in paths:
    r = analyse(load_model(p)); L = r['L']; le, h, F = L.le, L.h, L.F
    if not (r['ci']['one_cycle'] and r['ci']['edges_ok'] and r['ci']['Jtop'] and r['HU0'] and r['XE']): continue
    u, d, seq = r['u'], r['d'], r['ci']['seq']
    lines_d = [L.lam(c) for c in seq if le[d][L.lam(c)]]
    pinsL = [B for B in range(L.n) if h[B] >= 4 and le[F[d][B]][d] and any(le[l][B] for l in lines_d)] if h[d] == 1 else []
    xdl = h[d] != 1 or not pinsL
    lines_r = [L.lam(c) for c in seq if le[d][c]]                       # lines of sigma-rows through d
    pinsR = [B for B in pinsL if any(le[l][B] for l in lines_r)]
    xdr = h[d] != 1 or not pinsR
    hub = [t for t in set(r['ci']['eatoms']) if le[t][u]]; su = L.bot
    for t in hub: su = L.join(su, t)
    R2 = r['R'][2]
    for w, inw in (('HU0+XE', True), ('HU0+XE+XDL', xdl), ('HU0+XE+XDR', xdr), ('HU0+XE+XDA', r['XDA']), ('HU1', r['HU1'])):
        if not inw: continue
        tally((w, 'HubStage u in R2'), r['u_R2']); tally((w, 'HAS s_u in R2'), su in R2)
        tally((w, 'PIN_L'), r['u_R2'] or bool(pinsL))
        tally((w, 'PIN_R'), r['u_R2'] or bool(pinsR))
    if p in extra: print(p, 'XDL', xdl, 'XDA', r['XDA'], 'u_R2', r['u_R2'], 's_u_R2', su in R2, 'pinsL', len(pinsL), 'XDR', xdr)
for k in sorted(cnt): print(f'{k[0]:12s} {k[1]:20s} models {cnt[k][0]:3d} failures {cnt[k][1]:3d}')
