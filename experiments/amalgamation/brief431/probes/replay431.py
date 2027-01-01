"""brief431 bank replay: every stored model (bank/*.json, brief431/cex/*.json) with a simple cycle and J_C = top,
evaluated on the candidates of brief431 (independent brute force via lib431/chk431).
  HubStage_d : HU0 & XE & (h(d)=1 -> HT(d))  ==>  u in R_2            (lead)
  CGStop_e   : HU0 & XE                       ==>  some y in R_2 with F(y,top) = top
  TopCore_d  : HU0 & XE & (h(d)=1 -> HT(d))  ==>  TopCore
  HubOrCore  : HU0 & XE                       ==>  TopCore or b(u) in R_1     (refuted at 128: cex/huborcore_*)
  TopCore_XD : HU0 & XE & (d=bot or F(d,u) not<= d) ==> TopCore                (refuted at 128: same models)
Prints per model: which hypotheses hold and which candidates FAIL in their world (a failure = a refutation)."""
import sys, glob, os
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief431/probes')
from chk431 import check
base = '/home/user/mordor/experiments/amalgamation/'
fs = sorted(glob.glob(base + 'bank/*.json')) + sorted(glob.glob(base + 'brief431/cex/*.json'))
seen = set(); n_world = {}; n_fail = {}
for f in fs:
    try:
        o, M, C, W = check(f)
    except Exception:
        continue
    if not (o['simple'] and o['Jtop']):
        continue
    key = (str(M.F)[:4000], str(C.c))
    if key in seen:
        continue
    seen.add(key)
    F, le, top, bot = M.F, M.le, M.top, M.bot
    u = F[bot][top]; d = F[bot][u]; R1, R2 = W['R'][1], W['R'][2]
    xda = M.h[d] != 1 or M.HT(d)
    xd = d == bot or not le[F[d][u]][d]
    e0 = o['HU0'] and o['XE']
    tests = {'HubStage_d': (e0 and xda, o['U2']),
             'CGStop_e': (e0, any(F[y][top] == top for y in R2)),
             'TopCore_d': (e0 and xda, o['TC']),
             'HubOrCore': (e0, o['TC'] or M.b(u) in R1),
             'TopCore_XD': (e0 and xd, o['TC'])}
    fails = [k for k, (hyp, concl) in tests.items() if hyp and not concl]
    for k, (hyp, concl) in tests.items():
        n_world[k] = n_world.get(k, 0) + int(hyp); n_fail[k] = n_fail.get(k, 0) + int(hyp and not concl)
    print(os.path.basename(f)[:40].ljust(40), 'n', o['n'], 'HU0', int(o['HU0']), 'XE', int(o['XE']), 'XDA', int(xda), 'XD', int(xd),
          'HU1', int(o['HU1']), '| fails:', fails, flush=True)
print('models', len(seen))
for k in n_world:
    print(f'  {k}: models in world {n_world[k]}, failures {n_fail[k]}')
