"""brief433 bank replay (stored models, no search; size bound = each stored model).  For every stored model with a single
simple cycle, J_C = top (runs/stored433.json), evaluate candidate witness families for the hub u = F(bot,top) entering
R_2: 'routes(z)' = z in R_1 and (u <= a(z) or F(z,u) <= z).  Prints, per world (HU0+XE+XDA; HU1), models in world and
failures of each candidate."""
import json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib433 import load_model, analyse
base = '/home/user/mordor/experiments/amalgamation/'
st = json.load(open(base + 'brief433/runs/stored433.json'))
def fams(r):
    L = r['L']; F, le, h, bot, top, n = L.F, L.le, L.h, L.bot, L.top, L.n
    u, d = r['u'], r['d']; R1 = r['R'][1]; ci = r['ci']; seq = ci['seq']; sig = ci['sig']; ea = ci['eatoms']
    U = set(r['U'])
    ra = lambda z: z in R1 and le[u][L.a(z)]
    rb = lambda z: z in R1 and le[F[z][u]][z]
    rt = lambda z: ra(z) or rb(z)
    lines = [L.lam(c) for c in seq]
    c = {}
    c['edge atom routes'] = any(rt(t) for t in ea)
    c['edge atom a-route'] = any(ra(t) for t in ea)
    c['row routes'] = any(rt(x) for x in seq)
    c['line routes'] = any(rt(x) for x in lines)
    c['flat z<=u routes'] = any(rt(z) for z in R1 if le[z][u])
    c['flat z<=u a-route'] = any(ra(z) for z in R1 if le[z][u])
    c['flat z>=d routes'] = any(rt(z) for z in R1 if le[d][z])
    c['flat atom routes'] = any(rt(z) for z in R1 if h[z] == 1)
    c['flat h<=2 routes'] = any(rt(z) for z in R1 if h[z] <= 2)
    c['flat h<=3 routes'] = any(rt(z) for z in R1 if h[z] <= 3)
    c['flat in U (UR1)'] = any(z in U for z in R1)
    c['join of 2 edge atoms routes'] = any(rt(L.join(s, t)) for s in ea for t in ea)
    c['flat z with z^u = d routes'] = any(rt(z) for z in R1 if L.meet(z, u) == d)
    c['flat z, z^u=bot or atom, routes'] = any(rt(z) for z in R1 if h[L.meet(z, u)] <= 1)
    c['flat z above an edge atom, routes'] = any(rt(z) for z in R1 if any(le[t][z] for t in ea))
    c['flat z above a hub edge atom (m<=u)'] = any(rt(z) for z in R1 if any(le[t][z] and le[t][u] for t in ea))
    c['flat z above a non-hub edge atom'] = any(rt(z) for z in R1 if any(le[t][z] and not le[t][u] for t in ea))
    c['u <= F(z,u) for flat z'] = any(le[u][F[z][u]] for z in R1)
    c['every maximal flat z routes'] = all(rt(z) for z in R1 if not any(le[z][w] and w != z for w in R1))
    c['some maximal flat z routes'] = any(rt(z) for z in R1 if not any(le[z][w] and w != z for w in R1))
    c['HubStage (u in R_2)'] = r['u_R2']
    c['CGS_top (U n R2)'] = len(r['UR2']) > 0
    c['TopCore'] = any(F[L.a(z)][top] == top for z in R1)
    return c
res = {}
for o in st:
    r = analyse(load_model(base + o['path']))
    worlds = []
    if r['HU0'] and r['XE'] and r['XDA']: worlds.append('HU0+XE+XDA')
    if r['HU1']: worlds.append('HU1')
    if r['HU0'] and r['XE'] and not r['XDA']: worlds.append('HU0+XE,notXDA')
    if not worlds: continue
    c = fams(r)
    for w in worlds:
        R = res.setdefault(w, {'models': 0})
        R['models'] += 1
        for k, v in c.items():
            R.setdefault(k, []); 
            if not v: R[k].append(o['path'].split('/')[-1])
for w, R in res.items():
    print('== world', w, 'models in world:', R['models'])
    for k, v in R.items():
        if k == 'models': continue
        print('   %-42s failures %2d  %s' % (k, len(v), ' '.join(v[:3])))
