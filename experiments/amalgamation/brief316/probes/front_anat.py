"""Samples only: do the refuted located families hold in stored ONE-DEFECT models (bank replay in the pinned world)?
For each one-defect model (W0^(1) + NoFix): frontier of a bad pair = landings + interior corners (both meet parents high).
  UP1   : the defect is on the frontier of EVERY bad pair          (per-pair UHB, refuted in W §311)
  CYC2F : for every 2-cycle pair, the defect is on its frontier    (2-cycle per-pair closure, refuted in W at width §312)
  SINK  : for every sink with a bad pair, the defect is on the frontier of a bad pair inside it (SinkClose §312)
  UHB   : the defect is on the frontier of SOME bad pair           (UHB, live)"""
import sys, json, glob, os, collections, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pin_check import profile, kdef, ss
A = '/home/user/mordor/experiments/amalgamation/'
def frontier(L, F, c, c2, p):
    h = L.rank; top = L.top
    def desc(x):
        z = top; s = []
        while z not in s: s.append(z); z = F[x][z]
        return s
    def lidx(x): return next(j for j, z in enumerate(desc(x)) if h[z] <= 2)
    u = desc(c)[:lidx(c)]; v = desc(c2)[:lidx(c2)]
    fr = {p['lam'][c], p['lam'][c2]}
    for j in range(1, len(u)):
        for k in range(1, len(v)):
            if h[L.meet[u[j-1]][v[k]]] > 2 and h[L.meet[u[j]][v[k-1]]] > 2: fr.add(L.meet[u[j]][v[k]])
    return fr
def main(dirs, extra=()):
    files = sorted(set(sum((glob.glob(A + d + '/*.json') for d in dirs), []))) + list(extra)
    seen = set(); cnt = collections.Counter(); ex = collections.defaultdict(list)
    for fn in files:
        try: Ms = json.load(open(fn))
        except Exception: continue
        Ms = Ms if isinstance(Ms, list) else [Ms]
        for i, mm in enumerate(Ms):
            if not isinstance(mm, dict) or 'sets' not in mm or 'F' not in mm: continue
            F = json.loads(mm['F']) if isinstance(mm['F'], str) else mm['F']
            key = (tuple(mm['sets']), json.dumps(F))
            if key in seen: continue
            seen.add(key)
            L = ss.Lat(mm['sets']); p = profile(mm['sets'], F, L)
            if kdef(p) != 1 or not p['bad']: continue
            m = p['TbDef'][0]; lam = p['lam']
            fr = {P: frontier(L, F, P[0], P[1], p) for P in p['bad']}
            up1 = all(m in fr[P] for P in p['bad']); uhb = any(m in fr[P] for P in p['bad'])
            cyc = [P for P in p['bad'] if lam[P[0]] == P[1] and lam[P[1]] == P[0]]
            c2f = all(m in fr[P] for P in cyc)
            sk = all(any(m in fr[P] for P in p['bad'] if P[0] in S and P[1] in S) for S in p['sinks'] if any(P[0] in S and P[1] in S for P in p['bad']))
            tag = os.path.relpath(fn, A) if fn.startswith(A) else os.path.basename(fn)
            for nm, ok in (('UP1', up1), ('UHB', uhb), ('CYC2F (models with a 2-cycle)', c2f if cyc else None), ('SINK', sk)):
                if ok is None: continue
                cnt[(nm, ok)] += 1
                if not ok: ex[nm].append((tag, i, p['n'], p['H'], p['width'], m, cyc))
    for k_, v in sorted(cnt.items(), key=str): print(k_, v)
    for k_, v in ex.items(): print(k_, 'failures', len(v)); [print('  ', r) for r in sorted(v, key=lambda r: r[2])[:6]]
if __name__ == '__main__':
    dirs = [a for a in sys.argv[1:] if not a.endswith('.json')]; extra = [a for a in sys.argv[1:] if a.endswith('.json')]
    main(dirs, extra)
