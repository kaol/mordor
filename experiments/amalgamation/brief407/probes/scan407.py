"""brief407 scan407.py (SAMPLES ONLY, never evidence): over stored k = 2 models, enumerate cycle sets S, keep those
in TraceJBridge's world (HU0 and HT at the trace atoms of S), and print candidate quantities."""
import json, glob, sys, itertools, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief407/probes')
from bf407 import Lat, Model

files = sys.argv[1:] or sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json')) + \
    sorted(glob.glob('/home/user/mordor/experiments/amalgamation/direct406/*.json.json')) + \
    sorted(glob.glob('/home/user/mordor/experiments/amalgamation/direct406/ej375_*.json'))
CNT = collections.Counter()
lat_cache = {}
def cycle_sets(M, cap=14):
    R = sorted(M.core())
    if len(R) > cap:
        yield R; return
    for r in range(2, len(R) + 1):
        for T in itertools.combinations(R, r):
            if M.is_cycle_set(T): yield list(T)

for fn in files:
    if fn.endswith('index.json'): continue
    try: Mj = json.load(open(fn))
    except Exception: continue
    Ms = Mj if isinstance(Mj, list) else [Mj]
    for mi, m in enumerate(Ms):
        if not isinstance(m, dict) or m.get('k', 2) != 2 or 'F' not in m: continue
        key = tuple(m['sets'])
        if key not in lat_cache: lat_cache[key] = Lat(m['sets'])
        L = lat_cache[key]
        try: M = Model(L, m['F'], 2)
        except AssertionError: continue
        if not M.HU0(): continue
        le = L.le; F = M.F; bot = L.bot; top = L.top; h = L.h
        seen = 0
        for S in cycle_sets(M):
            if not M.traceHT(S): continue
            seen += 1
            J = M.J(S); p = F[bot][J]; tr = M.trace_atoms(S); W = M.jbridge_witnesses(S)
            u = F[bot][top]
            d = dict(
                Jtop=J == top, hJ=h[J], hp=h[p], pflat=M.flat(p), JP0=le[J][F[p][J]], PJ=le[p][J],
                JFt=all(le[F[t][J]][J] for t in tr), trle_p=all(le[t][p] for t in tr),
                rows_meet_p=all(L.meet[c][p] != bot for c in S), pwit=p in W, nW=len(W),
                maxW_is_join=(len(W) > 0 and all(le[y][L.join[W[0]][W[-1]]] for y in W)),
                bJflat=M.flat(M.b(J)), Ja=le[J][M.a(p)] if M.flat(p) else None,
                hu=h[u], uflat=M.flat(u), p_le_u=le[p][u],
                Ft_ge_rows=all(any(le[c][L.join[F[t][J]][t]] for t in tr if le[t][c]) for c in S),
            )
            CNT[('world', d['Jtop'])] += 1
            for kk, vv in d.items():
                if isinstance(vv, bool): CNT[(kk, d['Jtop'], vv)] += 1
            if seen <= 2:
                print(fn.split('/')[-1][:48], mi, 'n', L.n, 'S', S, 'J', J, 'p', p, 'tr', tr, 'W', W[:8], {kk: vv for kk, vv in d.items()}, flush=True)
for kk in sorted(CNT, key=str): print(kk, CNT[kk])
