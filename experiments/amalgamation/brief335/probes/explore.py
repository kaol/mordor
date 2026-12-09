# Brief run 34 (SAMPLES ONLY): global candidate statements evaluated definitionally on the stored W0 pool.
import sys, json, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief332/probes'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from mdl import M

def flat(m):
    """minimal monotone extension: row x := join of rows z in Z below x (Z rows unchanged)."""
    n, L = m.n, m.L
    Fb = []
    for x in range(n):
        row = [m.bot] * n
        for z in m.Z:
            if m.le[z][x]:
                row = [L.join[row[y]][m.F[z][y]] for y in range(n)]
        Fb.append(row)
    return Fb

class G(M):
    def __init__(s, sets, F):
        super().__init__(sets, F)
        s.C = s.cols(); s.Cs = set(s.C); s.fx = s.fixset()
    def landsF(s, Fr, x):
        z = s.top; seen = []
        while z not in seen:
            if s.h[z] <= 2: return z
            seen.append(z); z = Fr[x][z]
        return None
    def toprow(s, Fr, x):     # row x lands, every colour below its landing lies below x
        p = s.landsF(Fr, x)
        return p is not None and all(s.le[c][x] for c in s.C if s.le[c][p])
    def sinks(s):
        C = s.C; reach = {c: s.clos({c}) for c in C}
        return [frozenset(X) for X in {frozenset(reach[c]) for c in C} if all(reach[e] == X for e in X)]

def analyse(r):
    m = G(r['sets'], r['F']); n = m.n; le = m.le
    Fb = flat(m)
    Lam = [x for x in range(n) if m.landsF(Fb, x) is not None]
    mx = [x for x in Lam if not any(y != x and le[x][y] for y in Lam)]
    res = {}
    res['fix'] = len(m.fx) > 0
    res['MaxLandAll'] = all(m.toprow(Fb, x) for x in mx)            # every maximal landing row of F-flat is TopRow'
    res['MaxLandSome'] = any(m.toprow(Fb, x) for x in mx)
    res['TopRowAnyF'] = any(m.toprow(m.F, x) for x in range(n))      # some landing row (actual F) is TopRow'
    res['TopRowFlat'] = any(m.toprow(Fb, x) for x in range(n))
    # JoinLand: x lands (F-flat), colour c <= lam(x), c not <= x  =>  x v c lands (F-flat)
    jl = True
    for x in Lam:
        p = m.landsF(Fb, x)
        for c in m.C:
            if le[c][p] and not le[c][x] and m.landsF(Fb, m.L.join[x][c]) is None: jl = False
    res['JoinLand'] = jl
    res['nLam_out_Z'] = sum(1 for x in Lam if x not in m.Zs)
    res['nmax'] = len(mx); res['maxInZ'] = all(x in m.Zs for x in mx)
    return m, res

if __name__ == '__main__':
    pool = json.load(open(sys.argv[1]))
    only = sys.argv[2].split(',') if len(sys.argv) > 2 else None
    cnt = collections.Counter(); ex = collections.defaultdict(list)
    for i, r in enumerate(pool):
        if only and not any(o in r['src'] for o in only): continue
        m, res = analyse(r)
        for k, v in res.items():
            if isinstance(v, bool): cnt[k, v] += 1
            if v is False: ex[k].append(i)
        if only: print(i, r['src'], res, flush=True)
    for k in sorted(cnt): print(k, cnt[k])
    for k in ex: print(k, 'false on', ex[k][:12])
