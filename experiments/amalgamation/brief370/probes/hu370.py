"""brief370: hu370.py = verdict362/hu.py with the first-landing condition dropped (AbsGapTwo), see the printed header."""
"""§34.3z³⁶² verdict: hu.py (from verdict360/em.py) — UpBandC1(2) without the NB proviso, per open configuration:
  HU  AbsMCc3 + HT at EVERY element of height <= k-1, but only at high columns B >= t (SAT refutes HU_{k-1} => no cycle)
  AbsMCc3 (HT at the meet only) is the mutant.
em.py (from direct359/abs3.py) — EdgeMCc in an encoding independent of brief run 43's edge.py.
  EM  AbsMCc3 + HT at the meet s AND at every edge meet c_i ⊓ c_{i+1} (SAT refutes EdgeMCc at this configuration)
  EO  AbsMCc3 + HT at the edge meets only (mutant)
abs3.py (from abs2.py) adds HT sets beyond the meet:
  LH1  AbsMCc3 + HT at every element of height <= k-1 below some cycle row
  LH2  AbsMCc3 + HT at every element below some cycle row (rows included) = what tbK gives in the world
SAT = a first-landing chordless cycle survives that HT set. AbsMCc3 (meet only) is the mutant.
abs2.py — the TWO-ARGUMENT abstraction of chordless MeetCycle (AbsMCc2), run on the configurations where
the single-map abstraction AbsMCc (absmcc.py) fails. F : L × L → L monotone in both arguments (one-hot with down-set
shadow, monotone on true covers of each argument). For a chordless cycle c_0..c_{m-1} with lines λ_i = c_i ⊔ c_{i+1}
(owner row c_i) and s = ⨅ c_i:
  AbsMCc2  λ_i closed for F(x, ·) for EVERY x ≤ c_i (land_capture_row), F(c_i, λ_i) ≤ λ_i, HT at s.  SAT refutes it.
  AbsMCc3  AbsMCc2 + λ_i is the FIRST landing of row c_i: the descent ⊤, F(c_i, ⊤), ... reaches λ_i and every earlier
           element has height > k+1 (the real exit-up structure, as in ex5's MCc but on a fixed configuration).
Every SAT model replayed by brute force."""
import sys, json, time, collections
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation'); sys.path.insert(0, '/home/user/mordor/experiments/separation')
from pysat.solvers import Cadical153
from tight_probe import lattices

def solve2(L, k, cyc, lines, s, first, HTset=None, up=False):
    n = L.n; le = L.le; h = L.rank; jn = L.join; top = L.top; m = len(cyc)
    ids = {}; S = Cadical153(); add = S.add_clause
    def v(*key):
        if key not in ids: ids[key] = len(ids) + 1
        return ids[key]
    f = lambda x, y, w: v('f', x, y, w); U = lambda x, y, u: v('U', x, y, u)
    for x in range(n):
        for y in range(n):
            add([f(x, y, w) for w in range(n)])
            for w in range(n):
                for w2 in range(w + 1, n): add([-f(x, y, w), -f(x, y, w2)])
            for u in range(n):
                ls = [f(x, y, w) for w in range(n) if le[u][w]]
                add([-U(x, y, u)] + ls); [add([U(x, y, u), -l]) for l in ls]
    for x in range(n):
        for y in range(n):
            for u in range(n):
                for x2 in L.covers_up[x]: add([-U(x, y, u), U(x2, y, u)])
                for y2 in L.covers_up[y]: add([-U(x, y, u), U(x, y2, u)])
    for i in range(m):
        c, lam = cyc[i], lines[i]
        for w in range(n):
            if not le[w][lam]: add([-f(c, lam, w)])
        for x in range(n):
            if not le[x][c]: continue
            for A in range(n):
                if le[A][lam]: continue
                for w in range(n):
                    if le[A][jn[w][lam]]: add([-f(x, A, w)])
    for t in (HTset if HTset is not None else [s]):
        for B in range(n):
            if h[B] >= k + 2 and (not up or le[t][B]):
                for w in range(n):
                    if le[w][t]: add([-f(t, B, w)])
    if first:
        NI = L.height + 1
        for i in range(m):
            c, lam = cyc[i], lines[i]
            d = lambda t, u: v('d', i, t, u)
            add([d(0, top)])
            for t in range(NI):
                for u in range(n):
                    for w in range(n): add([-d(t, u), -f(c, u, w), d(t + 1, w)])
                    if h[u] <= k + 1 and u != lam: add([-d(t, u)])
            add([d(t, lam) for t in range(1, NI + 1)])
    if not S.solve(): return None
    mm = set(l for l in S.get_model() if l > 0)
    return [[next(w for w in range(n) if ids[('f', x, y, w)] in mm) for y in range(n)] for x in range(n)]

def replay2(L, k, F, cyc, lines, s, first, HTset=None, up=False):
    n = L.n; le = L.le; h = L.rank; jn = L.join; top = L.top
    for x in range(n):
        for x2 in range(n):
            if le[x][x2]:
                for y in range(n): assert le[F[x][y]][F[x2][y]] and le[F[y][x]][F[y][x2]], 'monotone'
    for c, lam in zip(cyc, lines):
        assert le[F[c][lam]][lam]
        for x in range(n):
            if le[x][c]:
                for A in range(n):
                    if le[A][jn[F[x][A]][lam]]: assert le[A][lam], 'closed'
        if first:
            u = top; seen = []
            while h[u] > k + 1 and u not in seen: seen.append(u); u = F[c][u]
            assert u == lam, 'first landing'
    for t in (HTset if HTset is not None else [s]): assert all(not le[F[t][B]][t] for B in range(n) if h[B] >= k + 2 and (not up or le[t][B])), 'HT'

if __name__ == '__main__':
    D = '/home/user/mordor/experiments/amalgamation/direct359/'
    exec(open(D + 'absmcc.py').read().split("T = collections.Counter()")[0].split("def solve(")[0].split("print('k', k")[0].replace("argv = sys.argv[1:]", "argv = ['2', 'AbsMCc', '6', 'x']"))
    k = 2; MAXM = 6
    exec("def cycles(L):" + open(D + 'absmcc.py').read().split("def cycles(L):")[1].split("def solve(")[0])
    sys.path.insert(0, D); from absmcc_solve import solve
    T = collections.Counter(); out = []
    CORP = {'c6': ['closure', '6', '12', '9', '40'], 't8': ['tall', '8', '4', '1', '24'], 'c7': ['closure', '7', '14', '10', '20']}
    t0 = time.time(); cap = float(sys.argv[-1])
    print('k 2 | per open configuration (chordless, m>=4, meet bot, open for the single-map abstraction with HT at the meet)', flush=True)
    print('  AbsHU    SAT = an F, monotone in both arguments, with every line closed for F(x, .) for x <= its owner row and prefixed', flush=True)
    print('           for the owner row, NO first-landing condition, and HU_1 (HT-up at bot and every atom): refutes AbsGapTwo(2)', flush=True)
    print('  AbsMCc2  SAT = the same with HT at the meet only (mutant, the abs2 abstraction of brief run 42)', flush=True)
    print('  HU3      SAT = AbsHU plus the first-landing condition (= verdict362 HU column; expected unsat, consistency check)', flush=True)
    for cname in sys.argv[1:-1]:
        args = CORP[cname]
        for idx, L in enumerate(lattices(args)):
            if L.height < 4: continue
            for cyc in cycles(L):
                m = len(cyc); s = cyc[0]
                for q in cyc: s = L.meet[s][q]
                if m < 4 or L.rank[s] > 0: continue
                lines = [L.join[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
                if solve(L, lines, s, True) is None: continue
                T['open'] += 1
                low = [t for t in range(L.n) if L.rank[t] <= k - 1]
                res = {}
                for col, HS, first, up in (('AbsMCc2', None, False, False), ('AbsHU', low, False, True), ('HU3', low, True, True)):
                    F = solve2(L, k, cyc, lines, s, first, HS, up)
                    if F is None: T[col, 'unsat'] += 1; res[col] = 'unsat'
                    else:
                        replay2(L, k, F, cyc, lines, s, first, HS, up); T[col, 'SAT'] += 1; res[col] = 'SAT'
                        out.append(dict(col=col, args=args, idx=idx, sets=L.S, F=F, cycle=cyc, lines=lines, s=s, k=k))
                print('  ', cname, '#', idx, 'cycle', cyc, res, f'{time.time() - t0:.0f}s', flush=True)
            if time.time() - t0 > cap: print('TIMECAP'); break
    print('TOTAL', dict(T), flush=True); json.dump(out, open('../runs/hu370_' + '_'.join(sys.argv[1:-1]) + '.json', 'w'))
