"""§34.3z³⁵⁹: abs2.py — the TWO-ARGUMENT abstraction of chordless MeetCycle (AbsMCc2), run on the configurations where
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

def solve2(L, k, cyc, lines, s, first):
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
    for B in range(n):
        if h[B] >= k + 2:
            for w in range(n):
                if le[w][s]: add([-f(s, B, w)])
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

def replay2(L, k, F, cyc, lines, s, first):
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
    assert all(not le[F[s][B]][s] for B in range(n) if h[B] >= k + 2), 'HT'

if __name__ == '__main__':
    exec(open('absmcc.py').read().split("T = collections.Counter()")[0].split("def solve(")[0].split("print('k', k")[0].replace("argv = sys.argv[1:]", "argv = ['2', 'AbsMCc', '6', 'x']"))
    k = 2; MAXM = 6
    exec("def cycles(L):" + open('absmcc.py').read().split("def cycles(L):")[1].split("def solve(")[0])
    from absmcc_solve import solve
    T = collections.Counter(); out = []
    for args in (['closure', '6', '12', '9', '40'], ['tall', '8', '4', '1', '24'], ['closure', '7', '14', '10', '20']):
        t0 = time.time()
        for idx, L in enumerate(lattices(args)):
            if L.height < 4: continue
            for cyc in cycles(L):
                m = len(cyc); s = cyc[0]
                for q in cyc: s = L.meet[s][q]
                if m < 4 or L.rank[s] > 0: continue
                lines = [L.join[cyc[i]][cyc[(i + 1) % m]] for i in range(m)]
                if solve(L, lines, s, True) is None: continue
                if T[args[0] + args[1], 'tried'] >= int(sys.argv[1]) or time.time() - t0 > float(sys.argv[2]): break
                T[args[0] + args[1], 'tried'] += 1
                for first in (False, True):
                    F = solve2(L, k, cyc, lines, s, first)
                    col = 'AbsMCc3' if first else 'AbsMCc2'
                    if F is None: T[args[0] + args[1], col, 'unsat'] += 1
                    else:
                        replay2(L, k, F, cyc, lines, s, first); T[args[0] + args[1], col, 'SAT'] += 1
                        out.append(dict(col=col, args=args, idx=idx, sets=L.S, F=F, cycle=cyc, lines=lines, s=s, k=k))
                print(args, idx, cyc, {kk: vv for kk, vv in T.items() if kk[0] == args[0] + args[1]}, f'{time.time() - t0:.0f}s', flush=True)
    print('TOTAL', dict(T)); json.dump(out, open('abs2_models.json', 'w'))
