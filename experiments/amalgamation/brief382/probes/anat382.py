"""brief382 anat382.py -- ANATOMY ONLY (samples over fixed stored models; never evidence).
For each model (sets, F, k=2): a(x) (gfp of row x), b(y) (lfp of column y), flat set (b y = bot), full set (a x = top),
bridges, pins (atom p, high B >= p, F(p,B) <= p, i.e. b(B) = p), and for each all-bare simple cycle the polygon data:
per edge c->e: J, h J, F(bot,J), prefixed?, and for every high w in [lam_c,J] u [lam_e,J]: F(bot,w), b(w).
usage: python3 anat382.py FILE.json ..."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss

def analyse(m, verbose=True):
    k = m['k']; F = m['F']; L = ss.Lat(m['sets']); n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet
    bot = 0
    def a(x):
        u = top
        while F[x][u] != u: u = F[x][u]
        return u
    def b(y):
        u = bot
        while F[u][y] != u: u = F[u][y]
        return u
    A = [a(x) for x in range(n)]; Bv = [b(y) for y in range(n)]
    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
    rows = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
    flat = [r for r in range(n) if Bv[r] == bot]; full = [r for r in range(n) if A[r] == top]
    bridge = [r for r in flat if A[r] == top]
    pins = [(Bv[B], B) for B in range(n) if h[B] >= k + 2 and h[Bv[B]] == 1 and le[Bv[B]][B]]
    hu0 = all(Bv[B] != bot for B in range(n) if h[B] >= k + 2)
    bare = lambda c, e: not any(le[r][jn[lam(c)][lam(e)]] for r in bridge)
    cyc = set()
    def dfs(p):
        for e in E[p[-1]]:
            if e == p[0] and len(p) >= 2: cyc.add(tuple(p))
            elif e not in p and e > p[0]: dfs(p + [e])
    for s in rows: dfs([s])
    botdesc = [top]
    while F[bot][botdesc[-1]] != botdesc[-1]: botdesc.append(F[bot][botdesc[-1]])
    print(f'  n={n} H={L.height} HU0={hu0} a(bot)={A[bot]} b(top)={Bv[top]} bridges={bridge} pins(b(B),B)={pins}')
    print(f'  row-bot descent {botdesc} (heights {[h[x] for x in botdesc]}); flat maximal: '
          f'{[r for r in flat if not any(r != s and le[r][s] for s in flat)]}; full minimal: {[r for r in full if not any(r != s and le[s][r] for s in full)]}')
    out = []
    for cy in sorted(cyc):
        ed = list(zip(cy, cy[1:] + cy[:1]))
        if not all(bare(c, e) for c, e in ed): continue
        mm = top
        for q in cy: mm = mt[mm][q]
        if h[mm] != 0: continue
        out.append(cy)
        if not verbose: continue
        print(f'  ALL-BARE cycle {cy} meet h0, lines {[lam(c) for c in cy]}')
        for c, e in ed:
            lc, le_ = lam(c), lam(e); J = jn[lc][le_]
            ws = [w for w in range(n) if h[w] >= k + 2 and le[w][J] and (le[lc][w] or le[le_][w])]
            info = []
            for w in ws:
                side = ('c' if le[lc][w] else '') + ('e' if le[le_][w] else '')
                info.append(f'{w}[{side},h{h[w]},F0={F[bot][w]}(h{h[F[bot][w]]}),b={Bv[w]}(h{h[Bv[w]]}){"*" if le[Bv[w]][e] else ""}]')
            print(f'    edge {c}->{e}: lc={lc} le={le_} J={J} hJ={h[J]} F0J={F[bot][J]}(h{h[F[bot][J]]}) pref={le[F[bot][J]][J]} '
                  f'F0lc={F[bot][lc]} F0le={F[bot][le_]} a(lc)={A[lc]} a(le)={A[le_]} | ' + ' '.join(info))
    return out

for f in sys.argv[1:]:
    ms = json.load(open(f)); ms = ms if isinstance(ms, list) else [ms]
    for i, m in enumerate(ms):
        print(f.split('/')[-1], i, m.get('col', ''))
        analyse(m)
