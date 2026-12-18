"""brief377 bankreplay377.py — BANK REPLAY (no search; not evidence by itself). For every banked model (k = 2, 3) with a
cycle of height-k rows q < lam_q in the HU_{k-1} world, evaluate:
  G1  b(top) = top                         (programme B: the column-top lfp is top, dual of a(bot) = bot)
  G2  p full, p = last nonzero point of row bot's descent (needs a(bot) = bot)   (lead)
  G3  F(bot, top) is a bridge              (stronger than G2; constant 2)
  BR  some bridge exists (F(bot,r) = bot, F(r,top) = top)
  BYY b y = y for every high y            (candidate mutant family of G1)
usage: python3 bankreplay377.py"""
import json, glob, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation')
import separator_stages as ss

def ev(sets, F, k):
    L = ss.Lat(sets); n = L.n; le = L.le; h = L.rank; top = L.top
    def a(x):
        u = top
        while F[x][u] != u: u = F[x][u]
        return u
    def b(y):
        u = 0
        while F[u][y] != u: u = F[u][y]
        return u
    def lam(q):
        u = top
        for _ in range(n + 2):
            if h[u] <= k + 1: return u
            u = F[q][u]
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [e for e in X if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in X}
    V = set(X)
    while True:
        T = {c for c in V if any(e in V for e in E[c])}
        if T == V: break
        V = T
    HU = all(not le[F[s][y]][s] for s in range(n) if h[s] <= k - 1 for y in range(n) if h[y] >= k + 2 and le[s][y])
    e = [top]
    while e[-1] != 0 and len(e) < n + 2 and F[0][e[-1]] != e[-1]: e.append(F[0][e[-1]])
    p = e[-2] if e[-1] == 0 and len(e) >= 2 else None
    br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
    return dict(core=len(V), HU=HU, aBot=a(0), G1=b(top) == top, G2=(p is not None and F[p][top] == top),
                p=p, hp=None if p is None else h[p], G3=(F[0][F[0][top]] == 0 and F[F[0][top]][top] == top),
                BR=bool(br), BYY=all(b(y) == y for y in range(n) if h[y] >= k + 2), btop=b(top), coat=len(L.covers_dn[top]))

if __name__ == '__main__':
    rows = []
    for fn in sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json')):
        if fn.endswith('index.json'): continue
        try: M = json.load(open(fn))
        except Exception: continue
        for m in (M if isinstance(M, list) else [M]):
            if not isinstance(m, dict) or 'F' not in m or m.get('k') not in (2, 3) or len(m['sets']) > 80: continue
            try: r = ev(m['sets'], m['F'], m['k'])
            except Exception as ex: print(fn, 'ERR', ex); continue
            if r['core'] and r['HU']:
                rows.append((fn.split('/')[-1], m['k'], r)); print(fn.split('/')[-1], 'k', m['k'], r, flush=True)
    for key in ('G1', 'G2', 'G3', 'BR', 'BYY'):
        for kk in (2, 3):
            sel = [r for f, k_, r in rows if k_ == kk]
            print(f'k={kk} {key}: holds {sum(1 for r in sel if r[key])}/{len(sel)}')
