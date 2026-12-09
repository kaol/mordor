# Brief run 34 (VALIDATION, samples only): pin F to a stored model (high rows set to top, which no new
# column reads) and compare the SAT encoding of each column with the definitional check().  Not a search.
# usage: pin34.py pool.json COLS drops(comma or -) [limit]
import sys, json, collections
sys.path.insert(0, '/tmp/claude-0/-home-user/3b6fdd2c-c95c-5c07-b47c-6ae28c687a4c/scratchpad/amr_run59/brief/probes')
import ks_probe34 as kp
COLS = sys.argv[2].split(','); drop = frozenset(x for x in sys.argv[3].split(',') if x and x != '-')
pool = json.load(open(sys.argv[1])); lim = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9
cnt = collections.Counter(); bad = []
for i, r in enumerate(pool[:lim]):
    L = kp.ss.Lat(r['sets']); n, h = L.n, L.rank
    if h[L.top] < 3: continue
    F = [[(r['F'][x][y] if h[x] <= 2 else L.top) for y in range(n)] for x in range(n)]
    colv, info = kp.check(L, F, drop)
    need = set().union(*(kp.GUARDS[c] for c in COLS))
    S, g, readF = kp.encode(L, need, None, drop)
    V = dict(zip(readF.__code__.co_freevars, (c.cell_contents for c in readF.__closure__)))['V']
    for x in range(n):
        if h[x] > 2: continue
        for y in range(n):
            for u in range(n):
                k = ('b', x, y, u)
                if k in V: S.add_clause([V[k] if L.le[u][F[x][y]] else -V[k]])
    for c in COLS:
        r_ = bool(S.solve(assumptions=[g[k] for k in kp.GUARDS[c]]))
        cnt[c, 'enc', r_, 'check', colv[c]] += 1
        if r_ != colv[c]: bad.append((i, c, r_, colv[c]))
    S.delete()
for k in sorted(cnt, key=str): print(k, cnt[k])
print('MISMATCHES', bad[:20], len(bad))
