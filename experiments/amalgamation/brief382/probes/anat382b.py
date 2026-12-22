"""brief382 anat382b.py -- ANATOMY ONLY (fixed stored models; never evidence).
HU_1 cycle models: per simple cycle (meet ⊥), per edge c->e: J, F(⊥,J), b(J), the bridges below J, and which named
terms are bridges (x = F(⊥,J), u ⊓ J with u = F(⊥,⊤), lines, x ⊔ ?). Prints a one-line summary per cycle.
usage: python3 anat382b.py FILE.json ..."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss

def run(m, tag):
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
    bridge = [r for r in range(n) if Bv[r] == bot and A[r] == top]
    hu1 = all(not le[F[x][y]][x] for x in range(n) if h[x] <= 1 for y in range(n) if h[y] >= k + 2 and le[x][y])
    u = F[bot][top]
    cyc = set()
    def dfs(p):
        for e in E[p[-1]]:
            if e == p[0] and len(p) >= 2: cyc.add(tuple(p))
            elif e not in p and e > p[0]: dfs(p + [e])
    for s in rows: dfs([s])
    botdesc = [top]
    while F[bot][botdesc[-1]] != botdesc[-1]: botdesc.append(F[bot][botdesc[-1]])
    print(f'{tag}: n={n} HU1={hu1} a(⊥)={A[bot]} u=F(⊥,⊤)={u} h{h[u]} u-flat={Bv[u]==bot} u-full={A[u]==top} desc={botdesc} '
          f'#bridges={len(bridge)} bridge heights={sorted(set(h[r] for r in bridge))}')
    seen = 0
    for cy in sorted(cyc, key=len):
        mm = top
        for q in cy: mm = mt[mm][q]
        if h[mm] != 0: continue
        seen += 1
        if seen > 2: break
        ed = list(zip(cy, cy[1:] + cy[:1])); parts = []
        for c, e in ed:
            J = jn[lam(c)][lam(e)]; x = F[bot][J]; br = [r for r in bridge if le[r][J]]
            named = []
            if x in br: named.append('x')
            if mt[u][J] in br: named.append('u^J')
            if lam(c) in br: named.append('Lc')
            if lam(e) in br: named.append('Le')
            parts.append(f'{c}>{e}:J{J}h{h[J]} x={x}h{h[x]} b(J)={Bv[J]}h{h[Bv[J]]} u<=J:{int(le[u][J])} br={br[:4]}{"+" if len(br)>4 else ""} named={named}')
        print('   cycle', cy, '\n     ' + '\n     '.join(parts))

for f in sys.argv[1:]:
    ms = json.load(open(f)); ms = ms if isinstance(ms, list) else [ms]
    for i, m in enumerate(ms): run(m, f.split('/')[-1][:40] + f'#{i}')
