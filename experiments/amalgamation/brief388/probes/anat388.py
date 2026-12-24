"""brief388 anatomy (samples, NOT evidence): for stored k = 2 models, every chordless simple cycle C of rows
(height-2 q < lam_q; edge c -> e iff e != c, e <= lam_c, lam_e != lam_c) with J = join of lines != top.
Prints per edge: meet m_i = c_i ^ c_{i+1}, trace-meet (m_i atom <= u), lines; JTM / JTMt hypothesis failures
(pins F(m_i,B) <= m_i, h B >= 4, B >= lam_i resp. lam_{i+1}); HU_0 failures; u, W = F(u,top), F(bot,J), heights.
usage: python3 anat388.py model.json ..."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
def load(fn):
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    return ss.Lat(m['sets']), m['F'], int(m.get('k', 2))
def analyse(fn, maxcyc=4000, show=3):
    L, F, k = load(fn); n = L.n; le = L.le; h = L.rank; top = L.top; J2 = L.join; M = L.meet
    def lam(q):
        z = top
        for _ in range(n + 2):
            if h[z] <= k + 1: return z
            z = F[q][z]
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [x for x in X if x != c and le[x][lam(c)] and lam(x) != lam(c)] for c in X}
    u = F[0][top]; W = F[u][top]
    hu0 = [B for B in range(n) if h[B] >= k + 2 and F[0][B] == 0]
    pins = [(t, B) for t in range(n) if h[t] == 1 for B in range(n) if h[B] >= k + 2 and le[t][B] and le[F[t][B]][t]]
    cyc = []
    def dfs(path):
        for x in E[path[-1]]:
            if x == path[0] and len(path) > 1: cyc.append(list(path))
            elif x > path[0] and x not in path and len(cyc) < maxcyc: dfs(path + [x])
    for s0 in X: dfs([s0])
    chordless = [C for C in cyc if sum(1 for c in C for e in E[c] if e in C) == len(C)]
    print(f'== {fn.split("/")[-1]}: n={n} H={L.height} u={u} h(u)={h[u]} W={W} F(0,u)={F[0][u]} |X|={len(X)} cycles={len(cyc)} chordless={len(chordless)}')
    print(f'   HU_0 failures (F(0,B)=0, h B>=4): {hu0}   atom pins (t,B) with h B>=4, t<=B: {pins}')
    res = []
    for C in chordless:
        m = len(C); lines = [lam(c) for c in C]; Jt = 0
        for z in lines: Jt = J2[Jt][z]
        if Jt == top: continue
        mi = [M[C[i]][C[(i + 1) % m]] for i in range(m)]
        tm = [h[x] == 1 and le[x][u] for x in mi]
        jtm = [(mi[i], B) for i in range(m) if tm[i] for B in range(n) if h[B] >= k + 2 and le[lines[i]][B] and le[F[mi[i]][B]][mi[i]]]
        jtmt = [(mi[i], B) for i in range(m) if tm[i] for B in range(n) if h[B] >= k + 2 and le[lines[(i + 1) % m]][B] and le[F[mi[i]][B]][mi[i]]]
        res.append((C, lines, Jt, mi, tm, jtm, jtmt))
    print(f'   chordless cycles with J != top: {len(res)};  JTM-hyp holds on {sum(1 for r in res if not r[5])}, JTMt-hyp holds on {sum(1 for r in res if not r[6])}')
    for (C, lines, Jt, mi, tm, jtm, jtmt) in res[:show]:
        print(f'   C={C} lines={lines} J={Jt} h(J)={h[Jt]} u<=J={le[u][Jt]} F(0,J)={F[0][Jt]} F(0,J)<=J={le[F[0][Jt]][Jt]}')
        print(f'     meets={mi} trace-meet={[int(x) for x in tm]} JTM-fail={jtm[:8]} JTMt-fail={jtmt[:8]}')
    return L, F, res
if __name__ == '__main__':
    for fn in sys.argv[1:]: analyse(fn)
