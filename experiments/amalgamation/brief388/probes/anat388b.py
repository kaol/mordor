"""brief388 anatomy b (samples, NOT evidence): for each chordless cycle with J != top in a stored model, the JTM
failures (edge i, atom m_i, column B >= lam_i with F(m_i,B) <= m_i) located against: the descents of c_i and c_{i+1}
(is B a descent point above the landing?), J, the least jointly-prefixed T >= J (F(t,T) <= T for every trace atom t
of the cycle), the least F_u-prefixed element >= J, and the hinge columns of edge i at s = m_i."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief388/probes'); from anat388 import load
def run(fn):
    L, F, k = load(fn); n = L.n; le = L.le; h = L.rank; top = L.top; J2 = L.join; M = L.meet
    def desc(q):
        z = top; out = [z]
        for _ in range(n + 2):
            if h[z] <= k + 1: return out
            z = F[q][z]; out.append(z)
        return None
    lam = lambda q: (desc(q) or [None])[-1]
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [x for x in X if x != c and le[x][lam(c)] and lam(x) != lam(c)] for c in X}
    u = F[0][top]
    cyc = []
    def dfs(path):
        for x in E[path[-1]]:
            if x == path[0] and len(path) > 1: cyc.append(list(path))
            elif x > path[0] and x not in path: dfs(path + [x])
    for s0 in X: dfs([s0])
    for C in cyc:
        if sum(1 for c in C for e in E[c] if e in C) != len(C): continue
        m = len(C); lines = [lam(c) for c in C]; Jt = 0
        for z in lines: Jt = J2[Jt][z]
        if Jt == top: continue
        mi = [M[C[i]][C[(i + 1) % m]] for i in range(m)]
        tr = sorted(set(t for c in C for t in range(n) if h[t] == 1 and le[t][c] and le[t][u]))
        jp = [T for T in range(n) if le[Jt][T] and all(le[F[t][T]][T] for t in tr)]
        Tj = min(jp, key=lambda T: h[T]); assert all(le[Tj][T] for T in jp)
        up = [T for T in range(n) if le[Jt][T] and le[F[u][T]][T]]
        Tu = min(up, key=lambda T: h[T]); assert all(le[Tu][T] for T in up)
        print(f'== {fn.split("/")[-1][:34]} C={C} lines={lines} J={Jt}(h{h[Jt]}) u={u} trace atoms={tr} T_joint={Tj}(h{h[Tj]}) T_u={Tu}(h{h[Tu]})')
        for i in range(m):
            c, e = C[i], C[(i + 1) % m]; t = mi[i]
            tm = h[t] == 1 and le[t][u]
            fails = [B for B in range(n) if tm and h[B] >= k + 2 and le[lines[i]][B] and le[F[t][B]][t]]
            dc = desc(c); de = desc(e)
            print(f'   edge {c}->{e} m={t} tm={int(tm)} desc(c)={dc} desc(e)={de} fails@{[(B, h[B], "dc" if B in dc else "", "de" if B in de else "", "<=J" if le[B][Jt] else (">=J" if le[Jt][B] else "||J"), "<=Tj" if le[B][Tj] else "") for B in fails]}')
for fn in sys.argv[1:]: run(fn)
