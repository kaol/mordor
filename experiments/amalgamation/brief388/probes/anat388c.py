"""brief388 anatomy c (samples, NOT evidence): for each J != top cycle of a stored model and each trace atom t of
the cycle, the descent of row t from J (D_0 = J, D_{i+1} = F(t, D_i)) and from top; pins F(t,B) <= t at high B;
which pins lie on t's descent from J; whether J is F_t-prefixed; F(bot, J)."""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief388/probes'); from anat388 import load
def run(fn):
    L, F, k = load(fn); n = L.n; le = L.le; h = L.rank; top = L.top; J2 = L.join; M = L.meet
    def lam(q):
        z = top
        for _ in range(n + 2):
            if h[z] <= k + 1: return z
            z = F[q][z]
    X = [q for q in range(n) if h[q] == k and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [x for x in X if x != c and le[x][lam(c)] and lam(x) != lam(c)] for c in X}
    u = F[0][top]
    cyc = []
    def dfs(path):
        for x in E[path[-1]]:
            if x == path[0] and len(path) > 1: cyc.append(list(path))
            elif x > path[0] and x not in path: dfs(path + [x])
    for s0 in X: dfs([s0])
    def descent(t, z):
        out = [z]
        for _ in range(n + 2):
            z2 = F[t][z]
            if z2 == z: break
            out.append(z2); z = z2
        return out
    for C in cyc:
        m = len(C); Jt = 0
        for c in C: Jt = J2[Jt][lam(c)]
        if Jt == top: continue
        tr = sorted(set(t for c in C for t in range(n) if h[t] == 1 and le[t][c] and le[t][u]))
        tmat = sorted(set(M[C[i]][C[(i + 1) % m]] for i in range(m) if h[M[C[i]][C[(i + 1) % m]]] == 1 and le[M[C[i]][C[(i + 1) % m]]][u]))
        print(f'== {fn.split("/")[-1][:34]} C={C} J={Jt} u={u} F(0,J)={F[0][Jt]} trace atoms={tr} trace-meet atoms={tmat}')
        for t in tr:
            DJ = descent(t, Jt); DT = descent(t, top)
            pins = [B for B in range(n) if h[B] >= k + 2 and le[t][B] and le[F[t][B]][t]]
            print(f'   t={t}: J F_t-prefixed={le[F[t][Jt]][Jt]} desc_J={[(z, h[z]) for z in DJ]} desc_top={[(z, h[z]) for z in DT]} pins={pins} pins on desc_J={[B for B in pins if B in DJ]}')
for fn in sys.argv[1:]: run(fn)
