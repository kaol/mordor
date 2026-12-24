"""brief388 anatomy d (samples, NOT evidence): JTMU failures (pins F(t,B) <= t with lam_c <= B <= U_ce at a trace-meet
edge c -> e) located against the F_t-descent from U_ce (D_0 = U, D_{i+1} = F(t, D_i)) and against P_c."""
import sys
sys.path.insert(0, '/home/user/mordor/experiments/amalgamation/brief388/probes'); from anat388 import load
def run(fn):
    L, F, k = load(fn); n = L.n; le = L.le; h = L.rank; top = L.top; J2 = L.join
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
        Jt = 0
        for c in C: Jt = J2[Jt][lam(c)]
        if Jt == top: continue
        print(f'== {fn.split("/")[-1][:34]} C={C} J={Jt}')
        for c in C:
            for e in E[c]:
                if e not in C: continue
                for t in range(n):
                    if not (h[t] == 1 and le[t][c] and le[t][e] and le[t][u]): continue
                    Jce = J2[lam(c)][lam(e)]
                    P = [T for T in range(n) if le[Jce][T] and le[F[t][T]][T]]
                    U = min(P, key=lambda T: h[T])
                    D = [U]
                    while F[t][D[-1]] != D[-1] and len(D) < n: D.append(F[t][D[-1]])
                    pins = [B for B in range(n) if h[B] >= k + 2 and le[lam(c)][B] and le[B][U] and le[F[t][B]][t]]
                    print(f'   {c}->{e} t={t} lam_c={lam(c)} Jce={Jce}(h{h[Jce]}) U={U}(h{h[U]}) U=J:{U == Jt} descU={[(z, h[z]) for z in D]} P_c={desc(c)[-2]} region pins={pins} on descU={[B for B in pins if B in D]}')
for fn in sys.argv[1:]: run(fn)
