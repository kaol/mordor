"""§34.3z³⁸⁵ worker brute force for TraceJoinTop / TraceResChange and their mutants on stored models.
For each model: relaxed? (HU0 + no cycle above an atom), u flat?, and
 JTT(traceHT): some successor core of trace-HT rows whose lines all lie below some z != top  (SAT = JTT fails)
 JTT(any)    : the same without trace HT (mutant)
 TRX(traceHT): some simple cycle of trace-HT rows, u not flat, with no full change line among its member pairs
 TRX(any)    : the same without trace HT (mutant 1); TRXf: trace HT kept, u flat allowed (mutant 2)."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
def check(fn):
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top
    if len(F) != n: return None
    def lam(q):
        z = top
        for _ in range(n + 2):
            if h[z] <= 3: return z
            z = F[q][z]
    X = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [x for x in X if x != c and le[x][lam(c)] and lam(x) != lam(c)] for c in X}
    def core(V):
        V = set(V)
        while True:
            T = {c for c in V if any(e in V for e in E[c])}
            if T == V: return V
            V = T
    relaxed = all(not le[F[0][B]][0] for B in range(n) if h[B] >= 4) and all(not core([q for q in X if le[a][q]]) for a in range(n) if h[a] == 1)
    u = F[0][top]
    tht = lambda c: all(not any(h[B] >= 4 and le[t][B] and le[F[t][B]][t] for B in range(n)) for t in range(n) if h[t] == 1 and le[t][c] and le[t][u])
    G = [c for c in X if tht(c)]
    jtt = lambda V: any(core([c for c in V if le[lam(c)][z]]) for z in range(n) if z != top)
    bad = lambda c, e: e in E[c] and L.meet[L.meet[c][e]][u] == 0 and F[lam(c)][top] == top
    def trx(V):
        found = []
        def dfs(path):
            if found: return
            for x in E[path[-1]]:
                if x == path[0] and len(path) > 1: found.append(1); return
                if x > path[0] and x not in path and x in V and not any(bad(a, x) or bad(x, a) for a in path): dfs(path + [x])
        for s0 in V:
            if not found: dfs([s0])
        return bool(found)
    flat = F[0][u] == 0
    return dict(relaxed=relaxed, uflat=flat, JTT=jtt(G), JTTany=jtt(X), TRX=(not flat) and trx(G), TRXany=(not flat) and trx(X), TRXf=trx(G))
if __name__ == '__main__':
    for fn in sys.argv[1:]:
        print(fn.split('/')[-1][:44], check(fn))
