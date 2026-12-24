"""§34.3z³⁸⁷ vrf389 = vrf388 + JTM (HT at t only above the source line lam_c of an S-edge c -> e with t <= c meet e) and JTMt (above the target line lam_e of such an edge); JTMb (mutant: above the join lam_c v lam_e of such an edge). vrf388 = vrf387 + JTL (HT at t only at columns above the line of a row of V containing t) and JTLo (above any line of V). brute force for TraceJoinTop ablations on stored models. For a model, a counterexample to the ablation X is a
successor core V of rows with all lines below some z != top such that no row of V has a trace atom (t <= u, t <= row)
failing HT at an X-column. X in: ALL (TraceJoinTop itself), JTE (columns above an edge join of V), JT4 (height k+2),
JTJ (columns above the join of V's lines), JT5 (height >= k+3). Exact over cores: for each z, iterate V -> core(V minus
rows that are bad for V) is a heuristic; for JTJ, JT4, JT5, ALL the column set does not grow as V shrinks except JTJ/JTE,
so we also try every simple cycle (exact for cycles)."""
import json, sys
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
def run(fn):
    m = json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    L = ss.Lat(m['sets']); F = m['F']; n = L.n; le = L.le; h = L.rank; top = L.top
    def lam(q):
        z = top
        for _ in range(n + 2):
            if h[z] <= 3: return z
            z = F[q][z]
    X = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
    E = {c: [x for x in X if x != c and le[x][lam(c)] and lam(x) != lam(c)] for c in X}
    u = F[0][top]
    cycles = []
    def dfs(path):
        for x in E[path[-1]]:
            if x == path[0] and len(path) > 1: cycles.append(list(path))
            elif x > path[0] and x not in path and len(cycles) < 3000: dfs(path + [x])
    for s0 in X: dfs([s0])
    res = {}
    for col in ('ALL', 'JTL', 'JTM', 'JTMt', 'JTJ', 'JTMb'):
        ok = False
        for V in cycles:
            Vs = set(V); Jall = 0
            for c in V: Jall = L.join[Jall][lam(c)]
            if Jall == top: continue
            ejs = [L.join[lam(c)][lam(e)] for c in V for e in E[c] if e in Vs]
            def colok(B, t=None):
                if h[B] < 4: return False
                if col == 'JTL': return any(le[t][c] and le[lam(c)][B] for c in V)
                if col == 'JTM': return any(le[t][c] and le[t][e] and e in Vs and le[lam(c)][B] for c in V for e in E[c])
                if col == 'JTMb': return any(le[t][c] and le[t][e] and e in Vs and le[L.join[lam(c)][lam(e)]][B] for c in V for e in E[c])
                if col == 'JTMt': return any(le[t][c] and le[t][e] and e in Vs and le[lam(e)][B] for c in V for e in E[c])
                if col == 'JTLo': return any(le[lam(c)][B] for c in V)
                if col == 'ALL': return True
                if col == 'JTE': return any(le[J][B] for J in ejs)
                if col == 'JT4': return h[B] == 4
                if col == 'JT5': return h[B] >= 5
                return le[Jall][B]
            if not any(le[F[t][B]][t] for c in V for t in range(n) if h[t] == 1 and le[t][c] and le[t][u] for B in range(n) if le[t][B] and colok(B, t)):
                ok = True; break
        res[col] = ok
    return res
for fn in sys.argv[1:]: print(fn.split('/')[-1][:40], run(fn))
