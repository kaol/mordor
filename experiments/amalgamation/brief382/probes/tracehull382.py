"""brief382 tracehull382.py -- replay on FIXED stored models (bank by default, plus given files). A failing line refutes
a statement on that model exactly; holding lines are NOT support.
Per k = 2 model and simple cycle C of rows: traces t_c = c ⊓ u (u = F(⊥,⊤)), the trace hull v_C = ⋁_c t_c (≤ u), and
  VJoin : some edge c -> e of C (chords included) has v_C ≤ λ_c ⊔ λ_e      (weakening of UJoin; UJoin ⟹ VJoin)
  VLine : some row c of C has v_C ≤ λ_c                                     (theorem when h v_C = 2 and no cycle above
                                                                             an atom: hub_line applied to u := v_C)
  VJB   : some edge of C with v_C ≤ J has a bridge below J                  (weakening of UJB)
usage: python3 tracehull382.py [FILE.json ...]"""
import json, sys, os, glob
sys.path.insert(0, '/home/user/mordor/experiments/separation'); import separator_stages as ss
files = sys.argv[1:] or sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json'))
for f in files:
    try: ms = json.load(open(f))
    except Exception: continue
    ms = ms if isinstance(ms, list) else [ms]
    for m in ms:
        if not isinstance(m, dict) or m.get('k') != 2 or 'F' not in m: continue
        F = m['F']; L = ss.Lat(m['sets']); n = L.n; le = L.le; h = L.rank; top = L.top; jn = L.join; mt = L.meet
        def lam(q):
            x = top
            for _ in range(n + 2):
                if h[x] <= 3: return x
                x = F[q][x]
        rows = [q for q in range(n) if h[q] == 2 and lam(q) is not None and le[q][lam(q)] and q != lam(q)]
        E = {c: [e for e in rows if e != c and le[e][lam(c)] and lam(e) != lam(c)] for c in rows}
        HU0 = all(F[0][B] != 0 for B in range(n) if h[B] >= 4)
        HU1 = all(not le[F[s][B]][s] for s in range(n) if h[s] <= 1 for B in range(n) if le[s][B] and h[B] >= 4)
        def acyc(V):
            V = set(V)
            while True:
                T = {c for c in V if any(e in V for e in E[c])}
                if T == V: return not V
                V = T
        NCA = all(acyc([q for q in rows if le[t][q]]) for t in range(n) if h[t] == 1)
        br = [r for r in range(n) if F[0][r] == 0 and F[r][top] == top]
        u = F[0][top]
        cyc = []
        def dfs(p):
            if len(cyc) > 5000: return
            for e in E[p[-1]]:
                if e == p[0]: cyc.append(tuple(p))
                elif e not in p and e > p[0]: dfs(p + [e])
        for s in rows: dfs([s])
        if not cyc: continue
        res = []
        for C in cyc:
            v = 0
            for c in C: v = jn[v][mt[c][u]]
            ed = [(c, e) for c in C for e in E[c] if e in C]
            Jv = [jn[lam(c)][lam(e)] for c, e in ed if le[v][jn[lam(c)][lam(e)]]]
            res.append((h[v], bool(Jv), any(le[v][lam(c)] for c in C), any(any(le[r][J] for r in br) for J in Jv),
                        any(le[u][jn[lam(c)][lam(e)]] for c, e in ed)))
        w = 'HU1' if HU1 else ('HU0' if HU0 else '---')
        print(os.path.basename(f)[:44].ljust(44), w, 'NCA' if NCA else 'cyc-above-atom', 'cycles', len(cyc),
              'h(v) set', sorted(set(r[0] for r in res)), 'VJoin fail', sum(not r[1] for r in res),
              'VLine fail', sum(not r[2] for r in res), 'VJB fail', sum(not r[3] for r in res),
              'UJoin fail', sum(not r[4] for r in res), flush=True)
