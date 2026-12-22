"""brief382 hubedge382.py -- replay on FIXED stored models (bank by default): per k = 2 model, S-edges of the maximal
successor-closed set of rows; counts of F_⊥-prefixed joins, bare joins, prefixed-and-bare, and bare hub edges (u = F(⊥,⊤) ≤ J).
A failing count refutes a forall statement on that model exactly; holding counts are NOT support."""
import json, sys, os, glob
sys.path.insert(0,'/home/user/mordor/experiments/separation'); import separator_stages as ss
files = sys.argv[1:] or sorted(glob.glob('/home/user/mordor/experiments/amalgamation/bank/*.json'))
for f in files:
    try: m=json.load(open(f))
    except Exception: continue
    ms = m if isinstance(m,list) else [m]
    for m in ms:
        if not isinstance(m,dict) or m.get('k')!=2 or 'F' not in m: continue
        F=m['F']; L=ss.Lat(m['sets']); n=L.n; le=L.le; h=L.rank; top=L.top; jn=L.join
        def lam(q):
            x=top
            for _ in range(n+2):
                if h[x]<=3: return x
                x=F[q][x]
        rows=[q for q in range(n) if h[q]==2 and lam(q) is not None and le[q][lam(q)] and q!=lam(q)]
        E={c:[e for e in rows if e!=c and le[e][lam(c)] and lam(e)!=lam(c)] for c in rows}
        HU0 = all(F[0][B]!=0 for B in range(n) if h[B]>=4)
        HU1 = all(not le[F[s][B]][s] for s in range(n) if h[s]<=1 for B in range(n) if le[s][B] and h[B]>=4)
        br=[r for r in range(n) if F[0][r]==0 and F[r][top]==top]
        u=F[0][top]
        V=set(rows)
        while True:
            T={c for c in V if any(e in V for e in E[c])}
            if T==V: break
            V=T
        edges=[(c,e) for c in V for e in E[c] if e in V]
        if not edges: continue
        def J(c,e): return jn[lam(c)][lam(e)]
        pre=[(c,e) for c,e in edges if le[F[0][J(c,e)]][J(c,e)]]
        bare=[(c,e) for c,e in edges if not any(le[r][J(c,e)] for r in br)]
        pb=[x for x in pre if x in bare]
        ub=[x for x in edges if le[u][J(*x)] and x in bare]
        uh=sorted(h[J(*x)] for x in ub); print("   u-edge bare join heights", uh) if ub else None
        print(os.path.basename(f)[:42].ljust(42), "HU1" if HU1 else ('HU0' if HU0 else '---'), 'edges',len(edges),'prefixed',len(pre),'bare',len(bare),'prefixed&bare',len(pb),'u<=J&bare',len(ub), 'hJ(pre&bare)', sorted(set(h[J(*x)] for x in pb)))
