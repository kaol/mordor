"""§34.3z³⁸⁰ anat380x.py: per-edge interval pins on the all-bare cycles of HU_0 models (samples only, fixed models).
For edge c -> e with J = λ_c ⊔ λ_e: pins (a, B) with a an atom, a <= B, h B >= 4, F(a,B) <= a, split by B in [λ_c, J],
B in [λ_e, J]; and whether a = F(⊥, B)."""
import json, sys
sys.path.insert(0,'/home/user/mordor/experiments/separation'); import separator_stages as ss
for fn in sys.argv[1:]:
    m=json.load(open(fn)); m = m[0] if isinstance(m, list) else m
    L=ss.Lat(m['sets']); F=m['F']; k=2; n=L.n; le=L.le; h=L.rank; top=L.top; jn=L.join
    def lam(q):
        u=top
        for _ in range(n+2):
            if h[u]<=k+1: return u
            u=F[q][u]
    X=[q for q in range(n) if h[q]==k and lam(q) is not None and le[q][lam(q)] and q!=lam(q)]
    E={c:[e for e in X if e!=c and le[e][lam(c)] and lam(e)!=lam(c)] for c in X}
    br=[r for r in range(n) if F[0][r]==0 and F[r][top]==top]
    bare=lambda c,e: not any(le[r][jn[lam(c)][lam(e)]] for r in br)
    cyc=[]
    def dfs(s0,path,seen):
        for e in E[path[-1]]:
            if e==s0: cyc.append(list(path))
            elif e>s0 and e not in seen: seen.add(e); path.append(e); dfs(s0,path,seen); path.pop(); seen.discard(e)
    for s0 in X: dfs(s0,[s0],{s0})
    pins=[(a,B) for a in range(n) if h[a]==1 for B in range(n) if h[B]>=4 and le[a][B] and le[F[a][B]][a]]
    print(fn.split('/')[-1])
    for cy in cyc:
        if not all(bare(cy[i],cy[(i+1)%len(cy)]) for i in range(len(cy))): continue
        print('  all-bare', cy)
        for i in range(len(cy)):
            c,e=cy[i],cy[(i+1)%len(cy)]; J=jn[lam(c)][lam(e)]
            Pc=[(a,B,F[0][B]==a) for a,B in pins if le[lam(c)][B] and le[B][J]]
            Pe=[(a,B,F[0][B]==a) for a,B in pins if le[lam(e)][B] and le[B][J]]
            print('   ',c,'->',e,'hJ',h[J],'pref',le[F[0][J]][J],'[lc,J]',Pc,'[le,J]',Pe)
