"""§34.3z³⁸⁰ anat380h.py: hinge columns vs target pins on HU_0 all-bare cycles (samples only, fixed models).
Hinge columns at edge c -> e (L0 = λ_e, L1 = λ_c, s = ⊥): w with λ_e <= w <= J, h w >= 4, F(⊥,w) <= λ_e.
Target pins: (a, B), a atom <= B, λ_e <= B <= J, h B >= 4, F(a,B) <= a."""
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
    print(fn.split('/')[-1])
    for cy in cyc:
        if not all(bare(cy[i],cy[(i+1)%len(cy)]) for i in range(len(cy))): continue
        print('  all-bare', cy)
        for i in range(len(cy)):
            c,e=cy[i],cy[(i+1)%len(cy)]; J=jn[lam(c)][lam(e)]; le_=lam(e)
            W=[w for w in range(n) if le[le_][w] and le[w][J] and h[w]>=4 and le[F[0][w]][le_]]
            P=[(a,B) for a in range(n) if h[a]==1 for B in range(n) if h[B]>=4 and le[a][B] and le[le_][B] and le[B][J] and le[F[a][B]][a]]
            print('   ',c,'->',e,'hJ',h[J],'prefJ',le[F[0][J]][J],'hinge w:',[(w,F[0][w],h[F[0][w]],le[F[0][w]][e]) for w in W],'pins',P)
