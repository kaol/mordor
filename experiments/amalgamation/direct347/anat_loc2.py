# §347 samples only: in loc2 LL models, which x ∈ R_k ∩ ↓λ, x ≰ q, breaks tightness (high a(x) or high lower cell).
import json, sys
sys.path.insert(0,'..'); sys.path.insert(0,'../../separation'); sys.path.insert(0,'../direct345')
from ivl import stagesOf
from tight_probe import lattices
f, corpus, k = sys.argv[1], sys.argv[2].split(), int(sys.argv[3]); K = k + 1
ms=[m for m in json.load(open(f)) if m['col']=='LL']
Ls=list(lattices(corpus))
for m in ms:
    L=Ls[m['idx']]; n=L.n; le=L.le; h=L.rank; top=L.top; F=m['F']
    Av,Bv,R=stagesOf(range(n),le,top,0,F,K,L.height)
    def desc(p):
        out=[top]
        for _ in range(L.height+2): out.append(F[p][out[-1]])
        return out
    def phi(q,z):
        v=0
        for rr in L.covers_dn[q]: v=L.join[v][F[rr][z]]
        return v
    st=lambda x: min([j for j in range(K+1) if x in R[j]] or [99])
    for q in R[k]:
        if h[q]!=k or q==top: continue
        d=desc(q); i=next((i for i,z in enumerate(d) if h[z]<=k+1), None)
        if i is None or i==0: continue
        l=d[i]
        if not(le[q][l] and l!=q and phi(q,l)!=q and le[L.meet[l][phi(q,top)]][q]): continue
        print('idx',m['idx'],'q',q,'lam',l,'lam stage',st(l),'phi(l)',phi(q,l),'covers',[(r,st(r),F[r][l]) for r in L.covers_dn[q]])
        for x in R[k]:
            if not le[x][l] or le[x][q]: continue
            bad=[]
            if h[Av[x]]>K: bad.append(('a',Av[x],h[Av[x]]))
            cells=[y for y in range(n) if h[y]>K and le[F[x][y]][x]]
            if cells: bad.append(('cells',cells[:4]))
            if bad: print('   x',x,'h',h[x],'stage',st(x),bad)
        break
