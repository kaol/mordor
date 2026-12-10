# §347 samples only: anatomy of LL models in the local world (which generator of R_{k+1} is high).
import json, sys
sys.path.insert(0,'..'); sys.path.insert(0,'../../separation'); sys.path.insert(0,'../direct345')
from ivl import stagesOf
from tight_probe import lattices
f, corpus, k = sys.argv[1], sys.argv[2].split(), int(sys.argv[3]); K = k + 1
ms=[m for m in json.load(open(f)) if m['col']=='LL']
Ls=list(lattices(corpus))
for m in ms:
    L=Ls[m['idx']]; n=L.n; le=L.le; h=L.rank; top=L.top; F=m['F']
    Av,Bv,R=stagesOf(range(n),le,top,0,F,K+1,L.height)
    def desc(p):
        out=[top]
        for _ in range(L.height+2): out.append(F[p][out[-1]])
        return out
    lam=lambda q: next((z for z in desc(q) if h[z]<=k+1), None)
    def phi(q,z):
        v=0
        for rr in L.covers_dn[q]: v=L.join[v][F[rr][z]]
        return v
    for q in R[k]:
        if h[q]!=k or q==top: continue
        l=lam(q)
        if l is not None and le[q][l] and l!=q and phi(q,l)!=q and le[L.meet[l][phi(q,top)]][q]:
            cov=L.covers_dn[q]
            print('idx',m['idx'],'q',q,'lam',l,'phi(l)',phi(q,l),'covers',cov,'stage of covers',[min(i for i in range(K+1) if c in R[i]) for c in cov])
            for x in R[k]:
                if h[Av[x]]>K: print('  a-high', x, 'h', h[x], 'a', Av[x], h[Av[x]], 'x<=q', le[x][q])
            for y in range(n):
                if h[y]>K and Bv[y] in R[k]: print('  b-high col', y, h[y], 'b', Bv[y], h[Bv[y]], 'b<=q', le[Bv[y]][q])
            break
