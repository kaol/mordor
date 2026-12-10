# §347 samples only: late lower covers in LLF models (meet condition holds, some cover outside R_{k-1}).
import json, sys
sys.path.insert(0,'..'); sys.path.insert(0,'../../separation'); sys.path.insert(0,'../direct345')
from ivl import stagesOf
from tight_probe import lattices
f, corpus, k = sys.argv[1], sys.argv[2].split(), int(sys.argv[3]); K = k + 1
ms=[m for m in json.load(open(f)) if m['col']=='LLF']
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
    for q in R[k]:
        if h[q]!=k or q==top: continue
        d=desc(q); i=next(i for i,z in enumerate(d) if h[z]<=k+1); l=d[i]; z=d[i-1]
        if not(le[q][l] and l!=q and le[L.meet[l][phi(q,top)]][q]): continue
        late=[r for r in L.covers_dn[q] if r not in R[k-1]]
        if not late: continue
        st=lambda x: min(j for j in range(K+1) if x in R[j])
        print('idx',m['idx'],'q',q,'st',st(q),'lam',l,'inRk',l in R[k],'z',z,h[z],'F(q,l)',F[q][l],'a(q)',Av[q])
        for r in L.covers_dn[q]:
            print('   cover',r,'h',h[r],'stage',st(r),'F(r,l)',F[r][l],'<=r',le[F[r][l]][r],'F(r,z)',F[r][z],'a(r)',Av[r],h[Av[r]],'desc',desc(r)[:6])
        break
