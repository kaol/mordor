import sys, json
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
P=json.load(open('pool.json'))
def anat(M):
    c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
    good=lambda g: le[g][A[g]] or g in c['desc'](g)
    Q=[q for q in R[k] if h[q]==k]
    T=[t for t in R[k] if h[t]==k+1]
    print('n',n,'H',c['H'],'k',k,'src',M['src'])
    print(' R_{k-1}',sorted(R[k-1]),' R_k',sorted(R[k]),' R_k+1\\R_k',sorted(R[k+1]-R[k]))
    print(' h',''.join(str(h[x]) for x in range(n)))
    for q in Q:
        print('  q',q,'cov',L.covers_dn[q],'lam',c['lam'](q),'F(q,lam)',F[q][c['lam'](q)],'a',A[q],'good',good(q),'desc',c['desc'](q)[:6])
    for t in T:
        xs=[x for x in R[k-1] if le[F[x][t]][x]]
        print('  t',t,'b',B[t],'b-witness x in R_{k-1}',xs,'a-src',[x for x in R[k-1] if A[x]==t],'lam',c['lam'](t),'cov',L.covers_dn[t])
for i in [int(a) for a in sys.argv[1:]]: anat(P[i])
