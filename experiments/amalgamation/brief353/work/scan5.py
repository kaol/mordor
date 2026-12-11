# SAMPLES ONLY: anatomy of non-good on-time rows: landing membership/height, Xi(q)=b(lam_q) vs q; late elements' diagonal.
import sys, json, collections
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
POOL=json.load(open('pool.json')); st=collections.Counter()
def rel(le,x,y): return '=' if x==y else ('<' if le[x][y] else ('>' if le[y][x] else '||'))
for idx,M in enumerate(POOL):
    c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
    desc=c['desc']; lam=c['lam']
    good=lambda g: le[g][A[g]] or g in desc(g)
    Q=[q for q in R[k] if h[q]==k and q!=top]
    for q in Q:
        l=lam(q); g=good(q)
        st[('good' if g else 'nongood','lam in R_k',l in R[k],'h lam',h[l],'q<=lam',le[q][l])]+=1
        if not g: st[('nongood Xi rel q', rel(le,B[l],q))]+=1
    late=[y for y in R[k] if h[y]==k+1]
    for y in late:
        bent=B[y] in R[k-1]
        st[('late','b-entered',bent,'pre-diag F(y,y)<=y',le[F[y][y]][y],'b(y)<=y',le[B[y]][y])]+=1
    # mutual pairs among all (q, p): q on-time, p = lam_q, b(p)=q
    st[('model #mutual',sum(1 for q in Q if B[lam(q)]==q))]+=1
print('models',len(POOL))
for kk,v in sorted(st.items(),key=str): print(v,kk)
