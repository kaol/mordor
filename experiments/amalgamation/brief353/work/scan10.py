# SAMPLES ONLY: exit-up non-good on-time rows q (lam_q notin R_k, q <= lam_q, q not good): where do Xi(q)=b(lam_q) and F(q,lam_q) sit?
import sys, json, collections
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
POOL=json.load(open('pool.json')); st=collections.Counter(); ex=collections.defaultdict(list)
def rel(le,x,y): return '=' if x==y else ('<' if le[x][y] else ('>' if le[y][x] else '||'))
for idx,M in enumerate(POOL):
    c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
    desc=c['desc']; lam=c['lam']
    good=lambda g: le[g][A[g]] or g in desc(g)
    Q=[q for q in R[k] if h[q]==k and q!=top]
    for q in Q:
        l=lam(q)
        if l in R[k] or not le[q][l] or good(q): continue
        x=B[l]; v=F[q][l]
        st[('Xi rel q',rel(le,x,q),'Xi in R_k',x in R[k],'h Xi',h[x])]+=1
        st[('F(q,l) rel q',rel(le,v,q),'h',h[v],'F(q,l) in R_k', v in R[k])]+=1
        # lower covers of q with lower cell at l
        st[('some cover r of q with F(r,l)<=r', any(le[F[r][l]][r] for r in L.covers_dn[q]), 'cover outside R_{k-1}', any(r not in R[k-1] for r in L.covers_dn[q]))]+=1
        ex['m'].append(idx)
print('models',len(POOL),'with exit-up nongood',len(set(ex['m'])))
for kk,v in sorted(st.items(),key=str): print(v,kk)
