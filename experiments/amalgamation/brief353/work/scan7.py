# SAMPLES ONLY: anatomy of exit columns p (h=k+1, notin R_k) whose on-time feeder c=b(p) is NOT good.
import sys, json, collections
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
POOL=json.load(open('pool.json')); st=collections.Counter(); ex=[]
def rel(le,x,y): return '=' if x==y else ('<' if le[x][y] else ('>' if le[y][x] else '||'))
for idx,M in enumerate(POOL):
    c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
    desc=c['desc']; lam=c['lam']
    good=lambda g: le[g][A[g]] or g in desc(g)
    rise=lambda g: le[g][A[g]] and A[g]!=g
    Q=[q for q in R[k] if h[q]==k and q!=top]; G=[q for q in Q if good(q)]
    P=[p for p in range(n) if h[p]==k+1 and p not in R[k] and B[p] in R[k] and h[B[p]]==k]
    for p in P:
        cq=B[p]
        if good(cq): continue
        ex.append(idx)
        st[('bad feeder: c<=p',le[cq][p],'lam_c rel p',rel(le,lam(cq),p),'h lam_c',h[lam(cq)],'lam_c in R_k',lam(cq) in R[k])]+=1
        st[('bad feeder: goods rel c',tuple(sorted(rel(le,g,cq) for g in G)), 'good lands rel p', tuple(sorted(rel(le,lam(g),p) for g in G)), 'risers', tuple(rise(g) for g in G))]+=1
        # is p on c's descent at all?
        st[('bad feeder: p on desc(c)', p in desc(cq), 'p <= some desc elem above landing', any(le[p][d] for d in desc(cq)[:desc(cq).index(lam(cq))]))]+=1
print('models',len(POOL), 'with bad feeder', len(set(ex)))
for kk,v in sorted(st.items(),key=str): print(v,kk)
print(sorted(set(ex))[:15])
