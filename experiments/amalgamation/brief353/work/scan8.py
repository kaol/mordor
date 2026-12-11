# SAMPLES ONLY: parity/count invariants over on-time rows, landings, columns (direction (b)).
import sys, json, collections
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
POOL=json.load(open('pool.json')); par=collections.defaultdict(collections.Counter); ineq=collections.Counter()
for idx,M in enumerate(POOL):
    c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
    desc=c['desc']; lam=c['lam']
    good=lambda g: le[g][A[g]] or g in desc(g)
    Q=[q for q in R[k] if h[q]==k and q!=top]
    cols=[p for p in range(n) if h[p]==k+1]
    S={}
    S['ontime']=len(Q)
    S['late']=sum(1 for y in R[k] if h[y]==k+1)
    S['exitland']=sum(1 for q in Q if lam(q) not in R[k])
    S['exitland_up']=sum(1 for q in Q if lam(q) not in R[k] and le[q][lam(q)])
    S['fedcols']=sum(1 for p in cols if p not in R[k] and B[p] in R[k] and h[B[p]]==k)
    S['fedcols_le']=sum(1 for p in cols if p not in R[k] and B[p] in R[k] and h[B[p]]==k and le[B[p]][p])
    S['colcells']=sum(1 for q in Q for p in cols if le[q][p] and F[q][p]==q)
    S['colcells_exit']=sum(1 for q in Q for p in cols if le[q][p] and F[q][p]==q and p not in R[k])
    S['postcells_exit']=sum(1 for q in Q for p in cols if le[q][p] and le[q][F[q][p]] and p not in R[k])
    S['k+1 notin Rk']=sum(1 for p in cols if p not in R[k])
    S['k+1 in Rk+1\\Rk']=sum(1 for p in cols if p not in R[k] and p in R[k+1])
    S['landings distinct']=len(set(lam(q) for q in Q))
    S['landings distinct exit']=len(set(lam(q) for q in Q if lam(q) not in R[k]))
    for key,v in S.items(): par[key][v%2]+=1
    ineq[('exitland>0',S['exitland']>0)]+=1
    ineq[('fedcols_le>0',S['fedcols_le']>0)]+=1
    ineq[('exitland_up>0',S['exitland_up']>0)]+=1
print('models',len(POOL))
for key,cn in par.items(): print('parity',key,dict(cn))
for kk,v in sorted(ineq.items(),key=str): print(v,kk)
