# SAMPLES ONLY: feeder dynamics Xi(q) = b(lambda_q) on on-time rows; walks; and the Phi version.
import sys, json, collections, functools
sys.path.insert(0,'/home/user/mordor/experiments/separation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation'); sys.path.insert(0,'/home/user/mordor/experiments/amalgamation/direct345')
from verify345 import ctx
POOL=json.load(open('pool.json')); st=collections.Counter(); ex=collections.defaultdict(list)
for idx,M in enumerate(POOL):
    c=ctx(M); L=c['L'];F=c['F'];h=c['h'];k=c['k'];R=c['R'];le=c['le'];n=c['n'];A=c['A'];B=c['B'];top=c['top']
    desc=c['desc']; lam=c['lam']
    good=lambda g: le[g][A[g]] or g in desc(g)
    rise=lambda g: le[g][A[g]] and A[g]!=g
    Q=set(q for q in R[k] if h[q]==k)
    Xi={q:B[lam(q)] for q in Q}
    for q in Q:
        x=Xi[q]
        st[('Xi kind', 'fixed' if x==q else ('on-time' if x in Q else ('in R_k-1' if x in R[k-1] else ('h<k' if h[x]<k else 'other'))))]+=1
    # walks
    cyc=False; ends=collections.Counter()
    for q0 in Q:
        seen=[q0]; q=q0
        while True:
            if rise(q): ends['riser']+=1; break
            x=Xi[q]
            if x==q: ends['fixed']+=1; break
            if x not in Q: ends['leaves']+=1; break
            if x in seen: ends['cycle']+=1; cyc=True; break
            seen.append(x); q=x
    for kk,v in ends.items(): st[('walk end',kk)]+=v
    st[('model has Xi-cycle',cyc)]+=1
    if cyc: ex['cyc'].append(idx)
    # alternative pointer: Phi_q(lambda_q) and F(q,lambda_q)
    phi=lambda q,z: functools.reduce(lambda a,r: L.join[a][F[r][z]], L.covers_dn[q], 0)
    for q in Q:
        if good(q): continue
        v=F[q][lam(q)]
        st[('nongood F(q,lam) kind','on-time' if v in Q else ('<q' if le[v][q] else 'other'))]+=1
print('models',len(POOL))
for kk,v in sorted(st.items(),key=str): print(v,kk)
print({k:v[:8] for k,v in ex.items()})
